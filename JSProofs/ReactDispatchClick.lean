import JSProofs.ReactClickContract
import JSProofs.ReactClearContinuous

/-!
# React's dispatch of a click, composed (zippy docs/react-proofs.md)

The proved pieces of the dispatch, put together: `findInstanceBlockingEvent` with its callees (`blocking_spec`), …
up to `dispatchDiscreteEvent`, with React's event closure assumed (`ReactClickContract`).
-/

open ES ES.M HostRuns Logic
open Std (HashMap)
open ReactFacts (BindIs)

namespace ReactDispatchClick

section
variable {eng : Engine} {σ : Type} {answer : HostAnswer σ}

/-- A binding read is of an existing record. -/
theorem bindIs_lt {w : State} {g : EnvId} {x : JSStr} {v : Value} (h : BindIs w g x v) : g < w.envs.size := by
  rcases Nat.lt_or_ge g w.envs.size with hlt | hge
  · exact hlt
  exfalso
  have hc : ¬ g < w.envs.size := Nat.not_lt.mpr hge
  obtain ⟨bm, o, bd, hd, hb, -, -⟩ := h
  have he : w.envEntry g = default := by simp [State.envEntry, Array.getElem?_eq_none (Nat.le_of_not_lt hc)]
  rw [he] at hd
  have : (default : Env) = .decl {} none := rfl
  rw [this] at hd
  simp only [Scope.declLike?, Option.some.injEq, Prod.mk.injEq] at hd
  obtain ⟨rfl, -⟩ := hd
  simp at hb

/-- A DOM read stays one from any later state framed by an empty footprint. -/
theorem domRead2_frame {HI : σ → Prop} {n : Nat} {s w : State} {C : ObjId} {k : JSStr} {v : Value}
    (h : ReactHostContainer.DomRead2 eng answer HI n s {} C k v) (hF : Frame {} s w) :
    ReactHostContainer.DomRead2 eng answer HI n w {} C k v :=
  fun w' h1 hF' hHI hf => h w' h1 (frame_extend hF hF' rfl rfl (fun _ => rfl)) hHI hf

/-- A DOM read framed by a footprint stays one from any state that footprint frames (with an empty one). -/
theorem domRead2_framed {HI : σ → Prop} {n : Nat} {s w : State} {fp : Footprint} {C : ObjId} {k : JSStr} {v : Value}
    (h : ReactHostContainer.DomRead2 eng answer HI n s fp C k v) (hF : Frame fp s w) :
    ReactHostContainer.DomRead2 eng answer HI n w {} C k v :=
  fun w' h1 hF' hHI hf => h w' h1 (frame_mono (frame_trans hF hF') (by intro p hp; simpa [Footprint.union] using hp)
    (by intro p hp; simpa [Footprint.union] using hp) (by intro hj; simp [Footprint.union, hj])) hHI hf

/-- An object read through frames whose footprints write no properties. -/
theorem obj_frame0 {fp : Footprint} {s w : State} (hF : Frame fp s w) (hp : fp.props = []) {o : ObjId}
    (ho : o < s.heap.size) : w.objEntry o = s.objEntry o :=
  objEntry_frame hF ho (by simp [hp])

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
/-- **`findInstanceBlockingEvent(e)`** for a click on the button: its callees by their theorems
(`getEventTarget`: `e.target` is the button's node `B`; `findInstanceBlockingTarget` with
`getClosestInstanceFromNode` and `getNearestMountedFiber`): nothing blocks, the button's fiber `X` is left in
`return_targetInst`. All four functions are react-dom's, over its module record `g`. -/
theorem blocking_spec {m : Nat} {h : σ} {HI : σ → Prop} {w : State} {g : EnvId}
    {bG : HashMap JSStr Binding} {oG : Option EnvId} {bdT bdB bdR bdC bdN bdK : Binding}
    {fo fT fBT fC fN E B X XA C Rt : ObjId} {dE dT dBT dC dN : FuncData} {k : JSStr} {t : Value}
    {bw be bc xw xe xc aw ae ac yw ye yc cw ce cc rw re rc qw qe qc : Bool}
    (hlt : fo < w.heap.size) (hk : (w.objEntry fo).kind = .func dE) (hf : 2000 ≤ w.fuel)
    (hcode : dE.code = FIBEGen.findInstanceBlockingEvent_func) (hcls : dE.isClassCtor = false)
    (hmode : dE.thisMode = .strict) (hEg : dE.env = g)
    (hG : g < w.envs.size) (hGe : Scope.declLike? (w.envEntry g) = some (bG, oG))
    (hGT : bG[JSStr.ofString "getEventTarget"]? = some bdT) (hGTv : bdT.value = some (.obj fT))
    (hGB : bG[JSStr.ofString "findInstanceBlockingTarget"]? = some bdB) (hGBv : bdB.value = some (.obj fBT))
    (hGR : bG[JSStr.ofString "return_targetInst"]? = some bdR) (hGRm : bdR.mutable = true)
    (hGRv : bdR.value.isSome = true)
    (hGC : bG[JSStr.ofString "getClosestInstanceFromNode"]? = some bdC) (hGCv : bdC.value = some (.obj fC))
    (hGN : bG[JSStr.ofString "getNearestMountedFiber"]? = some bdN) (hGNv : bdN.value = some (.obj fN))
    (hGK : bG[JSStr.ofString "internalInstanceKey"]? = some bdK) (hGKv : bdK.value = some (.str k))
    (hTo : fT < w.heap.size) (hTk : (w.objEntry fT).kind = .func dT)
    (hTcode : dT.code = GETGen.getEventTarget_func) (hTcls : dT.isClassCtor = false) (hTmode : dT.thisMode = .strict)
    (hBo : fBT < w.heap.size) (hBk : (w.objEntry fBT).kind = .func dBT)
    (hBcode : dBT.code = FIBTGen.findInstanceBlockingTarget_func) (hBcls : dBT.isClassCtor = false)
    (hBmode : dBT.thisMode = .strict) (hBg : dBT.env = g)
    (hCo : fC < w.heap.size) (hCk : (w.objEntry fC).kind = .func dC)
    (hCcode : dC.code = GCIGen.getClosestInstanceFromNode_func) (hCcls : dC.isClassCtor = false)
    (hCmode : dC.thisMode = .strict) (hCg : dC.env = g)
    (hNo : fN < w.heap.size) (hNk : (w.objEntry fN).kind = .func dN)
    (hNcode : dN.code = GNMGen.getNearestMountedFiber_func) (hNcls : dN.isClassCtor = false)
    (hNmode : dN.thisMode = .strict)
    (hB : B < w.heap.size) (hBpk : (w.objEntry B).kind.isPlain = true)
    (hBx : (w.objEntry B).props.get? (.str k) = some (.data (.obj X) bw be bc))
    (hX : X < w.heap.size) (hXk : (w.objEntry X).kind.isPlain = true)
    (hXt : (w.objEntry X).props.get? (.str "tag") = some (.data (.num (F64.fin false 5629499534213120 (-50))) xw xe xc))
    (hXa : (w.objEntry X).props.get? (.str "alternate") = some (.data (.obj XA) aw ae ac))
    (hXr : (w.objEntry X).props.get? (.str "return") = some (.data (.obj C) yw ye yc))
    (hC : C < w.heap.size) (hCpk : (w.objEntry C).kind.isPlain = true)
    (hCr : (w.objEntry C).props.get? (.str "return") = some (.data (.obj Rt) cw ce cc))
    (hRt : Rt < w.heap.size) (hRtk : (w.objEntry Rt).kind.isPlain = true)
    (hRtr : (w.objEntry Rt).props.get? (.str "return") = some (.data .null rw re rc))
    (hRtt : (w.objEntry Rt).props.get? (.str "tag") =
      some (.data (.num (F64.fin false 6755399441055744 (-51))) qw qe qc))
    (hTg : ReactHostContainer.DomRead2 eng answer HI (m + 1) w {} E "target" (.obj B))
    (hCU : ReactHostContainer.DomRead2 eng answer HI (m + 1) w {} B "correspondingUseElement" .undefined)
    (hNT : ReactHostContainer.DomRead2 eng answer HI (m + 1) w {} B "nodeType"
      (.num (F64.fin false 4503599627370496 (-52))))
    (hHI : HI h) :
    WP eng answer (m + 3) h (callImpl eng (.obj fo) t #[.obj E]) w fun v w' h' =>
      v = .null ∧ Frame (ReactDispatchEvent.fpB g) w w' ∧ w.fuel ≤ w'.fuel + 1000 ∧
      BindIs w' g (JSStr.ofString "return_targetInst") (.obj X) ∧ HI h' := by
  subst hEg
  refine wp_mono (ReactBlockingEvent.fibe_spec (n := m + 2) (K := 400) (HI := HI) (Q := HI)
    (R := fun w' h' => BindIs w' dE.env (JSStr.ofString "return_targetInst") (.obj X) ∧ dE.env < w'.envs.size ∧ HI h')
    (rv := .null) (fp := ReactDispatchEvent.fpB dE.env) (B := B)
    hlt hk (by omega) hcode hcls hmode hG hGe hGT hGTv hGB hGBv hTo ⟨dT, hTk⟩ hBo ⟨dBT, hBk⟩ hHI ?hT ?hB) ?post
  case post =>
    rintro v w' h' ⟨hv, hF, hfu, w1, ⟨hR, hg1, hHI'⟩, hF1⟩
    exact ⟨hv, hF, by omega, BindIs.frame hR hF1 hg1 (by simp), hHI'⟩
  case hT =>
    intro w1 h1 hHI1 hF1 hfu1
    have e := obj_frame0 hF1 rfl hTo
    exact wp_mono (ReactBlockingEvent.get_spec (n := m + 1) (HI := HI) (E := E) (B := B)
      (Nat.lt_of_lt_of_le hTo hF1.heap_le) (by rw [e]; exact hTk) (by omega) hTcode hTcls hTmode
      (domRead2_frame hTg hF1) (domRead2_frame hCU hF1) (domRead2_frame hNT hF1) hHI1)
      fun v w' h' ⟨a, b, c, d⟩ => ⟨a, b, by omega, d⟩
  case hB =>
    intro w1 h1 hF1 hQ hfu1
    have eo : ∀ o, o < w.heap.size → w1.objEntry o = w.objEntry o := fun o ho => obj_frame0 hF1 rfl ho
    have hl1 : ∀ o, o < w.heap.size → o < w1.heap.size := fun o ho => Nat.lt_of_lt_of_le ho hF1.heap_le
    have hGe1 : Scope.declLike? (w1.envEntry dBT.env) = some (bG, oG) := by
      rw [hBg, envEntry_frame0 hF1 hG]; exact hGe
    have hG1 : dBT.env < w1.envs.size := by rw [hBg]; exact Nat.lt_of_lt_of_le hG hF1.envs_le
    refine wp_mono (ReactBlockingTarget.fibt_spec (n := m) (K := 100) (B := B) (X := X)
      (hl1 _ hBo) (by rw [eo _ hBo]; exact hBk) (by omega) hBcode hBcls hBmode hG1 hGe1 hGR hGRm hGRv hGC hGCv hGN hGNv
      (hl1 _ hCo) ⟨dC, by rw [eo _ hCo]; exact hCk⟩ (hl1 _ hNo) ⟨dN, by rw [eo _ hNo]; exact hNk⟩
      (hl1 _ hX) (by rw [eo _ hX]; exact hXk) (by rw [eo _ hX]; exact hXt) ?hGcl ?hGnm) ?post2
    case post2 =>
      rintro v w' h' ⟨hv, hF, hfu, rfl, hR⟩
      rw [hBg] at hF hR hG1
      exact ⟨hv, hF, by omega, hR, Nat.lt_of_lt_of_le hG1 hF.envs_le, hQ⟩
    case hGcl =>
      intro w2 h2 hF2 hfu2
      have eo2 : ∀ o, o < w.heap.size → w2.objEntry o = w.objEntry o := fun o ho => by
        rw [obj_frame0 hF2 rfl (hl1 _ ho), eo _ ho]
      have hl2 : ∀ o, o < w.heap.size → o < w2.heap.size := fun o ho => Nat.lt_of_lt_of_le (hl1 _ ho) hF2.heap_le
      obtain ⟨bw2, hd2, hbw2⟩ := declLike_frame hF2 hG1 hGe1
      have hGK2 : bw2[JSStr.ofString "internalInstanceKey"]? = some bdK := by
        rw [hbw2 _ (by simp [ReactDispatchEvent.fpB])]; exact hGK
      exact wp_mono (ReactNearestMounted.gci_spec (n := m + 1) (hl2 _ hCo) (by rw [eo2 _ hCo]; exact hCk) (by omega)
        hCcode hCcls hCmode (by rw [hCg, ← hBg]; exact Nat.lt_of_lt_of_le hG1 hF2.envs_le) (by rw [hCg, ← hBg]; exact hd2) hGK2 hGKv
        (hl2 _ hB) (by rw [eo2 _ hB]; exact hBpk) (by rw [eo2 _ hB]; exact hBx))
        fun v w' h' ⟨a, b, c, d⟩ => ⟨a, b, by omega, d⟩
    case hGnm =>
      intro w2 h2 hF2 hfu2
      have eo2 : ∀ o, o < w.heap.size → w2.objEntry o = w.objEntry o := fun o ho => by
        rw [obj_frame0 hF2 rfl (hl1 _ ho), eo _ ho]
      have hl2 : ∀ o, o < w.heap.size → o < w2.heap.size := fun o ho => Nat.lt_of_lt_of_le (hl1 _ ho) hF2.heap_le
      exact wp_mono (ReactNearestMounted.gnm_spec (n := m + 1) (hl2 _ hNo) (by rw [eo2 _ hNo]; exact hNk) (by omega)
        hNcode hNcls hNmode (hl2 _ hX) (by rw [eo2 _ hX]; exact hXk) (by rw [eo2 _ hX]; exact hXa)
        (by rw [eo2 _ hX]; exact hXr) (hl2 _ hC) (by rw [eo2 _ hC]; exact hCpk) (by rw [eo2 _ hC]; exact hCr)
        (hl2 _ hRt) (by rw [eo2 _ hRt]; exact hRtk) (by rw [eo2 _ hRt]; exact hRtr) (by rw [eo2 _ hRt]; exact hRtt))
        fun v w' h' ⟨a, b, c, d⟩ => ⟨a, b, by omega, d⟩

/-- What the plugin dispatch writes before the handler runs: the event-handler flag, the mouse event's movement. -/
def fpPlug (g : EnvId) : Footprint := (ReactBatched.fpI g).union (ReactClickContract.fpMouse g)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
/-- **The bubble pass's plugin dispatch** (`dispatchEventForPluginEventSystem(click, 0, e, X, container)`) for a click
on an element with a handler `H`: its outer part (`dep_spec`), `batchedUpdates$1` (`bu_spec`) and React's closure
(the `Bubble` contract): `H` runs (its theorem `hH`, from any state framed by `fpPlug` with the handler flag set,
within its own footprint `fpH`); the flag is cleared after. -/
theorem plugin_bubble {m : Nat} {h : σ} {w : State} {g : EnvId} {CC : Nat}
    {bG : HashMap JSStr Binding} {oG : Option EnvId} {bdB bdI bdT bdQ : Binding}
    {fo fBU X C Rt SN Ctn H Bn Pr : ObjId} {dP dBU : FuncData} {ne t : Value} {K : Nat} {fpH : Footprint}
    {P : Value → State → σ → Prop} {HI : σ → Prop}
    {xw xe xc yw ye yc cw ce cc dw de dc rw re rc qw qe qc pw pe pc : Bool}
    (hBub : ReactClickContract.Bubble eng answer CC) (hHI : HI h)
    (hlt : fo < w.heap.size) (hk : (w.objEntry fo).kind = .func dP) (hf : K + CC + 400 ≤ w.fuel)
    (hcode : dP.code = DEPGen.dispatchEventForPluginEventSystem_func) (hcls : dP.isClassCtor = false)
    (hmode : dP.thisMode = .strict) (hPg : dP.env = g)
    (hG : g < w.envs.size) (hGe : Scope.declLike? (w.envEntry g) = some (bG, oG))
    (hGB : bG[JSStr.ofString "batchedUpdates$1"]? = some bdB) (hGBv : bdB.value = some (.obj fBU))
    (hGI : bG[JSStr.ofString "isInsideEventHandler"]? = some bdI) (hGIv : bdI.value = some (.bool false))
    (hGIm : bdI.mutable = true)
    (hGT : bG[JSStr.ofString "restoreTarget"]? = some bdT) (hGTv : bdT.value = some .null)
    (hGQ : bG[JSStr.ofString "restoreQueue"]? = some bdQ) (hGQv : bdQ.value = some .null)
    (hBo : fBU < w.heap.size) (hBk : (w.objEntry fBU).kind = .func dBU)
    (hBcode : dBU.code = BUGen.fn2_func) (hBcls : dBU.isClassCtor = false) (hBmode : dBU.thisMode = .strict)
    (hBg : dBU.env = g)
    (hX : X < w.heap.size) (hXk : (w.objEntry X).kind.isPlain = true)
    (hXt : (w.objEntry X).props.get? (.str "tag") = some (.data (.num (F64.fin false 5629499534213120 (-50))) xw xe xc))
    (hXr : (w.objEntry X).props.get? (.str "return") = some (.data (.obj C) yw ye yc))
    (hC : C < w.heap.size) (hCk : (w.objEntry C).kind.isPlain = true)
    (hCt : (w.objEntry C).props.get? (.str "tag") = some (.data (.num (F64.fin false 0 (-1074))) cw ce cc))
    (hCr : (w.objEntry C).props.get? (.str "return") = some (.data (.obj Rt) dw de dc))
    (hRt : Rt < w.heap.size) (hRtk : (w.objEntry Rt).kind.isPlain = true)
    (hRtt : (w.objEntry Rt).props.get? (.str "tag") =
      some (.data (.num (F64.fin false 6755399441055744 (-51))) rw re rc))
    (hRts : (w.objEntry Rt).props.get? (.str "stateNode") = some (.data (.obj SN) qw qe qc))
    (hSN : SN < w.heap.size) (hSNk : (w.objEntry SN).kind.isPlain = true)
    (hSNc : (w.objEntry SN).props.get? (.str "containerInfo") = some (.data (.obj Ctn) pw pe pc))
    (hFP : (w.realms[dP.realm]!.intrinsics["%Function.prototype%"]?).isSome = true)
    (hOn : ReactClickContract.OnClickOf w g X H Bn Pr)
    (hfpH : ∀ p ∈ fpH.binds, p.1 < w.envs.size ∧ (p.1 = g → p.2 ∉ [JSStr.ofString "isInsideEventHandler",
      JSStr.ofString "restoreTarget", JSStr.ofString "restoreQueue"]))
    (hH : ∀ w3 h3 (E : Value), Frame (fpPlug g) w w3 →
      BindIs w3 g (JSStr.ofString "isInsideEventHandler") (.bool true) → K ≤ w3.fuel →
      WP eng answer m h3 (callImpl eng (.obj H) .undefined #[E]) w3 fun v w' h' => Frame fpH w3 w' ∧ P v w' h') :
    WP eng answer (m + 4) h (callImpl eng (.obj fo) t
      #[.str (JSStr.ofString "click"), .num (F64.fin false 0 (-1074)), ne, .obj X, .obj Ctn]) w fun v w' h' =>
      v = .undefined ∧ Frame ((ReactBatched.fpI g).union ((ReactClickContract.fpMouse g).union fpH)) w w' ∧
      w.fuel ≤ w'.fuel + K + CC + 400 ∧
      ∃ w1, (BindIs w1 g (JSStr.ofString "isInsideEventHandler") (.bool false) ∧
        ∃ w2 e', (∃ v1 w3, P v1 w3 h' ∧ Frame (ReactClickContract.fpMouse g) w3 w2) ∧
          Frame (ReactBatched.fpJ g e') w2 w1) ∧ Frame {} w1 w' := by
  subst hPg
  refine wp_mono (ReactPluginDispatch.dep_spec (n := m + 3) (K := K + CC + 100) (HI := HI)
    (fp := (ReactBatched.fpI dP.env).union ((ReactClickContract.fpMouse dP.env).union fpH))
    (R := fun w' h' => BindIs w' dP.env (JSStr.ofString "isInsideEventHandler") (.bool false) ∧
      ∃ w2 e', (∃ v1 w3, P v1 w3 h' ∧ Frame (ReactClickContract.fpMouse dP.env) w3 w2) ∧
        Frame (ReactBatched.fpJ dP.env e') w2 w')
    hlt hk (by omega) hcode hcls hmode (Or.inl rfl) hG hGe hGB hGBv hBo ⟨dBU, hBk⟩ hX hXk hXt hXr hC hCk hCt hCr
    hRt hRtk hRtt hRts hSN hSNk hSNc hFP hHI ?hBU) ?post
  case post =>
    rintro v w' h' ⟨hv, hF, hfu, w1, hR, hF1⟩
    exact ⟨hv, hF, by omega, w1, hR, hF1⟩
  case hBU =>
    intro w1 h1 F dF hHI1 hF1 hfu1 hFo hFk hFc hFe b1 b2 b3 b4 b5 bo hsz
    have eo : ∀ o, o < w.heap.size → w1.objEntry o = w.objEntry o := fun o ho => obj_frame0 hF1 rfl ho
    have hl1 : ∀ o, o < w.heap.size → o < w1.heap.size := fun o ho => Nat.lt_of_lt_of_le ho hF1.heap_le
    have hG1 : dP.env < w1.envs.size := Nat.lt_of_lt_of_le hG hF1.envs_le
    have hGe1 : Scope.declLike? (w1.envEntry dBU.env) = some (bG, oG) := by
      rw [hBg, envEntry_frame0 hF1 hG]; exact hGe
    refine wp_mono (ReactBatched.bu_spec (n := m + 1) (K := K + CC) (rv := .undefined) (HI := HI)
      (fpF := (ReactClickContract.fpMouse dP.env).union fpH)
      (R := fun w' h' => ∃ v1 w3, P v1 w3 h' ∧ Frame (ReactClickContract.fpMouse dP.env) w3 w')
      (hl1 _ hBo) (by rw [eo _ hBo]; exact hBk) (by omega) hBcode hBcls hBmode (by rw [hBg]; exact hG1) hGe1
      hGI hGIv hGIm hGT hGTv hGQ hGQv hFo ⟨dF, hFk⟩ hHI1 ?hF ?hfpF) ?post1
    case post1 =>
      rintro v w' h' ⟨hv, hfu, hF, hI, w2, hR2, hF2⟩
      rw [hBg] at hF hI hF2
      exact ⟨hF, by omega, hI, w2, w1.envs.size, hR2, hF2⟩
    case hfpF =>
      intro p hp
      simp only [Footprint.union, List.mem_append, ReactClickContract.fpMouse, List.mem_cons, List.mem_nil_iff,
        or_false] at hp
      rcases hp with (rfl | rfl | rfl) | hp
      all_goals first
        | (rw [hBg]; exact ⟨hG1, fun _ => by simp⟩)
        | (have := hfpH p hp; rw [hBg]; exact ⟨Nat.lt_of_lt_of_le this.1 hF1.envs_le, this.2⟩)
    case hF =>
      intro w2 h2 _ hF2 hfu2 hIns
      rw [hBg] at hF2 hIns
      have eo2 : ∀ o, o < w1.heap.size → w2.objEntry o = w1.objEntry o := fun o ho => obj_frame0 hF2 rfl ho
      have hne : dP.env ≠ w.envs.size := Nat.ne_of_lt hG
      have hcl : ReactClickContract.Closure w2 F w.envs.size dP.env X (F64.fin false 0 (-1074)) ne := by
        obtain ⟨bm, hbm⟩ := bo
        obtain ⟨bw, hbw, -⟩ := declLike_frame hF2 hsz hbm
        refine ⟨Nat.lt_of_lt_of_le hFo hF2.heap_le, ⟨bw, hbw⟩, ⟨dF, by rw [eo2 _ hFo]; exact hFk, hFc, hFe⟩,
          BindIs.frame b1 hF2 hsz ?_, BindIs.frame b2 hF2 hsz ?_, BindIs.frame b3 hF2 hsz ?_,
          BindIs.frame b4 hF2 hsz ?_⟩
        all_goals simp [ReactBatched.fpI, Ne.symm hne]
      have hOn2 : ReactClickContract.OnClickOf w2 dP.env X H Bn Pr :=
        ReactClickContract.OnClickOf.frame (ReactClickContract.OnClickOf.frame hOn hF1 rfl hG (by simp)) hF2 rfl hG1
          (by simp [ReactBatched.fpI])
      refine wp_mono (hBub m w2 h2 F X H Bn Pr w.envs.size dP.env ne K P fpH hcl hOn2 (by omega) ?hh) ?post2
      case post2 =>
        rintro v w' h' ⟨hv, hfu, hF, hR⟩
        exact ⟨hv, hF, by omega, hR⟩
      case hh =>
        intro w3 h3 E hF3 hfu3
        refine hH w3 h3 E ?_ (BindIs.frame hIns hF3 (Nat.lt_of_lt_of_le hG1 hF2.envs_le)
          (by simp [ReactClickContract.fpMouse])) hfu3
        exact frame_mono (frame_trans (frame_trans hF1 hF2) hF3)
          (by intro p hp; simpa [fpPlug, Footprint.union] using hp)
          (by intro p hp; simpa [fpPlug, Footprint.union] using hp)
          (by simp [fpPlug, Footprint.union, ReactBatched.fpI, ReactClickContract.fpMouse])

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
/-- **`dispatchEvent(click, 0, container, e)`, the bubble pass**, for a click on the button (node `B`, fiber `X`, its
handler `H`): `findInstanceBlockingEvent` (`blocking_spec`), the plugin dispatch (`plugin_bubble`, React's closure
assumed), `clearIfContinuousEvent` (`cic_spec`). The handler's theorem `hH` is asked from any state framed from the
start by `fpB` and `fpPlug`, with the handler flag set. -/
theorem event_bubble {m : Nat} {h : σ} {HI : σ → Prop} {w : State} {g : EnvId} {CC : Nat}
    {bG : HashMap JSStr Binding} {oG : Option EnvId}
    {bdN bdE bdP bdCI bdT bdB bdR bdC bdNM bdK bdBU bdI bdRT bdRQ : Binding}
    {fo fE fP fCI fT fBT fC fN fBU E B X XA C Rt SN Ctn H Bn Pr : ObjId}
    {dD dE dP dCI dT dBT dC dN dBU : FuncData} {k : JSStr} {t : Value} {K : Nat} {fpH : Footprint}
    {P : Value → State → σ → Prop}
    {bw be bc xw xe xc aw ae ac yw ye yc cw ce cc dw de dc rw re rc qw qe qc pw pe pc sw se sc : Bool}
    (hBub : ReactClickContract.Bubble eng answer CC)
    (hlt : fo < w.heap.size) (hk : (w.objEntry fo).kind = .func dD) (hf : 3 * (K + CC + 2000) + 100 ≤ w.fuel)
    (hcode : dD.code = DEVGen.dispatchEvent_func) (hcls : dD.isClassCtor = false) (hmode : dD.thisMode = .strict)
    (hDg : dD.env = g)
    (hG : g < w.envs.size) (hGe : Scope.declLike? (w.envEntry g) = some (bG, oG))
    (hGN : bG[JSStr.ofString "_enabled"]? = some bdN) (hGNv : bdN.value = some (.bool true))
    (hGE : bG[JSStr.ofString "findInstanceBlockingEvent"]? = some bdE) (hGEv : bdE.value = some (.obj fE))
    (hGP : bG[JSStr.ofString "dispatchEventForPluginEventSystem"]? = some bdP) (hGPv : bdP.value = some (.obj fP))
    (hGCI : bG[JSStr.ofString "clearIfContinuousEvent"]? = some bdCI) (hGCIv : bdCI.value = some (.obj fCI))
    (hGT : bG[JSStr.ofString "getEventTarget"]? = some bdT) (hGTv : bdT.value = some (.obj fT))
    (hGB : bG[JSStr.ofString "findInstanceBlockingTarget"]? = some bdB) (hGBv : bdB.value = some (.obj fBT))
    (hGR : bG[JSStr.ofString "return_targetInst"]? = some bdR) (hGRm : bdR.mutable = true)
    (hGRv : bdR.value.isSome = true)
    (hGC : bG[JSStr.ofString "getClosestInstanceFromNode"]? = some bdC) (hGCv : bdC.value = some (.obj fC))
    (hGNM : bG[JSStr.ofString "getNearestMountedFiber"]? = some bdNM) (hGNMv : bdNM.value = some (.obj fN))
    (hGK : bG[JSStr.ofString "internalInstanceKey"]? = some bdK) (hGKv : bdK.value = some (.str k))
    (hGBU : bG[JSStr.ofString "batchedUpdates$1"]? = some bdBU) (hGBUv : bdBU.value = some (.obj fBU))
    (hGI : bG[JSStr.ofString "isInsideEventHandler"]? = some bdI) (hGIv : bdI.value = some (.bool false))
    (hGIm : bdI.mutable = true)
    (hGRT : bG[JSStr.ofString "restoreTarget"]? = some bdRT) (hGRTv : bdRT.value = some .null)
    (hGRQ : bG[JSStr.ofString "restoreQueue"]? = some bdRQ) (hGRQv : bdRQ.value = some .null)
    (hEo : fE < w.heap.size) (hEk : (w.objEntry fE).kind = .func dE)
    (hEcode : dE.code = FIBEGen.findInstanceBlockingEvent_func) (hEcls : dE.isClassCtor = false)
    (hEmode : dE.thisMode = .strict) (hEg : dE.env = g)
    (hPo : fP < w.heap.size) (hPk : (w.objEntry fP).kind = .func dP)
    (hPcode : dP.code = DEPGen.dispatchEventForPluginEventSystem_func) (hPcls : dP.isClassCtor = false)
    (hPmode : dP.thisMode = .strict) (hPg : dP.env = g)
    (hFP : (w.realms[dP.realm]!.intrinsics["%Function.prototype%"]?).isSome = true)
    (hCIo : fCI < w.heap.size) (hCIk : (w.objEntry fCI).kind = .func dCI)
    (hCIcode : dCI.code = CICGen.clearIfContinuousEvent_func) (hCIcls : dCI.isClassCtor = false)
    (hCImode : dCI.thisMode = .strict)
    (hTo : fT < w.heap.size) (hTk : (w.objEntry fT).kind = .func dT)
    (hTcode : dT.code = GETGen.getEventTarget_func) (hTcls : dT.isClassCtor = false) (hTmode : dT.thisMode = .strict)
    (hBo : fBT < w.heap.size) (hBk : (w.objEntry fBT).kind = .func dBT)
    (hBcode : dBT.code = FIBTGen.findInstanceBlockingTarget_func) (hBcls : dBT.isClassCtor = false)
    (hBmode : dBT.thisMode = .strict) (hBg : dBT.env = g)
    (hCo : fC < w.heap.size) (hCk : (w.objEntry fC).kind = .func dC)
    (hCcode : dC.code = GCIGen.getClosestInstanceFromNode_func) (hCcls : dC.isClassCtor = false)
    (hCmode : dC.thisMode = .strict) (hCg : dC.env = g)
    (hNo : fN < w.heap.size) (hNk : (w.objEntry fN).kind = .func dN)
    (hNcode : dN.code = GNMGen.getNearestMountedFiber_func) (hNcls : dN.isClassCtor = false)
    (hNmode : dN.thisMode = .strict)
    (hBUo : fBU < w.heap.size) (hBUk : (w.objEntry fBU).kind = .func dBU)
    (hBUcode : dBU.code = BUGen.fn2_func) (hBUcls : dBU.isClassCtor = false) (hBUmode : dBU.thisMode = .strict)
    (hBUg : dBU.env = g)
    (hB : B < w.heap.size) (hBpk : (w.objEntry B).kind.isPlain = true)
    (hBx : (w.objEntry B).props.get? (.str k) = some (.data (.obj X) bw be bc))
    (hX : X < w.heap.size) (hXk : (w.objEntry X).kind.isPlain = true)
    (hXt : (w.objEntry X).props.get? (.str "tag") = some (.data (.num (F64.fin false 5629499534213120 (-50))) xw xe xc))
    (hXa : (w.objEntry X).props.get? (.str "alternate") = some (.data (.obj XA) aw ae ac))
    (hXr : (w.objEntry X).props.get? (.str "return") = some (.data (.obj C) yw ye yc))
    (hC : C < w.heap.size) (hCpk : (w.objEntry C).kind.isPlain = true)
    (hCt : (w.objEntry C).props.get? (.str "tag") = some (.data (.num (F64.fin false 0 (-1074))) cw ce cc))
    (hCr : (w.objEntry C).props.get? (.str "return") = some (.data (.obj Rt) dw de dc))
    (hRt : Rt < w.heap.size) (hRtk : (w.objEntry Rt).kind.isPlain = true)
    (hRtr : (w.objEntry Rt).props.get? (.str "return") = some (.data .null rw re rc))
    (hRtt : (w.objEntry Rt).props.get? (.str "tag") =
      some (.data (.num (F64.fin false 6755399441055744 (-51))) qw qe qc))
    (hRts : (w.objEntry Rt).props.get? (.str "stateNode") = some (.data (.obj SN) sw se sc))
    (hSN : SN < w.heap.size) (hSNk : (w.objEntry SN).kind.isPlain = true)
    (hSNc : (w.objEntry SN).props.get? (.str "containerInfo") = some (.data (.obj Ctn) pw pe pc))
    (hTg : ReactHostContainer.DomRead2 eng answer HI (m + 2) w {} E "target" (.obj B))
    (hCU : ReactHostContainer.DomRead2 eng answer HI (m + 2) w {} B "correspondingUseElement" .undefined)
    (hNT : ReactHostContainer.DomRead2 eng answer HI (m + 2) w {} B "nodeType"
      (.num (F64.fin false 4503599627370496 (-52))))
    (hHI : HI h)
    (hOn : ReactClickContract.OnClickOf w g X H Bn Pr)
    (hfpH : ∀ p ∈ fpH.binds, p.1 < w.envs.size ∧ (p.1 = g → p.2 ∉ [JSStr.ofString "isInsideEventHandler",
      JSStr.ofString "restoreTarget", JSStr.ofString "restoreQueue", JSStr.ofString "clearIfContinuousEvent",
      JSStr.ofString "return_targetInst"]))
    (hfpHp : ∀ p ∈ fpH.props, p.1 ≠ fCI)
    (hH : ∀ w3 h3 (E' : Value), Frame ((ReactDispatchEvent.fpB g).union (fpPlug g)) w w3 →
      BindIs w3 g (JSStr.ofString "isInsideEventHandler") (.bool true) → K ≤ w3.fuel →
      WP eng answer m h3 (callImpl eng (.obj H) .undefined #[E']) w3 fun v w' h' => Frame fpH w3 w' ∧ P v w' h') :
    WP eng answer (m + 5) h (callImpl eng (.obj fo) t
      #[.str (JSStr.ofString "click"), .num (F64.fin false 0 (-1074)), .obj Ctn, .obj E]) w fun v w' h' =>
      v = .undefined ∧ w.fuel ≤ w'.fuel + 3 * (K + CC + 2000) + 100 ∧
      BindIs w' g (JSStr.ofString "return_targetInst") (.obj X) ∧
      Frame ((ReactDispatchEvent.fpB g).union
        ((ReactBatched.fpI g).union ((ReactClickContract.fpMouse g).union fpH))) w w' ∧
      ∃ w1, (∃ w4, (BindIs w4 g (JSStr.ofString "isInsideEventHandler") (.bool false) ∧
        ∃ w2 e', (∃ v1 w3, P v1 w3 h' ∧ Frame (ReactClickContract.fpMouse g) w3 w2) ∧
          Frame (ReactBatched.fpJ g e') w2 w4) ∧ Frame {} w4 w1) ∧ Frame {} w1 w' := by
  subst hDg
  refine wp_mono (ReactDispatchEvent.dev_spec (n := m + 3) (K := K + CC + 2000) (HI := HI) (tI := .obj X)
    (fpP := (ReactBatched.fpI dD.env).union ((ReactClickContract.fpMouse dD.env).union fpH))
    (P := fun w1 h' => ∃ w4, (BindIs w4 dD.env (JSStr.ofString "isInsideEventHandler") (.bool false) ∧
        ∃ w2 e', (∃ v1 w3, P v1 w3 h' ∧ Frame (ReactClickContract.fpMouse dD.env) w3 w2) ∧
          Frame (ReactBatched.fpJ dD.env e') w2 w4) ∧ Frame {} w4 w1)
    hlt hk hf hcode hcls hmode hG hGe hGN hGNv hGE hGEv hGP hGPv hGCI hGCIv hEo ⟨dE, hEk⟩ hPo ⟨dP, hPk⟩
    hCIo ⟨dCI, hCIk⟩ hHI ?hB ?hP ?hfpP ?hfpPp ?hC) ?post
  case post =>
    rintro v w' h' ⟨hv, hfu, hF, hR, w1, hP1, hF1⟩
    exact ⟨hv, hfu, hR, hF, w1, hP1, hF1⟩
  case hB =>
    intro w1 h1 hHI1 hF1 hfu1
    have eo : ∀ o, o < w.heap.size → w1.objEntry o = w.objEntry o := fun o ho => obj_frame0 hF1 rfl ho
    have hl1 : ∀ o, o < w.heap.size → o < w1.heap.size := fun o ho => Nat.lt_of_lt_of_le ho hF1.heap_le
    have hGe1 : Scope.declLike? (w1.envEntry dD.env) = some (bG, oG) := by rw [envEntry_frame0 hF1 hG]; exact hGe
    refine wp_mono (blocking_spec (m := m + 1) (HI := HI) (E := E) (X := X) (hl1 _ hEo) (by rw [eo _ hEo]; exact hEk)
      (by omega) hEcode hEcls hEmode hEg (Nat.lt_of_lt_of_le hG hF1.envs_le) hGe1 hGT hGTv hGB hGBv hGR hGRm hGRv
      hGC hGCv hGNM hGNMv hGK hGKv (hl1 _ hTo) (by rw [eo _ hTo]; exact hTk) hTcode hTcls hTmode
      (hl1 _ hBo) (by rw [eo _ hBo]; exact hBk) hBcode hBcls hBmode hBg
      (hl1 _ hCo) (by rw [eo _ hCo]; exact hCk) hCcode hCcls hCmode hCg
      (hl1 _ hNo) (by rw [eo _ hNo]; exact hNk) hNcode hNcls hNmode
      (hl1 _ hB) (by rw [eo _ hB]; exact hBpk) (by rw [eo _ hB]; exact hBx)
      (hl1 _ hX) (by rw [eo _ hX]; exact hXk) (by rw [eo _ hX]; exact hXt) (by rw [eo _ hX]; exact hXa)
      (by rw [eo _ hX]; exact hXr) (hl1 _ hC) (by rw [eo _ hC]; exact hCpk) (by rw [eo _ hC]; exact hCr)
      (hl1 _ hRt) (by rw [eo _ hRt]; exact hRtk) (by rw [eo _ hRt]; exact hRtr) (by rw [eo _ hRt]; exact hRtt)
      (domRead2_frame hTg hF1) (domRead2_frame hCU hF1) (domRead2_frame hNT hF1) hHI1) ?postB
    case postB =>
      rintro v w' h' ⟨hv, hF, hfu, hR, hHI'⟩
      exact ⟨hv, hF, by omega, hR, hHI'⟩
  case hP =>
    intro w1 h1 hHI1 hF1 hfu1
    have eo : ∀ o, o < w.heap.size → w1.objEntry o = w.objEntry o := fun o ho => obj_frame0 hF1 rfl ho
    have hl1 : ∀ o, o < w.heap.size → o < w1.heap.size := fun o ho => Nat.lt_of_lt_of_le ho hF1.heap_le
    obtain ⟨bw1, hd1, hbw1⟩ := declLike_frame hF1 hG hGe
    have r : ∀ x, x ≠ JSStr.ofString "return_targetInst" → bw1[x]? = bG[x]? := fun x hx =>
      hbw1 x (by simp [ReactDispatchEvent.fpB]; exact hx)
    refine wp_mono (plugin_bubble (m := m) (CC := CC) (K := K) (P := P) (fpH := fpH) (H := H) hBub hHI1
      (hl1 _ hPo) (by rw [eo _ hPo]; exact hPk) (by omega) hPcode hPcls hPmode hPg
      (Nat.lt_of_lt_of_le hG hF1.envs_le) hd1 (by rw [r _ (by decide)]; exact hGBU) hGBUv
      (by rw [r _ (by decide)]; exact hGI) hGIv hGIm (by rw [r _ (by decide)]; exact hGRT) hGRTv
      (by rw [r _ (by decide)]; exact hGRQ) hGRQv (hl1 _ hBUo) (by rw [eo _ hBUo]; exact hBUk) hBUcode hBUcls
      hBUmode hBUg (hl1 _ hX) (by rw [eo _ hX]; exact hXk) (by rw [eo _ hX]; exact hXt) (by rw [eo _ hX]; exact hXr)
      (hl1 _ hC) (by rw [eo _ hC]; exact hCpk) (by rw [eo _ hC]; exact hCt) (by rw [eo _ hC]; exact hCr)
      (hl1 _ hRt) (by rw [eo _ hRt]; exact hRtk) (by rw [eo _ hRt]; exact hRtt) (by rw [eo _ hRt]; exact hRts)
      (hl1 _ hSN) (by rw [eo _ hSN]; exact hSNk) (by rw [eo _ hSN]; exact hSNc)
      (by rw [hF1.realms_eq]; exact hFP)
      (ReactClickContract.OnClickOf.frame hOn hF1 rfl hG (by simp [ReactDispatchEvent.fpB]))
      (fun p hp => ⟨Nat.lt_of_lt_of_le (hfpH p hp).1 hF1.envs_le, fun hg hm => (hfpH p hp).2 hg
        (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm ⊢; rcases hm with h | h | h <;> simp [h])⟩)
      (fun w3 h3 E' hF3 hI3 hfu3 => hH w3 h3 E' (frame_trans hF1 hF3) hI3 hfu3)) ?postP
    case postP =>
      rintro v w' h' ⟨hv, hF, hfu, w4, hR, hF4⟩
      exact ⟨hF, by omega, w4, hR, hF4⟩
  case hfpP =>
    intro p hp
    simp only [Footprint.union, List.mem_append, ReactBatched.fpI, ReactClickContract.fpMouse, List.mem_cons,
      List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | (rfl | rfl | rfl) | hp
    all_goals first
      | exact ⟨hG, fun _ => by simp⟩
      | exact ⟨(hfpH p hp).1, fun hg hm => (hfpH p hp).2 hg (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm ⊢; rcases hm with h | h <;> simp [h])⟩
  case hfpPp =>
    intro p hp
    simp only [Footprint.union, List.mem_append, ReactBatched.fpI, ReactClickContract.fpMouse, List.not_mem_nil,
      false_or] at hp
    exact hfpHp p hp
  case hC =>
    intro w1 h1 hF1 hfu1
    refine wp_mono (ReactClearContinuous.cic_spec (Nat.lt_of_lt_of_le hCIo hF1.heap_le)
      (by rw [kind_frame hF1 hCIo]; exact hCIk) (by omega) hCIcode hCIcls hCImode) ?postC
    rintro v w' h' ⟨hF, hfu, rfl⟩
    exact ⟨hF, by omega, rfl⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
/-- **`dispatchDiscreteEvent(click, 0, container, e)`, the bubble pass**: the event's priority and transition set
around `dispatchEvent` (`event_bubble`), restored after; the handler's theorem `hH` is asked from any state framed
from the start by `FPD`, `fpB` and `fpPlug`, with the transition null, the priority discrete (2), the handler flag set. -/
theorem click_bubble {m : Nat} {h : σ} {HI : σ → Prop} {w : State} {g : EnvId} {CC : Nat}
    {bG : HashMap JSStr Binding} {oG : Option EnvId}
    {bdST bdSD bdDE bdKP bdN bdE bdP bdCI bdT bdB bdR bdC bdNM bdK bdBU bdI bdRT bdRQ : Binding}
    {fo fD fE fP fCI fT fBT fC fN fBU E B X XA C Rt SN Ctn H Bn Pr : ObjId}
    {dDD dD dE dP dCI dT dBT dC dN dBU : FuncData} {k : JSStr} {t : Value} {K : Nat} {fpH : Footprint}
    {P : Value → State → σ → Prop} {RSI RDSI : ObjId} {tv pv : Value} {te tc rpe rpc : Bool} {kP : JSStr}
    {bw be bc xw xe xc aw ae ac yw ye yc cw ce cc dw de dc rw re rc qw qe qc pw pe pc sw se sc : Bool}
    (hBub : ReactClickContract.Bubble eng answer CC)
    (hlt : fo < w.heap.size) (hk : (w.objEntry fo).kind = .func dDD) (hf : 3 * (K + CC + 2000) + 400 ≤ w.fuel)
    (hcode : dDD.code = DDEGen.dispatchDiscreteEvent_func) (hcls : dDD.isClassCtor = false)
    (hmode : dDD.thisMode = .strict) (hDDg : dDD.env = g)
    (hDo : fD < w.heap.size) (hDk : (w.objEntry fD).kind = .func dD)
    (hDcode : dD.code = DEVGen.dispatchEvent_func) (hDcls : dD.isClassCtor = false) (hDmode : dD.thisMode = .strict)
    (hDg : dD.env = g)
    (hGST : bG[JSStr.ofString "ReactSharedInternals"]? = some bdST) (hGSTv : bdST.value = some (.obj RSI))
    (hGSD : bG[JSStr.ofString "ReactDOMSharedInternals"]? = some bdSD) (hGSDv : bdSD.value = some (.obj RDSI))
    (hGDE : bG[JSStr.ofString "dispatchEvent"]? = some bdDE) (hGDEv : bdDE.value = some (.obj fD))
    (hRSI : RSI < w.heap.size) (hRSIk : (w.objEntry RSI).kind.isPlain = true)
    (hRSIt : (w.objEntry RSI).props.get? (.str (JSStr.ofString "T")) = some (.data tv true te tc))
    (hRDSI : RDSI < w.heap.size) (hRDSIk : (w.objEntry RDSI).kind.isPlain = true)
    (hRDSIp : (w.objEntry RDSI).props.get? (.str (JSStr.ofString "p")) = some (.data pv true rpe rpc))
    (dTD : RSI ≠ RDSI) (dTE : RSI ≠ fD) (dDE : RDSI ≠ fD)
    (hGKP : bG[JSStr.ofString "internalPropsKey"]? = some bdKP) (hGKPv : bdKP.value = some (.str kP))
    (hGKPm : bdKP.mutable = true)
    (hkT : k ≠ JSStr.ofString "T" ∧ k ≠ JSStr.ofString "p") (hkPT : kP ≠ JSStr.ofString "T" ∧ kP ≠ JSStr.ofString "p")
    (hG : g < w.envs.size) (hGe : Scope.declLike? (w.envEntry g) = some (bG, oG))
    (hGN : bG[JSStr.ofString "_enabled"]? = some bdN) (hGNv : bdN.value = some (.bool true))
    (hGE : bG[JSStr.ofString "findInstanceBlockingEvent"]? = some bdE) (hGEv : bdE.value = some (.obj fE))
    (hGP : bG[JSStr.ofString "dispatchEventForPluginEventSystem"]? = some bdP) (hGPv : bdP.value = some (.obj fP))
    (hGCI : bG[JSStr.ofString "clearIfContinuousEvent"]? = some bdCI) (hGCIv : bdCI.value = some (.obj fCI))
    (hGT : bG[JSStr.ofString "getEventTarget"]? = some bdT) (hGTv : bdT.value = some (.obj fT))
    (hGB : bG[JSStr.ofString "findInstanceBlockingTarget"]? = some bdB) (hGBv : bdB.value = some (.obj fBT))
    (hGR : bG[JSStr.ofString "return_targetInst"]? = some bdR) (hGRm : bdR.mutable = true)
    (hGRv : bdR.value.isSome = true)
    (hGC : bG[JSStr.ofString "getClosestInstanceFromNode"]? = some bdC) (hGCv : bdC.value = some (.obj fC))
    (hGNM : bG[JSStr.ofString "getNearestMountedFiber"]? = some bdNM) (hGNMv : bdNM.value = some (.obj fN))
    (hGK : bG[JSStr.ofString "internalInstanceKey"]? = some bdK) (hGKv : bdK.value = some (.str k))
    (hGBU : bG[JSStr.ofString "batchedUpdates$1"]? = some bdBU) (hGBUv : bdBU.value = some (.obj fBU))
    (hGI : bG[JSStr.ofString "isInsideEventHandler"]? = some bdI) (hGIv : bdI.value = some (.bool false))
    (hGIm : bdI.mutable = true)
    (hGRT : bG[JSStr.ofString "restoreTarget"]? = some bdRT) (hGRTv : bdRT.value = some .null)
    (hGRQ : bG[JSStr.ofString "restoreQueue"]? = some bdRQ) (hGRQv : bdRQ.value = some .null)
    (hEo : fE < w.heap.size) (hEk : (w.objEntry fE).kind = .func dE)
    (hEcode : dE.code = FIBEGen.findInstanceBlockingEvent_func) (hEcls : dE.isClassCtor = false)
    (hEmode : dE.thisMode = .strict) (hEg : dE.env = g)
    (hPo : fP < w.heap.size) (hPk : (w.objEntry fP).kind = .func dP)
    (hPcode : dP.code = DEPGen.dispatchEventForPluginEventSystem_func) (hPcls : dP.isClassCtor = false)
    (hPmode : dP.thisMode = .strict) (hPg : dP.env = g)
    (hFP : (w.realms[dP.realm]!.intrinsics["%Function.prototype%"]?).isSome = true)
    (hCIo : fCI < w.heap.size) (hCIk : (w.objEntry fCI).kind = .func dCI)
    (hCIcode : dCI.code = CICGen.clearIfContinuousEvent_func) (hCIcls : dCI.isClassCtor = false)
    (hCImode : dCI.thisMode = .strict)
    (hTo : fT < w.heap.size) (hTk : (w.objEntry fT).kind = .func dT)
    (hTcode : dT.code = GETGen.getEventTarget_func) (hTcls : dT.isClassCtor = false) (hTmode : dT.thisMode = .strict)
    (hBo : fBT < w.heap.size) (hBk : (w.objEntry fBT).kind = .func dBT)
    (hBcode : dBT.code = FIBTGen.findInstanceBlockingTarget_func) (hBcls : dBT.isClassCtor = false)
    (hBmode : dBT.thisMode = .strict) (hBg : dBT.env = g)
    (hCo : fC < w.heap.size) (hCk : (w.objEntry fC).kind = .func dC)
    (hCcode : dC.code = GCIGen.getClosestInstanceFromNode_func) (hCcls : dC.isClassCtor = false)
    (hCmode : dC.thisMode = .strict) (hCg : dC.env = g)
    (hNo : fN < w.heap.size) (hNk : (w.objEntry fN).kind = .func dN)
    (hNcode : dN.code = GNMGen.getNearestMountedFiber_func) (hNcls : dN.isClassCtor = false)
    (hNmode : dN.thisMode = .strict)
    (hBUo : fBU < w.heap.size) (hBUk : (w.objEntry fBU).kind = .func dBU)
    (hBUcode : dBU.code = BUGen.fn2_func) (hBUcls : dBU.isClassCtor = false) (hBUmode : dBU.thisMode = .strict)
    (hBUg : dBU.env = g)
    (hB : B < w.heap.size) (hBpk : (w.objEntry B).kind.isPlain = true)
    (hBx : (w.objEntry B).props.get? (.str k) = some (.data (.obj X) bw be bc))
    (hX : X < w.heap.size) (hXk : (w.objEntry X).kind.isPlain = true)
    (hXt : (w.objEntry X).props.get? (.str "tag") = some (.data (.num (F64.fin false 5629499534213120 (-50))) xw xe xc))
    (hXa : (w.objEntry X).props.get? (.str "alternate") = some (.data (.obj XA) aw ae ac))
    (hXr : (w.objEntry X).props.get? (.str "return") = some (.data (.obj C) yw ye yc))
    (hC : C < w.heap.size) (hCpk : (w.objEntry C).kind.isPlain = true)
    (hCt : (w.objEntry C).props.get? (.str "tag") = some (.data (.num (F64.fin false 0 (-1074))) cw ce cc))
    (hCr : (w.objEntry C).props.get? (.str "return") = some (.data (.obj Rt) dw de dc))
    (hRt : Rt < w.heap.size) (hRtk : (w.objEntry Rt).kind.isPlain = true)
    (hRtr : (w.objEntry Rt).props.get? (.str "return") = some (.data .null rw re rc))
    (hRtt : (w.objEntry Rt).props.get? (.str "tag") =
      some (.data (.num (F64.fin false 6755399441055744 (-51))) qw qe qc))
    (hRts : (w.objEntry Rt).props.get? (.str "stateNode") = some (.data (.obj SN) sw se sc))
    (hSN : SN < w.heap.size) (hSNk : (w.objEntry SN).kind.isPlain = true)
    (hSNc : (w.objEntry SN).props.get? (.str "containerInfo") = some (.data (.obj Ctn) pw pe pc))
    (hTg : ReactHostContainer.DomRead2 eng answer HI (m + 2) w (ReactDispatchDiscrete.FPD RSI RDSI) E "target" (.obj B))
    (hCU : ReactHostContainer.DomRead2 eng answer HI (m + 2) w (ReactDispatchDiscrete.FPD RSI RDSI) B "correspondingUseElement" .undefined)
    (hNT : ReactHostContainer.DomRead2 eng answer HI (m + 2) w (ReactDispatchDiscrete.FPD RSI RDSI) B "nodeType"
      (.num (F64.fin false 4503599627370496 (-52))))
    (hHI : HI h)
    (hOn : ReactClickContract.OnClickOf w g X H Bn Pr)
    (hfpH : ∀ p ∈ fpH.binds, p.1 < w.envs.size ∧ (p.1 = g → p.2 ∉ [JSStr.ofString "isInsideEventHandler",
      JSStr.ofString "restoreTarget", JSStr.ofString "restoreQueue", JSStr.ofString "clearIfContinuousEvent",
      JSStr.ofString "ReactSharedInternals", JSStr.ofString "ReactDOMSharedInternals", JSStr.ofString "return_targetInst"]))
    (hfpHp : ∀ p ∈ fpH.props, p.1 ≠ fCI ∧ p ≠ (RSI, .str (JSStr.ofString "T")) ∧ p ≠ (RDSI, .str (JSStr.ofString "p")))
    (hH : ∀ w3 h3 (E' : Value),
      Frame ((ReactDispatchDiscrete.FPD RSI RDSI).union ((ReactDispatchEvent.fpB g).union (fpPlug g))) w w3 →
      ReactFacts.PropIs w3 RSI (JSStr.ofString "T") .null →
      ReactFacts.PropIs w3 RDSI (JSStr.ofString "p") (.num (F64.fin false 4503599627370496 (-51))) →
      BindIs w3 g (JSStr.ofString "isInsideEventHandler") (.bool true) → K ≤ w3.fuel →
      WP eng answer m h3 (callImpl eng (.obj H) .undefined #[E']) w3 fun v w' h' => Frame fpH w3 w' ∧ P v w' h') :
    WP eng answer (m + 6) h (callImpl eng (.obj fo) t
      #[.str (JSStr.ofString "click"), .num (F64.fin false 0 (-1074)), .obj Ctn, .obj E]) w fun v w' h' =>
      v = .undefined ∧ w.fuel ≤ w'.fuel + 3 * (K + CC + 2000) + 400 ∧
      Frame ((ReactDispatchDiscrete.FPD RSI RDSI).union ((ReactDispatchEvent.fpB g).union
        ((ReactBatched.fpI g).union ((ReactClickContract.fpMouse g).union fpH)))) w w' ∧
      ReactFacts.PropIs w' RSI (JSStr.ofString "T") tv ∧ ReactFacts.PropIs w' RDSI (JSStr.ofString "p") pv ∧
      BindIs w' g (JSStr.ofString "return_targetInst") (.obj X) ∧
      ∃ w0, (∃ w1, (∃ w4, (BindIs w4 g (JSStr.ofString "isInsideEventHandler") (.bool false) ∧
        ∃ w2 e', (∃ v1 w3, P v1 w3 h' ∧ Frame (ReactClickContract.fpMouse g) w3 w2) ∧
          Frame (ReactBatched.fpJ g e') w2 w4) ∧ Frame {} w4 w1) ∧ Frame {} w1 w0) ∧
        Frame (ReactDispatchDiscrete.FPD RSI RDSI) w0 w' := by
  subst hDDg
  refine wp_mono (ReactDispatchDiscrete.dde_spec (n := m + 4) (K := 3 * (K + CC + 2000) + 100) (HI := HI)
    (dn := .str (JSStr.ofString "click")) (fl := .num (F64.fin false 0 (-1074))) (ct := .obj Ctn) (ne := .obj E)
    (fpE := (ReactDispatchEvent.fpB dDD.env).union
      ((ReactBatched.fpI dDD.env).union ((ReactClickContract.fpMouse dDD.env).union fpH)))
    (P := fun w0 h' => BindIs w0 dDD.env (JSStr.ofString "return_targetInst") (.obj X) ∧ ∃ w1, (∃ w4, (BindIs w4 dDD.env (JSStr.ofString "isInsideEventHandler") (.bool false) ∧
        ∃ w2 e', (∃ v1 w3, P v1 w3 h' ∧ Frame (ReactClickContract.fpMouse dDD.env) w3 w2) ∧
          Frame (ReactBatched.fpJ dDD.env e') w2 w4) ∧ Frame {} w4 w1) ∧ Frame {} w1 w0)
    hlt hk (by omega) hcode hcls hmode hG hGe hGST hGSTv hGSD hGSDv hGDE hGDEv hRSI hRSIk hRSIt hRDSI hRDSIk
    hRDSIp hDo ⟨dD, hDk⟩ dTD dTE dDE hHI ?hD ?hfpE ?hfpEp) ?post
  case post =>
    rintro v w' h' ⟨hv, hfu, hF, hT, hp, w0, ⟨hR0, hP0⟩, hF0⟩
    exact ⟨hv, by omega, hF, hT, hp, BindIs.frame hR0 hF0 (bindIs_lt hR0) (by simp [ReactDispatchDiscrete.FPD]),
      w0, hP0, hF0⟩
  case hfpE =>
    intro p hp
    simp only [Footprint.union, List.mem_append, ReactDispatchEvent.fpB, ReactBatched.fpI,
      ReactClickContract.fpMouse, List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | (rfl | rfl | rfl) | hp
    all_goals first
      | exact ⟨hG, fun _ => by simp⟩
      | exact ⟨(hfpH p hp).1, fun hg hm => (hfpH p hp).2 hg (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm ⊢; rcases hm with h | h <;> simp [h])⟩
  case hfpEp =>
    intro p hp
    simp only [Footprint.union, List.mem_append, ReactDispatchEvent.fpB, ReactBatched.fpI,
      ReactClickContract.fpMouse, List.not_mem_nil, false_or] at hp
    exact (hfpHp p hp).2
  case hD =>
    intro w1 h1 hHI1 hF1 hfu1 hT1 hp1
    have pr : ∀ o (k : JSStr), o < w.heap.size → k ≠ JSStr.ofString "T" → k ≠ JSStr.ofString "p" →
        (w1.objEntry o).props.get? (.str k) = (w.objEntry o).props.get? (.str k) := fun o k ho h1' h2' =>
      props_frame hF1 ho (by
        cases hc : (ReactDispatchDiscrete.FPD RSI RDSI).props.contains (o, .str k)
        · rfl
        · exfalso
          simp [ReactDispatchDiscrete.FPD] at hc
          rcases hc with ⟨-, hc⟩ | ⟨-, hc⟩
          · exact h1' hc
          · exact h2' hc)
    have pk : ∀ o, o < w.heap.size → (w1.objEntry o).kind = (w.objEntry o).kind := fun o ho => kind_frame hF1 ho
    have hl1 : ∀ o, o < w.heap.size → o < w1.heap.size := fun o ho => Nat.lt_of_lt_of_le ho hF1.heap_le
    have hGe1 : Scope.declLike? (w1.envEntry dDD.env) = some (bG, oG) := by
      rw [envEntry_frame hF1 hG (by simp [ReactDispatchDiscrete.FPD])]; exact hGe
    have hKP : BindIs w dDD.env (JSStr.ofString "internalPropsKey") (.str kP) := ⟨bG, oG, bdKP, hGe, hGKP, hGKPv, hGKPm⟩
    refine wp_mono (event_bubble (m := m) (HI := HI) (CC := CC) (K := K) (P := P) (fpH := fpH) (k := k) hBub
      (hl1 _ hDo) (by rw [pk _ hDo]; exact hDk) (by omega) hDcode hDcls hDmode hDg
      (Nat.lt_of_lt_of_le hG hF1.envs_le) hGe1 hGN hGNv hGE hGEv hGP hGPv hGCI hGCIv hGT hGTv hGB hGBv hGR hGRm hGRv
      hGC hGCv hGNM hGNMv hGK hGKv hGBU hGBUv hGI hGIv hGIm hGRT hGRTv hGRQ hGRQv
      (hl1 _ hEo) (by rw [pk _ hEo]; exact hEk) hEcode hEcls hEmode hEg
      (hl1 _ hPo) (by rw [pk _ hPo]; exact hPk) hPcode hPcls hPmode hPg (by rw [hF1.realms_eq]; exact hFP)
      (hl1 _ hCIo) (by rw [pk _ hCIo]; exact hCIk) hCIcode hCIcls hCImode
      (hl1 _ hTo) (by rw [pk _ hTo]; exact hTk) hTcode hTcls hTmode
      (hl1 _ hBo) (by rw [pk _ hBo]; exact hBk) hBcode hBcls hBmode hBg
      (hl1 _ hCo) (by rw [pk _ hCo]; exact hCk) hCcode hCcls hCmode hCg
      (hl1 _ hNo) (by rw [pk _ hNo]; exact hNk) hNcode hNcls hNmode
      (hl1 _ hBUo) (by rw [pk _ hBUo]; exact hBUk) hBUcode hBUcls hBUmode hBUg
      (hl1 _ hB) (by rw [pk _ hB]; exact hBpk) (by rw [pr _ _ hB hkT.1 hkT.2]; exact hBx)
      (hl1 _ hX) (by rw [pk _ hX]; exact hXk) (by rw [pr _ _ hX (by decide) (by decide)]; exact hXt)
      (by rw [pr _ _ hX (by decide) (by decide)]; exact hXa) (by rw [pr _ _ hX (by decide) (by decide)]; exact hXr)
      (hl1 _ hC) (by rw [pk _ hC]; exact hCpk) (by rw [pr _ _ hC (by decide) (by decide)]; exact hCt)
      (by rw [pr _ _ hC (by decide) (by decide)]; exact hCr)
      (hl1 _ hRt) (by rw [pk _ hRt]; exact hRtk) (by rw [pr _ _ hRt (by decide) (by decide)]; exact hRtr)
      (by rw [pr _ _ hRt (by decide) (by decide)]; exact hRtt) (by rw [pr _ _ hRt (by decide) (by decide)]; exact hRts)
      (hl1 _ hSN) (by rw [pk _ hSN]; exact hSNk) (by rw [pr _ _ hSN (by decide) (by decide)]; exact hSNc)
      (domRead2_framed hTg hF1) (domRead2_framed hCU hF1) (domRead2_framed hNT hF1) hHI1
      (ReactClickContract.OnClickOf.frame' hOn hF1 hG (by simp [ReactDispatchDiscrete.FPD]) hKP (by
        intro p hp
        simp [ReactDispatchDiscrete.FPD] at hp
        rcases hp with rfl | rfl <;> simp [Ne.symm hkPT.1, Ne.symm hkPT.2]))
      (fun p hp => ⟨Nat.lt_of_lt_of_le (hfpH p hp).1 hF1.envs_le, fun hg hm => (hfpH p hp).2 hg
        (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm ⊢; rcases hm with h | h | h | h | h <;> simp [h])⟩)
      (fun p hp => (hfpHp p hp).1)
      (fun w3 h3 E' hF3 hI3 hfu3 => hH w3 h3 E' (frame_trans hF1 hF3)
        (ReactFacts.PropIs.frame hT1 hF3 (hl1 _ hRSI) (by simp [fpPlug, Footprint.union, ReactDispatchEvent.fpB,
          ReactBatched.fpI, ReactClickContract.fpMouse]))
        (ReactFacts.PropIs.frame hp1 hF3 (hl1 _ hRDSI) (by simp [fpPlug, Footprint.union, ReactDispatchEvent.fpB,
          ReactBatched.fpI, ReactClickContract.fpMouse])) hI3 hfu3)) ?postD
    case postD =>
      rintro v w' h' ⟨hv, hfu, hR, hF, w0, hP0, hF0⟩
      exact ⟨hF, by omega, hR, w0, hP0, hF0⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
/-- **The capture pass's plugin dispatch** (`dispatchEventForPluginEventSystem(click, 4, e, X, container)`): its outer
part (`dep_spec`), `batchedUpdates$1` (`bu_spec`) and React's closure (the `Capture` contract: no `onClickCapture`,
nothing called or written); the handler flag set and cleared, the host invariant kept. -/
theorem plugin_capture {m : Nat} {h : σ} {w : State} {g : EnvId} {CC : Nat}
    {bG : HashMap JSStr Binding} {oG : Option EnvId} {bdB bdI bdT bdQ : Binding}
    {fo fBU X C Rt SN Ctn : ObjId} {dP dBU : FuncData} {ne t : Value} {K : Nat} {HI : σ → Prop}
    {xw xe xc yw ye yc cw ce cc dw de dc rw re rc qw qe qc pw pe pc : Bool}
    (hCap : ReactClickContract.Capture eng answer CC) (hHI : HI h)
    (hlt : fo < w.heap.size) (hk : (w.objEntry fo).kind = .func dP) (hf : K + CC + 400 ≤ w.fuel)
    (hcode : dP.code = DEPGen.dispatchEventForPluginEventSystem_func) (hcls : dP.isClassCtor = false)
    (hmode : dP.thisMode = .strict) (hPg : dP.env = g)
    (hG : g < w.envs.size) (hGe : Scope.declLike? (w.envEntry g) = some (bG, oG))
    (hGB : bG[JSStr.ofString "batchedUpdates$1"]? = some bdB) (hGBv : bdB.value = some (.obj fBU))
    (hGI : bG[JSStr.ofString "isInsideEventHandler"]? = some bdI) (hGIv : bdI.value = some (.bool false))
    (hGIm : bdI.mutable = true)
    (hGT : bG[JSStr.ofString "restoreTarget"]? = some bdT) (hGTv : bdT.value = some .null)
    (hGQ : bG[JSStr.ofString "restoreQueue"]? = some bdQ) (hGQv : bdQ.value = some .null)
    (hBo : fBU < w.heap.size) (hBk : (w.objEntry fBU).kind = .func dBU)
    (hBcode : dBU.code = BUGen.fn2_func) (hBcls : dBU.isClassCtor = false) (hBmode : dBU.thisMode = .strict)
    (hBg : dBU.env = g)
    (hX : X < w.heap.size) (hXk : (w.objEntry X).kind.isPlain = true)
    (hXt : (w.objEntry X).props.get? (.str "tag") = some (.data (.num (F64.fin false 5629499534213120 (-50))) xw xe xc))
    (hXr : (w.objEntry X).props.get? (.str "return") = some (.data (.obj C) yw ye yc))
    (hC : C < w.heap.size) (hCk : (w.objEntry C).kind.isPlain = true)
    (hCt : (w.objEntry C).props.get? (.str "tag") = some (.data (.num (F64.fin false 0 (-1074))) cw ce cc))
    (hCr : (w.objEntry C).props.get? (.str "return") = some (.data (.obj Rt) dw de dc))
    (hRt : Rt < w.heap.size) (hRtk : (w.objEntry Rt).kind.isPlain = true)
    (hRtt : (w.objEntry Rt).props.get? (.str "tag") =
      some (.data (.num (F64.fin false 6755399441055744 (-51))) rw re rc))
    (hRts : (w.objEntry Rt).props.get? (.str "stateNode") = some (.data (.obj SN) qw qe qc))
    (hSN : SN < w.heap.size) (hSNk : (w.objEntry SN).kind.isPlain = true)
    (hSNc : (w.objEntry SN).props.get? (.str "containerInfo") = some (.data (.obj Ctn) pw pe pc))
    (hFP : (w.realms[dP.realm]!.intrinsics["%Function.prototype%"]?).isSome = true)
    :
    WP eng answer (m + 4) h (callImpl eng (.obj fo) t
      #[.str (JSStr.ofString "click"), .num (F64.fin false 4503599627370496 (-50)), ne, .obj X, .obj Ctn]) w
      fun v w' h' =>
      v = .undefined ∧ Frame ((ReactBatched.fpI g).union {}) w w' ∧ w.fuel ≤ w'.fuel + K + CC + 400 ∧
      ∃ w1, (BindIs w1 g (JSStr.ofString "isInsideEventHandler") (.bool false) ∧
        ∃ w2 e', HI h' ∧ Frame (ReactBatched.fpJ g e') w2 w1) ∧ Frame {} w1 w' := by
  subst hPg
  refine wp_mono (ReactPluginDispatch.dep_spec (n := m + 3) (K := K + CC + 100) (HI := HI)
    (fp := (ReactBatched.fpI dP.env).union {})
    (R := fun w' h' => BindIs w' dP.env (JSStr.ofString "isInsideEventHandler") (.bool false) ∧
      ∃ w2 e', HI h' ∧ Frame (ReactBatched.fpJ dP.env e') w2 w')
    hlt hk (by omega) hcode hcls hmode (Or.inr rfl) hG hGe hGB hGBv hBo ⟨dBU, hBk⟩ hX hXk hXt hXr hC hCk hCt hCr
    hRt hRtk hRtt hRts hSN hSNk hSNc hFP hHI ?hBU) ?post
  case post =>
    rintro v w' h' ⟨hv, hF, hfu, w1, hR, hF1⟩
    exact ⟨hv, hF, by omega, w1, hR, hF1⟩
  case hBU =>
    intro w1 h1 F dF hHI1 hF1 hfu1 hFo hFk hFc hFe b1 b2 b3 b4 b5 bo hsz
    have eo : ∀ o, o < w.heap.size → w1.objEntry o = w.objEntry o := fun o ho => obj_frame0 hF1 rfl ho
    have hl1 : ∀ o, o < w.heap.size → o < w1.heap.size := fun o ho => Nat.lt_of_lt_of_le ho hF1.heap_le
    have hG1 : dP.env < w1.envs.size := Nat.lt_of_lt_of_le hG hF1.envs_le
    have hGe1 : Scope.declLike? (w1.envEntry dBU.env) = some (bG, oG) := by
      rw [hBg, envEntry_frame0 hF1 hG]; exact hGe
    refine wp_mono (ReactBatched.bu_spec (n := m + 1) (K := K + CC) (rv := .undefined) (HI := HI)
      (fpF := {}) (R := fun _ h' => HI h')
      (hl1 _ hBo) (by rw [eo _ hBo]; exact hBk) (by omega) hBcode hBcls hBmode (by rw [hBg]; exact hG1) hGe1
      hGI hGIv hGIm hGT hGTv hGQ hGQv hFo ⟨dF, hFk⟩ hHI1 ?hF ?hfpF) ?post1
    case post1 =>
      rintro v w' h' ⟨hv, hfu, hF, hI, w2, hR2, hF2⟩
      rw [hBg] at hF hI hF2
      exact ⟨hF, by omega, hI, w2, w1.envs.size, hR2, hF2⟩
    case hfpF => intro p hp; simp at hp
    case hF =>
      intro w2 h2 hHI2 hF2 hfu2 hIns
      rw [hBg] at hF2 hIns
      have eo2 : ∀ o, o < w1.heap.size → w2.objEntry o = w1.objEntry o := fun o ho => obj_frame0 hF2 rfl ho
      have hne : dP.env ≠ w.envs.size := Nat.ne_of_lt hG
      have hcl : ReactClickContract.Closure w2 F w.envs.size dP.env X (F64.fin false 4503599627370496 (-50)) ne := by
        obtain ⟨bm, hbm⟩ := bo
        obtain ⟨bw, hbw, -⟩ := declLike_frame hF2 hsz hbm
        refine ⟨Nat.lt_of_lt_of_le hFo hF2.heap_le, ⟨bw, hbw⟩, ⟨dF, by rw [eo2 _ hFo]; exact hFk, hFc, hFe⟩,
          BindIs.frame b1 hF2 hsz ?_, BindIs.frame b2 hF2 hsz ?_, BindIs.frame b3 hF2 hsz ?_,
          BindIs.frame b4 hF2 hsz ?_⟩
        all_goals simp [ReactBatched.fpI, Ne.symm hne]
      refine wp_mono (hCap m w2 h2 F X w.envs.size dP.env ne hcl (by omega)) ?post2
      rintro v w' h' ⟨hv, hfu, hF, rfl⟩
      exact ⟨hv, hF, by omega, hHI2⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
/-- **`dispatchEvent(click, 4, container, e)`, the capture pass**: as `event_bubble`, with the capture pass's plugin
dispatch (`plugin_capture`: no `onClickCapture`); the host invariant kept. -/
theorem event_capture {m : Nat} {h : σ} {HI : σ → Prop} {w : State} {g : EnvId} {CC : Nat}
    {bG : HashMap JSStr Binding} {oG : Option EnvId}
    {bdN bdE bdP bdCI bdT bdB bdR bdC bdNM bdK bdBU bdI bdRT bdRQ : Binding}
    {fo fE fP fCI fT fBT fC fN fBU E B X XA C Rt SN Ctn : ObjId}
    {dD dE dP dCI dT dBT dC dN dBU : FuncData} {k : JSStr} {t : Value} {K : Nat}
    {bw be bc xw xe xc aw ae ac yw ye yc cw ce cc dw de dc rw re rc qw qe qc pw pe pc sw se sc : Bool}
    (hCap : ReactClickContract.Capture eng answer CC)
    (hlt : fo < w.heap.size) (hk : (w.objEntry fo).kind = .func dD) (hf : 3 * (K + CC + 2000) + 100 ≤ w.fuel)
    (hcode : dD.code = DEVGen.dispatchEvent_func) (hcls : dD.isClassCtor = false) (hmode : dD.thisMode = .strict)
    (hDg : dD.env = g)
    (hG : g < w.envs.size) (hGe : Scope.declLike? (w.envEntry g) = some (bG, oG))
    (hGN : bG[JSStr.ofString "_enabled"]? = some bdN) (hGNv : bdN.value = some (.bool true))
    (hGE : bG[JSStr.ofString "findInstanceBlockingEvent"]? = some bdE) (hGEv : bdE.value = some (.obj fE))
    (hGP : bG[JSStr.ofString "dispatchEventForPluginEventSystem"]? = some bdP) (hGPv : bdP.value = some (.obj fP))
    (hGCI : bG[JSStr.ofString "clearIfContinuousEvent"]? = some bdCI) (hGCIv : bdCI.value = some (.obj fCI))
    (hGT : bG[JSStr.ofString "getEventTarget"]? = some bdT) (hGTv : bdT.value = some (.obj fT))
    (hGB : bG[JSStr.ofString "findInstanceBlockingTarget"]? = some bdB) (hGBv : bdB.value = some (.obj fBT))
    (hGR : bG[JSStr.ofString "return_targetInst"]? = some bdR) (hGRm : bdR.mutable = true)
    (hGRv : bdR.value.isSome = true)
    (hGC : bG[JSStr.ofString "getClosestInstanceFromNode"]? = some bdC) (hGCv : bdC.value = some (.obj fC))
    (hGNM : bG[JSStr.ofString "getNearestMountedFiber"]? = some bdNM) (hGNMv : bdNM.value = some (.obj fN))
    (hGK : bG[JSStr.ofString "internalInstanceKey"]? = some bdK) (hGKv : bdK.value = some (.str k))
    (hGBU : bG[JSStr.ofString "batchedUpdates$1"]? = some bdBU) (hGBUv : bdBU.value = some (.obj fBU))
    (hGI : bG[JSStr.ofString "isInsideEventHandler"]? = some bdI) (hGIv : bdI.value = some (.bool false))
    (hGIm : bdI.mutable = true)
    (hGRT : bG[JSStr.ofString "restoreTarget"]? = some bdRT) (hGRTv : bdRT.value = some .null)
    (hGRQ : bG[JSStr.ofString "restoreQueue"]? = some bdRQ) (hGRQv : bdRQ.value = some .null)
    (hEo : fE < w.heap.size) (hEk : (w.objEntry fE).kind = .func dE)
    (hEcode : dE.code = FIBEGen.findInstanceBlockingEvent_func) (hEcls : dE.isClassCtor = false)
    (hEmode : dE.thisMode = .strict) (hEg : dE.env = g)
    (hPo : fP < w.heap.size) (hPk : (w.objEntry fP).kind = .func dP)
    (hPcode : dP.code = DEPGen.dispatchEventForPluginEventSystem_func) (hPcls : dP.isClassCtor = false)
    (hPmode : dP.thisMode = .strict) (hPg : dP.env = g)
    (hFP : (w.realms[dP.realm]!.intrinsics["%Function.prototype%"]?).isSome = true)
    (hCIo : fCI < w.heap.size) (hCIk : (w.objEntry fCI).kind = .func dCI)
    (hCIcode : dCI.code = CICGen.clearIfContinuousEvent_func) (hCIcls : dCI.isClassCtor = false)
    (hCImode : dCI.thisMode = .strict)
    (hTo : fT < w.heap.size) (hTk : (w.objEntry fT).kind = .func dT)
    (hTcode : dT.code = GETGen.getEventTarget_func) (hTcls : dT.isClassCtor = false) (hTmode : dT.thisMode = .strict)
    (hBo : fBT < w.heap.size) (hBk : (w.objEntry fBT).kind = .func dBT)
    (hBcode : dBT.code = FIBTGen.findInstanceBlockingTarget_func) (hBcls : dBT.isClassCtor = false)
    (hBmode : dBT.thisMode = .strict) (hBg : dBT.env = g)
    (hCo : fC < w.heap.size) (hCk : (w.objEntry fC).kind = .func dC)
    (hCcode : dC.code = GCIGen.getClosestInstanceFromNode_func) (hCcls : dC.isClassCtor = false)
    (hCmode : dC.thisMode = .strict) (hCg : dC.env = g)
    (hNo : fN < w.heap.size) (hNk : (w.objEntry fN).kind = .func dN)
    (hNcode : dN.code = GNMGen.getNearestMountedFiber_func) (hNcls : dN.isClassCtor = false)
    (hNmode : dN.thisMode = .strict)
    (hBUo : fBU < w.heap.size) (hBUk : (w.objEntry fBU).kind = .func dBU)
    (hBUcode : dBU.code = BUGen.fn2_func) (hBUcls : dBU.isClassCtor = false) (hBUmode : dBU.thisMode = .strict)
    (hBUg : dBU.env = g)
    (hB : B < w.heap.size) (hBpk : (w.objEntry B).kind.isPlain = true)
    (hBx : (w.objEntry B).props.get? (.str k) = some (.data (.obj X) bw be bc))
    (hX : X < w.heap.size) (hXk : (w.objEntry X).kind.isPlain = true)
    (hXt : (w.objEntry X).props.get? (.str "tag") = some (.data (.num (F64.fin false 5629499534213120 (-50))) xw xe xc))
    (hXa : (w.objEntry X).props.get? (.str "alternate") = some (.data (.obj XA) aw ae ac))
    (hXr : (w.objEntry X).props.get? (.str "return") = some (.data (.obj C) yw ye yc))
    (hC : C < w.heap.size) (hCpk : (w.objEntry C).kind.isPlain = true)
    (hCt : (w.objEntry C).props.get? (.str "tag") = some (.data (.num (F64.fin false 0 (-1074))) cw ce cc))
    (hCr : (w.objEntry C).props.get? (.str "return") = some (.data (.obj Rt) dw de dc))
    (hRt : Rt < w.heap.size) (hRtk : (w.objEntry Rt).kind.isPlain = true)
    (hRtr : (w.objEntry Rt).props.get? (.str "return") = some (.data .null rw re rc))
    (hRtt : (w.objEntry Rt).props.get? (.str "tag") =
      some (.data (.num (F64.fin false 6755399441055744 (-51))) qw qe qc))
    (hRts : (w.objEntry Rt).props.get? (.str "stateNode") = some (.data (.obj SN) sw se sc))
    (hSN : SN < w.heap.size) (hSNk : (w.objEntry SN).kind.isPlain = true)
    (hSNc : (w.objEntry SN).props.get? (.str "containerInfo") = some (.data (.obj Ctn) pw pe pc))
    (hTg : ReactHostContainer.DomRead2 eng answer HI (m + 2) w {} E "target" (.obj B))
    (hCU : ReactHostContainer.DomRead2 eng answer HI (m + 2) w {} B "correspondingUseElement" .undefined)
    (hNT : ReactHostContainer.DomRead2 eng answer HI (m + 2) w {} B "nodeType"
      (.num (F64.fin false 4503599627370496 (-52))))
    (hHI : HI h)
    :
    WP eng answer (m + 5) h (callImpl eng (.obj fo) t
      #[.str (JSStr.ofString "click"), .num (F64.fin false 4503599627370496 (-50)), .obj Ctn, .obj E]) w fun v w' h' =>
      v = .undefined ∧ w.fuel ≤ w'.fuel + 3 * (K + CC + 2000) + 100 ∧
      BindIs w' g (JSStr.ofString "return_targetInst") (.obj X) ∧
      Frame ((ReactDispatchEvent.fpB g).union
        ((ReactBatched.fpI g).union {})) w w' ∧
      ∃ w1, (∃ w4, (BindIs w4 g (JSStr.ofString "isInsideEventHandler") (.bool false) ∧
        ∃ w2 e', HI h' ∧ Frame (ReactBatched.fpJ g e') w2 w4) ∧ Frame {} w4 w1) ∧ Frame {} w1 w' := by
  subst hDg
  refine wp_mono (ReactDispatchEvent.dev_spec (n := m + 3) (K := K + CC + 2000) (HI := HI) (tI := .obj X)
    (fpP := (ReactBatched.fpI dD.env).union {})
    (P := fun w1 h' => ∃ w4, (BindIs w4 dD.env (JSStr.ofString "isInsideEventHandler") (.bool false) ∧
        ∃ w2 e', HI h' ∧ Frame (ReactBatched.fpJ dD.env e') w2 w4) ∧ Frame {} w4 w1)
    hlt hk hf hcode hcls hmode hG hGe hGN hGNv hGE hGEv hGP hGPv hGCI hGCIv hEo ⟨dE, hEk⟩ hPo ⟨dP, hPk⟩
    hCIo ⟨dCI, hCIk⟩ hHI ?hB ?hP ?hfpP ?hfpPp ?hC) ?post
  case post =>
    rintro v w' h' ⟨hv, hfu, hF, hR, w1, hP1, hF1⟩
    exact ⟨hv, hfu, hR, hF, w1, hP1, hF1⟩
  case hB =>
    intro w1 h1 hHI1 hF1 hfu1
    have eo : ∀ o, o < w.heap.size → w1.objEntry o = w.objEntry o := fun o ho => obj_frame0 hF1 rfl ho
    have hl1 : ∀ o, o < w.heap.size → o < w1.heap.size := fun o ho => Nat.lt_of_lt_of_le ho hF1.heap_le
    have hGe1 : Scope.declLike? (w1.envEntry dD.env) = some (bG, oG) := by rw [envEntry_frame0 hF1 hG]; exact hGe
    refine wp_mono (blocking_spec (m := m + 1) (HI := HI) (E := E) (X := X) (hl1 _ hEo) (by rw [eo _ hEo]; exact hEk)
      (by omega) hEcode hEcls hEmode hEg (Nat.lt_of_lt_of_le hG hF1.envs_le) hGe1 hGT hGTv hGB hGBv hGR hGRm hGRv
      hGC hGCv hGNM hGNMv hGK hGKv (hl1 _ hTo) (by rw [eo _ hTo]; exact hTk) hTcode hTcls hTmode
      (hl1 _ hBo) (by rw [eo _ hBo]; exact hBk) hBcode hBcls hBmode hBg
      (hl1 _ hCo) (by rw [eo _ hCo]; exact hCk) hCcode hCcls hCmode hCg
      (hl1 _ hNo) (by rw [eo _ hNo]; exact hNk) hNcode hNcls hNmode
      (hl1 _ hB) (by rw [eo _ hB]; exact hBpk) (by rw [eo _ hB]; exact hBx)
      (hl1 _ hX) (by rw [eo _ hX]; exact hXk) (by rw [eo _ hX]; exact hXt) (by rw [eo _ hX]; exact hXa)
      (by rw [eo _ hX]; exact hXr) (hl1 _ hC) (by rw [eo _ hC]; exact hCpk) (by rw [eo _ hC]; exact hCr)
      (hl1 _ hRt) (by rw [eo _ hRt]; exact hRtk) (by rw [eo _ hRt]; exact hRtr) (by rw [eo _ hRt]; exact hRtt)
      (domRead2_frame hTg hF1) (domRead2_frame hCU hF1) (domRead2_frame hNT hF1) hHI1) ?postB
    case postB =>
      rintro v w' h' ⟨hv, hF, hfu, hR, hHI'⟩
      exact ⟨hv, hF, by omega, hR, hHI'⟩
  case hP =>
    intro w1 h1 hHI1 hF1 hfu1
    have eo : ∀ o, o < w.heap.size → w1.objEntry o = w.objEntry o := fun o ho => obj_frame0 hF1 rfl ho
    have hl1 : ∀ o, o < w.heap.size → o < w1.heap.size := fun o ho => Nat.lt_of_lt_of_le ho hF1.heap_le
    obtain ⟨bw1, hd1, hbw1⟩ := declLike_frame hF1 hG hGe
    have r : ∀ x, x ≠ JSStr.ofString "return_targetInst" → bw1[x]? = bG[x]? := fun x hx =>
      hbw1 x (by simp [ReactDispatchEvent.fpB]; exact hx)
    refine wp_mono (plugin_capture (m := m) (CC := CC) (K := K) hCap hHI1
      (hl1 _ hPo) (by rw [eo _ hPo]; exact hPk) (by omega) hPcode hPcls hPmode hPg
      (Nat.lt_of_lt_of_le hG hF1.envs_le) hd1 (by rw [r _ (by decide)]; exact hGBU) hGBUv
      (by rw [r _ (by decide)]; exact hGI) hGIv hGIm (by rw [r _ (by decide)]; exact hGRT) hGRTv
      (by rw [r _ (by decide)]; exact hGRQ) hGRQv (hl1 _ hBUo) (by rw [eo _ hBUo]; exact hBUk) hBUcode hBUcls
      hBUmode hBUg (hl1 _ hX) (by rw [eo _ hX]; exact hXk) (by rw [eo _ hX]; exact hXt) (by rw [eo _ hX]; exact hXr)
      (hl1 _ hC) (by rw [eo _ hC]; exact hCpk) (by rw [eo _ hC]; exact hCt) (by rw [eo _ hC]; exact hCr)
      (hl1 _ hRt) (by rw [eo _ hRt]; exact hRtk) (by rw [eo _ hRt]; exact hRtt) (by rw [eo _ hRt]; exact hRts)
      (hl1 _ hSN) (by rw [eo _ hSN]; exact hSNk) (by rw [eo _ hSN]; exact hSNc)
      (by rw [hF1.realms_eq]; exact hFP)
      ) ?postP
    case postP =>
      rintro v w' h' ⟨hv, hF, hfu, w4, hR, hF4⟩
      exact ⟨hF, by omega, w4, hR, hF4⟩
  case hfpP =>
    intro p hp
    simp only [Footprint.union, List.mem_append, ReactBatched.fpI, List.mem_cons, List.mem_nil_iff, or_false,
      List.not_mem_nil] at hp
    subst hp
    exact ⟨hG, fun _ => by simp⟩
  case hfpPp =>
    intro p hp
    simp [Footprint.union, ReactBatched.fpI] at hp
  case hC =>
    intro w1 h1 hF1 hfu1
    refine wp_mono (ReactClearContinuous.cic_spec (Nat.lt_of_lt_of_le hCIo hF1.heap_le)
      (by rw [kind_frame hF1 hCIo]; exact hCIk) (by omega) hCIcode hCIcls hCImode) ?postC
    rintro v w' h' ⟨hF, hfu, rfl⟩
    exact ⟨hF, by omega, rfl⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
/-- **`dispatchDiscreteEvent(click, 4, container, e)`, the capture pass**: the event's priority and transition set
around `dispatchEvent` (`event_bubble`), restored after; the handler's theorem `hH` is asked from any state framed
from the start by `FPD`, `fpB` and `fpPlug`, with the transition null, the priority discrete (2), the handler flag set. -/
theorem click_capture {m : Nat} {h : σ} {HI : σ → Prop} {w : State} {g : EnvId} {CC : Nat}
    {bG : HashMap JSStr Binding} {oG : Option EnvId}
    {bdST bdSD bdDE bdKP bdN bdE bdP bdCI bdT bdB bdR bdC bdNM bdK bdBU bdI bdRT bdRQ : Binding}
    {fo fD fE fP fCI fT fBT fC fN fBU E B X XA C Rt SN Ctn : ObjId}
    {dDD dD dE dP dCI dT dBT dC dN dBU : FuncData} {k : JSStr} {t : Value} {K : Nat} {RSI RDSI : ObjId} {tv pv : Value} {te tc rpe rpc : Bool} {kP : JSStr}
    {bw be bc xw xe xc aw ae ac yw ye yc cw ce cc dw de dc rw re rc qw qe qc pw pe pc sw se sc : Bool}
    (hCap : ReactClickContract.Capture eng answer CC)
    (hlt : fo < w.heap.size) (hk : (w.objEntry fo).kind = .func dDD) (hf : 3 * (K + CC + 2000) + 400 ≤ w.fuel)
    (hcode : dDD.code = DDEGen.dispatchDiscreteEvent_func) (hcls : dDD.isClassCtor = false)
    (hmode : dDD.thisMode = .strict) (hDDg : dDD.env = g)
    (hDo : fD < w.heap.size) (hDk : (w.objEntry fD).kind = .func dD)
    (hDcode : dD.code = DEVGen.dispatchEvent_func) (hDcls : dD.isClassCtor = false) (hDmode : dD.thisMode = .strict)
    (hDg : dD.env = g)
    (hGST : bG[JSStr.ofString "ReactSharedInternals"]? = some bdST) (hGSTv : bdST.value = some (.obj RSI))
    (hGSD : bG[JSStr.ofString "ReactDOMSharedInternals"]? = some bdSD) (hGSDv : bdSD.value = some (.obj RDSI))
    (hGDE : bG[JSStr.ofString "dispatchEvent"]? = some bdDE) (hGDEv : bdDE.value = some (.obj fD))
    (hRSI : RSI < w.heap.size) (hRSIk : (w.objEntry RSI).kind.isPlain = true)
    (hRSIt : (w.objEntry RSI).props.get? (.str (JSStr.ofString "T")) = some (.data tv true te tc))
    (hRDSI : RDSI < w.heap.size) (hRDSIk : (w.objEntry RDSI).kind.isPlain = true)
    (hRDSIp : (w.objEntry RDSI).props.get? (.str (JSStr.ofString "p")) = some (.data pv true rpe rpc))
    (dTD : RSI ≠ RDSI) (dTE : RSI ≠ fD) (dDE : RDSI ≠ fD)
    (hGKP : bG[JSStr.ofString "internalPropsKey"]? = some bdKP) (hGKPv : bdKP.value = some (.str kP))
    (hGKPm : bdKP.mutable = true)
    (hkT : k ≠ JSStr.ofString "T" ∧ k ≠ JSStr.ofString "p") (hkPT : kP ≠ JSStr.ofString "T" ∧ kP ≠ JSStr.ofString "p")
    (hG : g < w.envs.size) (hGe : Scope.declLike? (w.envEntry g) = some (bG, oG))
    (hGN : bG[JSStr.ofString "_enabled"]? = some bdN) (hGNv : bdN.value = some (.bool true))
    (hGE : bG[JSStr.ofString "findInstanceBlockingEvent"]? = some bdE) (hGEv : bdE.value = some (.obj fE))
    (hGP : bG[JSStr.ofString "dispatchEventForPluginEventSystem"]? = some bdP) (hGPv : bdP.value = some (.obj fP))
    (hGCI : bG[JSStr.ofString "clearIfContinuousEvent"]? = some bdCI) (hGCIv : bdCI.value = some (.obj fCI))
    (hGT : bG[JSStr.ofString "getEventTarget"]? = some bdT) (hGTv : bdT.value = some (.obj fT))
    (hGB : bG[JSStr.ofString "findInstanceBlockingTarget"]? = some bdB) (hGBv : bdB.value = some (.obj fBT))
    (hGR : bG[JSStr.ofString "return_targetInst"]? = some bdR) (hGRm : bdR.mutable = true)
    (hGRv : bdR.value.isSome = true)
    (hGC : bG[JSStr.ofString "getClosestInstanceFromNode"]? = some bdC) (hGCv : bdC.value = some (.obj fC))
    (hGNM : bG[JSStr.ofString "getNearestMountedFiber"]? = some bdNM) (hGNMv : bdNM.value = some (.obj fN))
    (hGK : bG[JSStr.ofString "internalInstanceKey"]? = some bdK) (hGKv : bdK.value = some (.str k))
    (hGBU : bG[JSStr.ofString "batchedUpdates$1"]? = some bdBU) (hGBUv : bdBU.value = some (.obj fBU))
    (hGI : bG[JSStr.ofString "isInsideEventHandler"]? = some bdI) (hGIv : bdI.value = some (.bool false))
    (hGIm : bdI.mutable = true)
    (hGRT : bG[JSStr.ofString "restoreTarget"]? = some bdRT) (hGRTv : bdRT.value = some .null)
    (hGRQ : bG[JSStr.ofString "restoreQueue"]? = some bdRQ) (hGRQv : bdRQ.value = some .null)
    (hEo : fE < w.heap.size) (hEk : (w.objEntry fE).kind = .func dE)
    (hEcode : dE.code = FIBEGen.findInstanceBlockingEvent_func) (hEcls : dE.isClassCtor = false)
    (hEmode : dE.thisMode = .strict) (hEg : dE.env = g)
    (hPo : fP < w.heap.size) (hPk : (w.objEntry fP).kind = .func dP)
    (hPcode : dP.code = DEPGen.dispatchEventForPluginEventSystem_func) (hPcls : dP.isClassCtor = false)
    (hPmode : dP.thisMode = .strict) (hPg : dP.env = g)
    (hFP : (w.realms[dP.realm]!.intrinsics["%Function.prototype%"]?).isSome = true)
    (hCIo : fCI < w.heap.size) (hCIk : (w.objEntry fCI).kind = .func dCI)
    (hCIcode : dCI.code = CICGen.clearIfContinuousEvent_func) (hCIcls : dCI.isClassCtor = false)
    (hCImode : dCI.thisMode = .strict)
    (hTo : fT < w.heap.size) (hTk : (w.objEntry fT).kind = .func dT)
    (hTcode : dT.code = GETGen.getEventTarget_func) (hTcls : dT.isClassCtor = false) (hTmode : dT.thisMode = .strict)
    (hBo : fBT < w.heap.size) (hBk : (w.objEntry fBT).kind = .func dBT)
    (hBcode : dBT.code = FIBTGen.findInstanceBlockingTarget_func) (hBcls : dBT.isClassCtor = false)
    (hBmode : dBT.thisMode = .strict) (hBg : dBT.env = g)
    (hCo : fC < w.heap.size) (hCk : (w.objEntry fC).kind = .func dC)
    (hCcode : dC.code = GCIGen.getClosestInstanceFromNode_func) (hCcls : dC.isClassCtor = false)
    (hCmode : dC.thisMode = .strict) (hCg : dC.env = g)
    (hNo : fN < w.heap.size) (hNk : (w.objEntry fN).kind = .func dN)
    (hNcode : dN.code = GNMGen.getNearestMountedFiber_func) (hNcls : dN.isClassCtor = false)
    (hNmode : dN.thisMode = .strict)
    (hBUo : fBU < w.heap.size) (hBUk : (w.objEntry fBU).kind = .func dBU)
    (hBUcode : dBU.code = BUGen.fn2_func) (hBUcls : dBU.isClassCtor = false) (hBUmode : dBU.thisMode = .strict)
    (hBUg : dBU.env = g)
    (hB : B < w.heap.size) (hBpk : (w.objEntry B).kind.isPlain = true)
    (hBx : (w.objEntry B).props.get? (.str k) = some (.data (.obj X) bw be bc))
    (hX : X < w.heap.size) (hXk : (w.objEntry X).kind.isPlain = true)
    (hXt : (w.objEntry X).props.get? (.str "tag") = some (.data (.num (F64.fin false 5629499534213120 (-50))) xw xe xc))
    (hXa : (w.objEntry X).props.get? (.str "alternate") = some (.data (.obj XA) aw ae ac))
    (hXr : (w.objEntry X).props.get? (.str "return") = some (.data (.obj C) yw ye yc))
    (hC : C < w.heap.size) (hCpk : (w.objEntry C).kind.isPlain = true)
    (hCt : (w.objEntry C).props.get? (.str "tag") = some (.data (.num (F64.fin false 0 (-1074))) cw ce cc))
    (hCr : (w.objEntry C).props.get? (.str "return") = some (.data (.obj Rt) dw de dc))
    (hRt : Rt < w.heap.size) (hRtk : (w.objEntry Rt).kind.isPlain = true)
    (hRtr : (w.objEntry Rt).props.get? (.str "return") = some (.data .null rw re rc))
    (hRtt : (w.objEntry Rt).props.get? (.str "tag") =
      some (.data (.num (F64.fin false 6755399441055744 (-51))) qw qe qc))
    (hRts : (w.objEntry Rt).props.get? (.str "stateNode") = some (.data (.obj SN) sw se sc))
    (hSN : SN < w.heap.size) (hSNk : (w.objEntry SN).kind.isPlain = true)
    (hSNc : (w.objEntry SN).props.get? (.str "containerInfo") = some (.data (.obj Ctn) pw pe pc))
    (hTg : ReactHostContainer.DomRead2 eng answer HI (m + 2) w (ReactDispatchDiscrete.FPD RSI RDSI) E "target" (.obj B))
    (hCU : ReactHostContainer.DomRead2 eng answer HI (m + 2) w (ReactDispatchDiscrete.FPD RSI RDSI) B "correspondingUseElement" .undefined)
    (hNT : ReactHostContainer.DomRead2 eng answer HI (m + 2) w (ReactDispatchDiscrete.FPD RSI RDSI) B "nodeType"
      (.num (F64.fin false 4503599627370496 (-52))))
    (hHI : HI h)
    :
    WP eng answer (m + 6) h (callImpl eng (.obj fo) t
      #[.str (JSStr.ofString "click"), .num (F64.fin false 4503599627370496 (-50)), .obj Ctn, .obj E]) w fun v w' h' =>
      v = .undefined ∧ w.fuel ≤ w'.fuel + 3 * (K + CC + 2000) + 400 ∧
      Frame ((ReactDispatchDiscrete.FPD RSI RDSI).union ((ReactDispatchEvent.fpB g).union
        ((ReactBatched.fpI g).union {}))) w w' ∧
      ReactFacts.PropIs w' RSI (JSStr.ofString "T") tv ∧ ReactFacts.PropIs w' RDSI (JSStr.ofString "p") pv ∧
      BindIs w' g (JSStr.ofString "return_targetInst") (.obj X) ∧
      ∃ w0, (∃ w1, (∃ w4, (BindIs w4 g (JSStr.ofString "isInsideEventHandler") (.bool false) ∧
        ∃ w2 e', HI h' ∧ Frame (ReactBatched.fpJ g e') w2 w4) ∧ Frame {} w4 w1) ∧ Frame {} w1 w0) ∧
        Frame (ReactDispatchDiscrete.FPD RSI RDSI) w0 w' := by
  subst hDDg
  refine wp_mono (ReactDispatchDiscrete.dde_spec (n := m + 4) (K := 3 * (K + CC + 2000) + 100) (HI := HI)
    (dn := .str (JSStr.ofString "click")) (fl := .num (F64.fin false 4503599627370496 (-50))) (ct := .obj Ctn) (ne := .obj E)
    (fpE := (ReactDispatchEvent.fpB dDD.env).union
      ((ReactBatched.fpI dDD.env).union {}))
    (P := fun w0 h' => BindIs w0 dDD.env (JSStr.ofString "return_targetInst") (.obj X) ∧ ∃ w1, (∃ w4, (BindIs w4 dDD.env (JSStr.ofString "isInsideEventHandler") (.bool false) ∧
        ∃ w2 e', HI h' ∧ Frame (ReactBatched.fpJ dDD.env e') w2 w4) ∧ Frame {} w4 w1) ∧ Frame {} w1 w0)
    hlt hk (by omega) hcode hcls hmode hG hGe hGST hGSTv hGSD hGSDv hGDE hGDEv hRSI hRSIk hRSIt hRDSI hRDSIk
    hRDSIp hDo ⟨dD, hDk⟩ dTD dTE dDE hHI ?hD ?hfpE ?hfpEp) ?post
  case post =>
    rintro v w' h' ⟨hv, hfu, hF, hT, hp, w0, ⟨hR0, hP0⟩, hF0⟩
    exact ⟨hv, by omega, hF, hT, hp, BindIs.frame hR0 hF0 (bindIs_lt hR0) (by simp [ReactDispatchDiscrete.FPD]),
      w0, hP0, hF0⟩
  case hfpE =>
    intro p hp
    simp only [Footprint.union, List.mem_append, ReactDispatchEvent.fpB, ReactBatched.fpI, List.mem_cons,
      List.mem_nil_iff, or_false, List.not_mem_nil] at hp
    rcases hp with rfl | rfl
    all_goals exact ⟨hG, fun _ => by simp⟩
  case hfpEp =>
    intro p hp
    simp [Footprint.union, ReactDispatchEvent.fpB, ReactBatched.fpI] at hp
  case hD =>
    intro w1 h1 hHI1 hF1 hfu1 hT1 hp1
    have pr : ∀ o (k : JSStr), o < w.heap.size → k ≠ JSStr.ofString "T" → k ≠ JSStr.ofString "p" →
        (w1.objEntry o).props.get? (.str k) = (w.objEntry o).props.get? (.str k) := fun o k ho h1' h2' =>
      props_frame hF1 ho (by
        cases hc : (ReactDispatchDiscrete.FPD RSI RDSI).props.contains (o, .str k)
        · rfl
        · exfalso
          simp [ReactDispatchDiscrete.FPD] at hc
          rcases hc with ⟨-, hc⟩ | ⟨-, hc⟩
          · exact h1' hc
          · exact h2' hc)
    have pk : ∀ o, o < w.heap.size → (w1.objEntry o).kind = (w.objEntry o).kind := fun o ho => kind_frame hF1 ho
    have hl1 : ∀ o, o < w.heap.size → o < w1.heap.size := fun o ho => Nat.lt_of_lt_of_le ho hF1.heap_le
    have hGe1 : Scope.declLike? (w1.envEntry dDD.env) = some (bG, oG) := by
      rw [envEntry_frame hF1 hG (by simp [ReactDispatchDiscrete.FPD])]; exact hGe
    have hKP : BindIs w dDD.env (JSStr.ofString "internalPropsKey") (.str kP) := ⟨bG, oG, bdKP, hGe, hGKP, hGKPv, hGKPm⟩
    refine wp_mono (event_capture (m := m) (HI := HI) (CC := CC) (K := K) (k := k) hCap
      (hl1 _ hDo) (by rw [pk _ hDo]; exact hDk) (by omega) hDcode hDcls hDmode hDg
      (Nat.lt_of_lt_of_le hG hF1.envs_le) hGe1 hGN hGNv hGE hGEv hGP hGPv hGCI hGCIv hGT hGTv hGB hGBv hGR hGRm hGRv
      hGC hGCv hGNM hGNMv hGK hGKv hGBU hGBUv hGI hGIv hGIm hGRT hGRTv hGRQ hGRQv
      (hl1 _ hEo) (by rw [pk _ hEo]; exact hEk) hEcode hEcls hEmode hEg
      (hl1 _ hPo) (by rw [pk _ hPo]; exact hPk) hPcode hPcls hPmode hPg (by rw [hF1.realms_eq]; exact hFP)
      (hl1 _ hCIo) (by rw [pk _ hCIo]; exact hCIk) hCIcode hCIcls hCImode
      (hl1 _ hTo) (by rw [pk _ hTo]; exact hTk) hTcode hTcls hTmode
      (hl1 _ hBo) (by rw [pk _ hBo]; exact hBk) hBcode hBcls hBmode hBg
      (hl1 _ hCo) (by rw [pk _ hCo]; exact hCk) hCcode hCcls hCmode hCg
      (hl1 _ hNo) (by rw [pk _ hNo]; exact hNk) hNcode hNcls hNmode
      (hl1 _ hBUo) (by rw [pk _ hBUo]; exact hBUk) hBUcode hBUcls hBUmode hBUg
      (hl1 _ hB) (by rw [pk _ hB]; exact hBpk) (by rw [pr _ _ hB hkT.1 hkT.2]; exact hBx)
      (hl1 _ hX) (by rw [pk _ hX]; exact hXk) (by rw [pr _ _ hX (by decide) (by decide)]; exact hXt)
      (by rw [pr _ _ hX (by decide) (by decide)]; exact hXa) (by rw [pr _ _ hX (by decide) (by decide)]; exact hXr)
      (hl1 _ hC) (by rw [pk _ hC]; exact hCpk) (by rw [pr _ _ hC (by decide) (by decide)]; exact hCt)
      (by rw [pr _ _ hC (by decide) (by decide)]; exact hCr)
      (hl1 _ hRt) (by rw [pk _ hRt]; exact hRtk) (by rw [pr _ _ hRt (by decide) (by decide)]; exact hRtr)
      (by rw [pr _ _ hRt (by decide) (by decide)]; exact hRtt) (by rw [pr _ _ hRt (by decide) (by decide)]; exact hRts)
      (hl1 _ hSN) (by rw [pk _ hSN]; exact hSNk) (by rw [pr _ _ hSN (by decide) (by decide)]; exact hSNc)
      (domRead2_framed hTg hF1) (domRead2_framed hCU hF1) (domRead2_framed hNT hF1) hHI1
      ) ?postD
    case postD =>
      rintro v w' h' ⟨hv, hfu, hR, hF, w0, hP0, hF0⟩
      exact ⟨hF, by omega, hR, w0, hP0, hF0⟩

end

end ReactDispatchClick

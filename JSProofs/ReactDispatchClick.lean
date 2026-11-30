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

/-- A DOM read stays one from any later state framed by an empty footprint. -/
theorem domRead2_frame {HI : σ → Prop} {n : Nat} {s w : State} {C : ObjId} {k : JSStr} {v : Value}
    (h : ReactHostContainer.DomRead2 eng answer HI n s {} C k v) (hF : Frame {} s w) :
    ReactHostContainer.DomRead2 eng answer HI n w {} C k v :=
  fun w' h1 hF' hHI hf => h w' h1 (frame_extend hF hF' rfl rfl (fun _ => rfl)) hHI hf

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
      BindIs w' g (JSStr.ofString "return_targetInst") (.obj X) := by
  subst hEg
  refine wp_mono (ReactBlockingEvent.fibe_spec (n := m + 2) (K := 400) (HI := HI) (Q := HI)
    (R := fun w' _ => BindIs w' dE.env (JSStr.ofString "return_targetInst") (.obj X) ∧ dE.env < w'.envs.size)
    (rv := .null) (fp := ReactDispatchEvent.fpB dE.env) (B := B)
    hlt hk (by omega) hcode hcls hmode hG hGe hGT hGTv hGB hGBv hTo ⟨dT, hTk⟩ hBo ⟨dBT, hBk⟩ hHI ?hT ?hB) ?post
  case post =>
    rintro v w' h' ⟨hv, hF, hfu, w1, ⟨hR, hg1⟩, hF1⟩
    exact ⟨hv, hF, by omega, BindIs.frame hR hF1 hg1 (by simp)⟩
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
      exact ⟨hv, hF, by omega, hR, Nat.lt_of_lt_of_le hG1 hF.envs_le⟩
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
    {fo fBU X C Rt SN Ctn H : ObjId} {dP dBU : FuncData} {ne t : Value} {K : Nat} {fpH : Footprint}
    {P : Value → State → σ → Prop}
    {xw xe xc yw ye yc cw ce cc dw de dc rw re rc qw qe qc pw pe pc : Bool}
    (hBub : ReactClickContract.Bubble eng answer CC)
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
    (hOn : ReactClickContract.OnClickOf w g X H)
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
  refine wp_mono (ReactPluginDispatch.dep_spec (n := m + 3) (K := K + CC + 100)
    (fp := (ReactBatched.fpI dP.env).union ((ReactClickContract.fpMouse dP.env).union fpH))
    (R := fun w' h' => BindIs w' dP.env (JSStr.ofString "isInsideEventHandler") (.bool false) ∧
      ∃ w2 e', (∃ v1 w3, P v1 w3 h' ∧ Frame (ReactClickContract.fpMouse dP.env) w3 w2) ∧
        Frame (ReactBatched.fpJ dP.env e') w2 w')
    hlt hk (by omega) hcode hcls hmode (Or.inl rfl) hG hGe hGB hGBv hBo ⟨dBU, hBk⟩ hX hXk hXt hXr hC hCk hCt hCr
    hRt hRtk hRtt hRts hSN hSNk hSNc hFP ?hBU) ?post
  case post =>
    rintro v w' h' ⟨hv, hF, hfu, w1, hR, hF1⟩
    exact ⟨hv, hF, by omega, w1, hR, hF1⟩
  case hBU =>
    intro w1 h1 F dF hF1 hfu1 hFo hFk hFc hFe b1 b2 b3 b4 b5 bo hsz
    have eo : ∀ o, o < w.heap.size → w1.objEntry o = w.objEntry o := fun o ho => obj_frame0 hF1 rfl ho
    have hl1 : ∀ o, o < w.heap.size → o < w1.heap.size := fun o ho => Nat.lt_of_lt_of_le ho hF1.heap_le
    have hG1 : dP.env < w1.envs.size := Nat.lt_of_lt_of_le hG hF1.envs_le
    have hGe1 : Scope.declLike? (w1.envEntry dBU.env) = some (bG, oG) := by
      rw [hBg, envEntry_frame0 hF1 hG]; exact hGe
    refine wp_mono (ReactBatched.bu_spec (n := m + 1) (K := K + CC) (rv := .undefined)
      (fpF := (ReactClickContract.fpMouse dP.env).union fpH)
      (R := fun w' h' => ∃ v1 w3, P v1 w3 h' ∧ Frame (ReactClickContract.fpMouse dP.env) w3 w')
      (hl1 _ hBo) (by rw [eo _ hBo]; exact hBk) (by omega) hBcode hBcls hBmode (by rw [hBg]; exact hG1) hGe1
      hGI hGIv hGIm hGT hGTv hGQ hGQv hFo ⟨dF, hFk⟩ ?hF ?hfpF) ?post1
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
      intro w2 h2 hF2 hfu2 hIns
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
      have hOn2 : ReactClickContract.OnClickOf w2 dP.env X H :=
        ReactClickContract.OnClickOf.frame (ReactClickContract.OnClickOf.frame hOn hF1 rfl hG (by simp)) hF2 rfl hG1
          (by simp [ReactBatched.fpI])
      refine wp_mono (hBub m w2 h2 F X H w.envs.size dP.env ne K P fpH hcl hOn2 (by omega) ?hh) ?post2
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

end

end ReactDispatchClick

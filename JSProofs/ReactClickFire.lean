import JSProofs.ReactClickBoth
import JSProofs.Bound

/-!
# A click from Telescope's dispatch, the obligation (zippy docs/react-proofs.md)

Telescope's `Fire` contract (Telescope `ReactProofs/FireContract.lean`) asks, for the click's four calls (React's
capture listener, the button's `onclick`, React's bubble listener, the root's `onclick`) with Telescope's own steps
between them, that whatever the calls lead to is the post. `fire_obligation` meets that ask from the page's facts at
the click's start (`PagePre`), React's dispatch (`click_capture'`, `click_bubble'`, its closure the contracts),
React's no-op, and a theorem for the button's handler (`hH`). Telescope's step is `TStep` here, generic in what
Telescope's objects are (`T`), what it keeps of the host (`KP`) and the event's getters (`G`); Telescope's
`TelStep` is one.
-/

open ES ES.M HostRuns Logic
open Std (HashMap)
open ReactFacts (BindIs)
open ReactDispatchClick ReactClickBoth

namespace ReactClickFire

/-- A step of the dispatcher's own (Telescope's): from `s`, `h` to any `s'`, `h'` it writes only properties of its own
objects (`T`), uses at most 1000 steps of fuel, keeps `KP` of the host and the invariant `HI`, and leaves the event's
getters `G`; then `k`. -/
def TStep {σ : Type} (T : ObjId → Prop) (KP : σ → σ → Prop) (HI : σ → Prop) (G : State → Prop) (s : State) (h : σ)
    (k : State → σ → Prop) : Prop :=
  ∀ (s' : State) (h' : σ) (fp : Footprint), (fp.binds = [] ∧ (∀ p ∈ fp.props, T p.1) ∧ fp.jobs = false) →
    Frame fp s s' → s.fuel ≤ s'.fuel + 1000 → HI h' → KP h h' → G s' → k s' h'

/-- The event's getters for a click on `B` (Telescope's `Getters`): from any state framed by a footprint that leaves
the dispatcher's objects, `E` and `B` alone. -/
def Getters {σ : Type} (eng : Engine) (answer : HostAnswer σ) (T : ObjId → Prop) (HI : σ → Prop) (E B : ObjId)
    (s : State) : Prop :=
  ∀ (n : Nat) (fp : Footprint), 1 ≤ n → (∀ p ∈ fp.props, ¬ T p.1 ∧ p.1 ≠ E ∧ p.1 ≠ B) →
    ReactHostContainer.DomRead2 eng answer HI n s fp E "target" (.obj B) ∧
    ReactHostContainer.DomRead2 eng answer HI n s fp B "correspondingUseElement" .undefined ∧
    ReactHostContainer.DomRead2 eng answer HI n s fp B "nodeType" (.num (F64.fin false 4503599627370496 (-52)))

/-- The capture pass's footprint (`click_capture`'s frame). -/
def capFp (g : EnvId) (RSI RDSI : ObjId) : Footprint :=
  (ReactDispatchDiscrete.FPD RSI RDSI).union ((ReactDispatchEvent.fpB g).union ((ReactBatched.fpI g).union {}))

/-- A footprint of the dispatcher's own writes. -/
def OwnFp (T : ObjId → Prop) (fp : Footprint) : Prop := fp.binds = [] ∧ (∀ p ∈ fp.props, T p.1) ∧ fp.jobs = false

/-- A footprint within the dispatcher's writes (`T`'s objects' properties) and `cap`'s, queueing no job. -/
def Within (T : ObjId → Prop) (cap fp : Footprint) : Prop :=
  (∀ p ∈ fp.binds, p ∈ cap.binds) ∧ (∀ p ∈ fp.props, T p.1 ∨ p ∈ cap.props) ∧ fp.jobs = false

theorem within_union {T : ObjId → Prop} {cap a b : Footprint} (ha : Within T cap a) (hb : Within T cap b) :
    Within T cap (a.union b) := by
  refine ⟨fun p hp => ?_, fun p hp => ?_, ?_⟩
  · simp only [Footprint.union, List.mem_append] at hp
    rcases hp with h | h
    · exact ha.1 p h
    · exact hb.1 p h
  · simp only [Footprint.union, List.mem_append] at hp
    rcases hp with h | h
    · exact ha.2.1 p h
    · exact hb.2.1 p h
  · simp [Footprint.union, ha.2.2, hb.2.2]

theorem within_empty {T : ObjId → Prop} {cap : Footprint} : Within T cap {} :=
  ⟨fun p hp => by simp at hp, fun p hp => by simp at hp, rfl⟩

theorem within_own {T : ObjId → Prop} {cap fp : Footprint} (h : OwnFp T fp) : Within T cap fp :=
  ⟨fun p hp => by rw [h.1] at hp; simp at hp, fun p hp => Or.inl (h.2.1 p hp), h.2.2⟩

theorem within_cap {T : ObjId → Prop} {cap : Footprint} (h : cap.jobs = false) : Within T cap cap :=
  ⟨fun _ hp => hp, fun _ hp => Or.inr hp, h⟩

section
variable {eng : Engine} {σ : Type} {answer : HostAnswer σ}

/-- A DOM read survives a change of fuel. -/
theorem domRead2_fuel {HI : σ → Prop} {n : Nat} {s : State} {fp : Footprint} {C : ObjId} {k : JSStr} {v : Value}
    (h : ReactHostContainer.DomRead2 eng answer HI n s fp C k v) (f : Nat) :
    ReactHostContainer.DomRead2 eng answer HI n (s.withFuel f) fp C k v :=
  fun w' h1 hF' hHI hf => h w' h1 (frame_mono (frame_trans (frame_withFuel (frame_refl {} s) f) hF')
    (by intro p hp; simpa [Footprint.union] using hp) (by intro p hp; simpa [Footprint.union] using hp)
    (by intro hj; simp [Footprint.union, hj])) hHI hf

set_option maxRecDepth 40000 in
set_option maxHeartbeats 64000000 in
/-- **The click's four calls, as Telescope's `Fire` asks**, from the page's facts at the click's start `s`: React's
capture pass (`click_capture'`), the no-op, React's bubble pass (`click_bubble'`, the handler by `hH`, from the bubble
pass's start `wB` reached from `s` by the dispatcher's steps and the capture pass), the no-op; the post: the
handler's (`Ph`), what React restores, the frames and host relation since. -/
theorem fire_obligation {T : ObjId → Prop} {KP : σ → σ → Prop} {CC K : Nat} {fpH : Footprint}
    {Ph : Value → State → σ → Prop} {s : State} {h : σ} {Lc Lb N Nc H Bn Pr : ObjId} {dNo dNco : FuncData}
    {g : EnvId} {bG : HashMap JSStr Binding} {oG : Option EnvId} {bdST bdSD bdDE bdKP bdN bdE bdP bdCI bdT bdB bdR bdC bdNM bdK bdBU bdI bdRT bdRQ : Binding} {fo fD fE fP fCI fT fBT fC fN fBU B X XA C Rt SN Ctn : ObjId} {dDD dD dE dP dCI dT dBT dC dN dBU : FuncData} {k : JSStr} {RSI RDSI : ObjId} {tv pv : Value} {te tc rpe rpc : Bool} {kP : JSStr} {bw be bc xw xe xc aw ae ac yw ye yc cw ce cc dw de dc rw re rc qw qe qc pw pe pc sw se sc : Bool}
    (hBub : ReactClickContract.Bubble eng answer CC) (hCap : ReactClickContract.Capture eng answer CC)
    (hP : PagePre s g bG oG bdST bdSD bdDE bdKP bdN bdE bdP bdCI bdT bdB bdR bdC bdNM bdK bdBU bdI bdRT bdRQ fo fD fE fP fCI fT fBT fC fN fBU B X XA C Rt SN Ctn dDD dD dE dP dCI dT dBT dC dN dBU k RSI RDSI tv pv te tc rpe rpc kP bw be bc xw xe xc aw ae ac yw ye yc cw ce cc dw de dc rw re rc qw qe qc pw pe pc sw se sc)
    (hLco : Lc < s.heap.size)
    (hLck : (s.objEntry Lc).kind = .bound fo .null
      #[.str (JSStr.ofString "click"), .num (F64.fin false 4503599627370496 (-50)), .obj Ctn])
    (hLbo : Lb < s.heap.size)
    (hLbk : (s.objEntry Lb).kind = .bound fo .null
      #[.str (JSStr.ofString "click"), .num (F64.fin false 0 (-1074)), .obj Ctn])
    (hNo : N < s.heap.size) (hNk : (s.objEntry N).kind = .func dNo) (hNcode : dNo.code = NOOPGen.fn0_func)
    (hNcls : dNo.isClassCtor = false) (hNmode : dNo.thisMode = .strict)
    (hNco : Nc < s.heap.size) (hNck : (s.objEntry Nc).kind = .func dNco) (hNccode : dNco.code = NOOPGen.fn0_func)
    (hNccls : dNco.isClassCtor = false) (hNcmode : dNco.thisMode = .strict)
    (hnT : ∀ o ∈ [B, C, RDSI, RSI, Rt, SN, X, Bn, Pr], ¬ T o) (hRB : RSI ≠ B ∧ RDSI ≠ B)
    (hf : 2 * (3 * (K + CC + 2000) + 400) + 10000 ≤ s.fuel)
    (hOn : ReactClickContract.OnClickOf s g X H Bn Pr)
    (hfpH : ∀ p ∈ fpH.binds, p.1 < s.envs.size ∧ (p.1 = g → p.2 ∉ [JSStr.ofString "isInsideEventHandler",
      JSStr.ofString "restoreTarget", JSStr.ofString "restoreQueue", JSStr.ofString "clearIfContinuousEvent",
      JSStr.ofString "ReactSharedInternals", JSStr.ofString "ReactDOMSharedInternals", JSStr.ofString "return_targetInst"]))
    (hfpHp : ∀ p ∈ fpH.props, p.1 ≠ fCI ∧ p ≠ (RSI, .str (JSStr.ofString "T")) ∧ p ≠ (RDSI, .str (JSStr.ofString "p")))
    (hH : ∀ wB w3 h3 (E' : Value), (∃ fpX, Within T (capFp g RSI RDSI) fpX ∧ Frame fpX s wB) →
      Frame ((ReactDispatchDiscrete.FPD RSI RDSI).union ((ReactDispatchEvent.fpB g).union (fpPlug g))) wB w3 →
      ReactFacts.PropIs w3 RSI (JSStr.ofString "T") .null →
      ReactFacts.PropIs w3 RDSI (JSStr.ofString "p") (.num (F64.fin false 4503599627370496 (-51))) →
      BindIs w3 g (JSStr.ofString "isInsideEventHandler") (.bool true) → K ≤ w3.fuel →
      WP eng answer (ES.callDepth - 8) h3 (callImpl eng (.obj H) .undefined #[E']) w3 fun v w' h' =>
        Frame fpH w3 w' ∧ Ph v w' h') :
    ∀ (HI : σ → Prop) (E Ct : ObjId), s.heap.size ≤ E →
    TStep T KP HI (Getters eng answer T HI E B) s h fun s1 h1 =>
      WP eng answer (ES.callDepth - 1) h1 (callImpl eng (.obj Lc) (.obj Ct) #[.obj E]) s1 fun _ s2 h2 =>
      TStep T KP HI (Getters eng answer T HI E B) s2 h2 fun s2' h2' =>
      WP eng answer (ES.callDepth - 1) h2' (callImpl eng (.obj N) (.obj B) #[.obj E]) s2' fun _ s3 h3 =>
      TStep T KP HI (Getters eng answer T HI E B) s3 h3 fun s3' h3' =>
      WP eng answer (ES.callDepth - 1) h3' (callImpl eng (.obj Lb) (.obj Ct) #[.obj E]) s3' fun _ s4 h4 =>
      TStep T KP HI (Getters eng answer T HI E B) s4 h4 fun s4' h4' =>
      WP eng answer (ES.callDepth - 1) h4' (callImpl eng (.obj Nc) (.obj Ct) #[.obj E]) s4' fun _ s5 h5 =>
        ∃ v1 w3 hh e' fp4, OwnFp T fp4 ∧ Ph v1 w3 hh ∧ KP hh h5 ∧
          Frame ((((ReactClickContract.fpMouse g).union (ReactBatched.fpJ g e')).union
            (ReactDispatchDiscrete.FPD RSI RDSI)).union fp4) w3 s5 ∧
          ReactFacts.PropIs s5 RSI (JSStr.ofString "T") tv ∧ ReactFacts.PropIs s5 RDSI (JSStr.ofString "p") pv ∧
          BindIs s5 g (JSStr.ofString "isInsideEventHandler") (.bool false) ∧
          BindIs s5 g (JSStr.ofString "return_targetInst") (.obj X) := by
  intro HI E Ct hE s1 h1 fp1 hO1 hF1 hfu1 hHI1 hKP1 hG1
  have nTof : ∀ fp : Footprint, OwnFp T fp → ∀ p ∈ fp.props, p.1 ∉ [B, C, RDSI, RSI, Rt, SN, X] :=
    fun fp hO p hp hm => hnT p.1 (by simp at hm ⊢; rcases hm with h | h | h | h | h | h | h <;> simp [h]) (hO.2.1 p hp)
  have nTon : ∀ fp : Footprint, OwnFp T fp → ∀ p ∈ fp.props, p.1 ≠ X ∧ p.1 ≠ Bn ∧ p.1 ≠ Pr :=
    fun fp hO p hp => ⟨fun h => hnT X (by simp) (h ▸ hO.2.1 p hp), fun h => hnT Bn (by simp) (h ▸ hO.2.1 p hp),
      fun h => hnT Pr (by simp) (h ▸ hO.2.1 p hp)⟩
  have nT1 := nTof fp1 hO1
  have hP1 := hP.frameT hF1 hO1.1 nT1
  have hd1 : ES.callDepth - 1 = (ES.callDepth - 2) + 1 := by decide
  have hd2 : ES.callDepth - 2 = (ES.callDepth - 8) + 6 := by decide
  rw [hd1]
  refine wp_callBound (Nat.lt_of_lt_of_le hLco hF1.heap_le) (by rw [kind_frame hF1 hLco]; exact hLck) (by omega) ?_
  have hP1' := hP1.frameT (frame_withFuel (frame_refl {} s1) (s1.fuel - 1)) rfl (by simp)
  have hRSIE : RSI ≠ E := Nat.ne_of_lt (Nat.lt_of_lt_of_le hP.hRSI hE)
  have hRDSIE : RDSI ≠ E := Nat.ne_of_lt (Nat.lt_of_lt_of_le hP.hRDSI hE)
  have hgd : ∀ p ∈ (ReactDispatchDiscrete.FPD RSI RDSI).props, ¬ T p.1 ∧ p.1 ≠ E ∧ p.1 ≠ B := by
    intro p hp
    simp [ReactDispatchDiscrete.FPD] at hp
    rcases hp with rfl | rfl
    · exact ⟨hnT _ (by simp), hRSIE, hRB.1⟩
    · exact ⟨hnT _ (by simp), hRDSIE, hRB.2⟩
  obtain ⟨dT1, dC1, dN1⟩ := hG1 (ES.callDepth - 8 + 2) _ (by decide) hgd
  rw [hd2]
  refine wp_mono (click_capture' (m := ES.callDepth - 8) (HI := HI) (K := K) (CC := CC) (E := E) (t := .null) hP1'
    hCap (by simp [State.withFuel]; omega) (domRead2_fuel dT1 _) (domRead2_fuel dC1 _) (domRead2_fuel dN1 _) hHI1)
    ?capPost
  case capPost =>
    rintro v2 s2 h2 ⟨hv2, hfu2, hF2, hT2, hp2, hR2, w0, ⟨wa, ⟨w4, ⟨hI4, wb, e2, _, hFJ⟩, hF4⟩, hFa⟩, hF0⟩
    have hfs2 : s1.fuel ≤ s2.fuel + 3 * (K + CC + 2000) + 400 + 1 := by simpa using hfu2
    have b1 := BindIs.frame hI4 hF4 (bindIs_lt hI4) (by simp)
    have b2 := BindIs.frame b1 hFa (bindIs_lt b1) (by simp)
    have hI2 := BindIs.frame b2 hF0 (bindIs_lt b2) (by simp [ReactDispatchDiscrete.FPD])
    obtain ⟨bG2, bdR2, bdI2, te2, tc2, rpe2, rpc2, hP2⟩ := PagePre.afterCapture hP1' hF2 hT2 hp2 hR2 hI2
    -- (Telescope's step, then the button's onclick: the no-op)
    intro s2' h2' fp2 hO2 hFt2 hfuT2 hHI2 hKP2 hG2
    have hFs1 : Frame {} s1 (s1.withFuel (s1.fuel - 1)) := frame_withFuel (frame_refl {} s1) _
    have hl : ∀ o, o < s.heap.size → o < s2'.heap.size := fun o ho =>
      Nat.lt_of_lt_of_le ho (Nat.le_trans hF1.heap_le (Nat.le_trans hFs1.heap_le (Nat.le_trans hF2.heap_le
        hFt2.heap_le)))
    have hk2 : ∀ o, o < s.heap.size → (s2'.objEntry o).kind = (s.objEntry o).kind := fun o ho => by
      rw [kind_frame hFt2 (Nat.lt_of_lt_of_le ho (Nat.le_trans hF1.heap_le (Nat.le_trans hFs1.heap_le hF2.heap_le))),
        kind_frame hF2 (Nat.lt_of_lt_of_le ho (Nat.le_trans hF1.heap_le hFs1.heap_le))]
      exact kind_frame hF1 ho
    refine wp_mono (ReactNoop.noop_spec (hl _ hNo) (by rw [hk2 _ hNo]; exact hNk)
      (by simp [State.withFuel] at hfu2; omega) hNcode hNcls hNmode) ?nPost
    rintro v3 s3 h3 ⟨-, hFn, hfun, rfl⟩
    -- (Telescope's step, then React's bubble listener: the bound dispatchDiscreteEvent)
    intro s3' h3' fp3 hO3 hFt3 hfuT3 hHI3 hKP3 hG3
    have hP3 := ((hP2.frameT hFt2 hO2.1 (nTof fp2 hO2)).frameT hFn rfl (by simp)).frameT hFt3 hO3.1 (nTof fp3 hO3)
    have hl3 : ∀ o, o < s.heap.size → o < s3'.heap.size := fun o ho =>
      Nat.lt_of_lt_of_le (hl o ho) (Nat.le_trans hFn.heap_le hFt3.heap_le)
    have hk3 : ∀ o, o < s.heap.size → (s3'.objEntry o).kind = (s.objEntry o).kind := fun o ho => by
      rw [kind_frame hFt3 (Nat.lt_of_lt_of_le (hl o ho) hFn.heap_le), kind_frame hFn (hl o ho), hk2 o ho]
    refine wp_callBound (hl3 _ hLbo) (by rw [hk3 _ hLbo]; exact hLbk) (by omega) ?_
    have hP3' := hP3.frameT (frame_withFuel (frame_refl {} s3') (s3'.fuel - 1)) rfl (by simp)
    obtain ⟨dT3, dC3, dN3⟩ := hG3 (ES.callDepth - 8 + 2) _ (by decide) hgd
    have hKP1 : BindIs (s1.withFuel (s1.fuel - 1)) g (JSStr.ofString "internalPropsKey") (.str kP) :=
      ⟨bG, oG, bdKP, hP1'.hGe, hP1'.hGKP, hP1'.hGKPv, hP1'.hGKPm⟩
    have hFs3 : Frame {} s3' (s3'.withFuel (s3'.fuel - 1)) := frame_withFuel (frame_refl {} s3') _
    have hOn3 : ReactClickContract.OnClickOf (s3'.withFuel (s3'.fuel - 1)) g X H Bn Pr := by
      have o1 := (hOn.frameObj hF1 hP.hG (by simp [hO1.1]) (nTon fp1 hO1)).frame hFs1 rfl hP1.hG (by simp)
      have o2 := o1.frame' hF2 hP1'.hG (by simp [ReactDispatchDiscrete.FPD, ReactDispatchEvent.fpB, ReactBatched.fpI,
        Footprint.union]) hKP1 (by
          intro p hp
          simp [ReactDispatchDiscrete.FPD, ReactDispatchEvent.fpB, ReactBatched.fpI, Footprint.union] at hp
          rcases hp with rfl | rfl <;> simp [Ne.symm hP.hkPT.1, Ne.symm hP.hkPT.2])
      exact (((o2.frameObj hFt2 hP2.hG (by simp [hO2.1]) (nTon fp2 hO2)).frame hFn rfl
        (Nat.lt_of_lt_of_le hP2.hG hFt2.envs_le) (by simp)).frameObj hFt3
        (Nat.lt_of_lt_of_le hP2.hG (Nat.le_trans hFt2.envs_le hFn.envs_le)) (by simp [hO3.1])
        (nTon fp3 hO3)).frame hFs3 rfl hP3.hG (by simp)
    have henv : s.envs.size ≤ (s3'.withFuel (s3'.fuel - 1)).envs.size :=
      Nat.le_trans hF1.envs_le (Nat.le_trans hFs1.envs_le (Nat.le_trans hF2.envs_le (Nat.le_trans hFt2.envs_le
        (Nat.le_trans hFn.envs_le (Nat.le_trans hFt3.envs_le hFs3.envs_le)))))
    have hFX := frame_trans (frame_trans (frame_trans (frame_trans (frame_trans (frame_trans hF1 hFs1) hF2) hFt2) hFn)
      hFt3) hFs3
    have hW : Within T (capFp g RSI RDSI) ((((((fp1.union {}).union ((ReactDispatchDiscrete.FPD RSI RDSI).union
        ((ReactDispatchEvent.fpB g).union ((ReactBatched.fpI g).union {})))).union fp2).union {}).union fp3).union {}) :=
      within_union (within_union (within_union (within_union (within_union (within_union (within_own hO1)
        within_empty) (within_cap (by simp [capFp, Footprint.union, ReactDispatchDiscrete.FPD, ReactDispatchEvent.fpB,
        ReactBatched.fpI]))) (within_own hO2)) within_empty) (within_own hO3)) within_empty
    refine wp_mono (click_bubble' (m := ES.callDepth - 8) (HI := HI) (K := K) (CC := CC) (E := E) (t := .null)
      (fpH := fpH) (P := Ph) (H := H) (Bn := Bn) (Pr := Pr) hP3' hBub
      (by simp [State.withFuel]; omega) (domRead2_fuel dT3 _) (domRead2_fuel dC3 _) (domRead2_fuel dN3 _) hHI3 hOn3
      (fun p hp => ⟨Nat.lt_of_lt_of_le (hfpH p hp).1 henv, (hfpH p hp).2⟩) hfpHp
      (fun w3 h4 E' hFb hT hp hI hk => hH _ w3 h4 E' ⟨_, hW, hFX⟩ hFb hT hp hI hk)) ?bPost
    case bPost =>
      rintro v4 s4 h4 ⟨-, hfu4, hF4b, hT4, hp4, hR4, y0, ⟨y1, ⟨y4, ⟨hIy, y2, e', ⟨v1, w3, hPh, hFm⟩, hFJ'⟩, hFy4⟩,
        hFy1⟩, hFy0⟩
      intro s4' h4' fp4 hO4 hFt4 hfuT4 hHI4 hKP4 hG4
      have hl4 : ∀ o, o < s.heap.size → o < s4'.heap.size := fun o ho =>
        Nat.lt_of_lt_of_le (hl3 o ho) (Nat.le_trans hFs3.heap_le (Nat.le_trans hF4b.heap_le hFt4.heap_le))
      have hk4 : ∀ o, o < s.heap.size → (s4'.objEntry o).kind = (s.objEntry o).kind := fun o ho => by
        rw [kind_frame hFt4 (Nat.lt_of_lt_of_le (hl3 o ho) (Nat.le_trans hFs3.heap_le hF4b.heap_le)),
          kind_frame hF4b (Nat.lt_of_lt_of_le (hl3 o ho) hFs3.heap_le)]
        exact hk3 o ho
      refine wp_mono (ReactNoop.noop_spec (hl4 _ hNco) (by rw [hk4 _ hNco]; exact hNck)
        (by simp at hfu4; omega) hNccode hNccls hNcmode) ?nPost2
      rintro v5 s5 h5 ⟨-, hFn2, hfun2, rfl⟩
      have c1 := BindIs.frame hIy hFy4 (bindIs_lt hIy) (by simp)
      have c2 := BindIs.frame c1 hFy1 (bindIs_lt c1) (by simp)
      have bI := BindIs.frame c2 hFy0 (bindIs_lt c2) (by simp [ReactDispatchDiscrete.FPD])
      have nT4 : ∀ o, ¬ T o → (o, PropKey.str (JSStr.ofString "T")) ∉ fp4.props ∧
          (o, PropKey.str (JSStr.ofString "p")) ∉ fp4.props :=
        fun o ho => ⟨fun hm => ho (hO4.2.1 _ hm), fun hm => ho (hO4.2.1 _ hm)⟩
      have hRSI4 : RSI < s4.heap.size :=
        Nat.lt_of_lt_of_le (hl3 _ hP.hRSI) (Nat.le_trans hFs3.heap_le hF4b.heap_le)
      have hRDSI4 : RDSI < s4.heap.size :=
        Nat.lt_of_lt_of_le (hl3 _ hP.hRDSI) (Nat.le_trans hFs3.heap_le hF4b.heap_le)
      refine ⟨v1, w3, h4, e', fp4, hO4, hPh, hKP4, ?fr, ?pT, ?pp, ?bi, ?br⟩
      case fr =>
        refine frame_mono (frame_trans (frame_trans (frame_trans (frame_trans (frame_trans (frame_trans hFm hFJ') hFy4)
          hFy1) hFy0) hFt4) hFn2) ?_ ?_ ?_
        · intro p hp
          simp only [Footprint.union, List.mem_append, List.not_mem_nil, or_false] at hp ⊢
          exact hp
        · intro p hp
          simp only [Footprint.union, List.mem_append, List.not_mem_nil, or_false] at hp ⊢
          exact hp
        · intro _
          simp [Footprint.union, ReactClickContract.fpMouse, ReactBatched.fpJ, ReactDispatchDiscrete.FPD, hO4.2.2]
      case pT =>
        exact ReactFacts.PropIs.frame (ReactFacts.PropIs.frame hT4 hFt4 hRSI4 (nT4 _ (hnT _ (by simp))).1) hFn2
          (Nat.lt_of_lt_of_le hRSI4 hFt4.heap_le) (by simp)
      case pp =>
        exact ReactFacts.PropIs.frame (ReactFacts.PropIs.frame hp4 hFt4 hRDSI4 (nT4 _ (hnT _ (by simp))).2) hFn2
          (Nat.lt_of_lt_of_le hRDSI4 hFt4.heap_le) (by simp)
      case bi =>
        have d1 := BindIs.frame bI hFt4 (bindIs_lt bI) (by simp [hO4.1])
        exact BindIs.frame d1 hFn2 (bindIs_lt d1) (by simp)
      case br =>
        have d1 := BindIs.frame hR4 hFt4 (bindIs_lt hR4) (by simp [hO4.1])
        exact BindIs.frame d1 hFn2 (bindIs_lt d1) (by simp)

end

end ReactClickFire

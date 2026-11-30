import JSProofs.DDEGen
import JSProofs.ReactFlushLayout

/-!
# React's `dispatchDiscreteEvent`: a click reaches React (zippy docs/react-proofs.md)

```js
function dispatchDiscreteEvent(domEventName, eventSystemFlags, container, nativeEvent) {
  var prevTransition = ReactSharedInternals.T;
  ReactSharedInternals.T = null;
  var previousPriority = ReactDOMSharedInternals.p;
  try {
    (ReactDOMSharedInternals.p = 2), dispatchEvent(domEventName, eventSystemFlags, container, nativeEvent);
  } finally {
    (ReactDOMSharedInternals.p = previousPriority), (ReactSharedInternals.T = prevTransition);
  }
}
```
React's root listener for a discrete event (a click): no transition and the discrete priority (2) around
`dispatchEvent` (a hypothesis here: its spec from any state framed from the start, `T` null and `p` 2), both
restored in the `finally`.
-/

open ES ES.M HostRuns Logic
open Std (HashMap)
open ReactFacts (BindIs PropIs)

namespace ReactDispatchDiscrete

/-- What `dispatchDiscreteEvent` writes itself. -/
def FPD (RSI RDSI : ObjId) : Footprint :=
  ⟨[], [(RSI, .str (JSStr.ofString "T")), (RDSI, .str (JSStr.ofString "p"))], false⟩

section
variable {eng : Engine} {σ : Type} {answer : HostAnswer σ}

theorem simple (d : FuncData) (hc : d.code = DDEGen.dispatchDiscreteEvent_func) : FDI.Simple d := by
  constructor <;> rw [hc] <;> try rfl
  simp [DDEGen.dispatchDiscreteEvent_func, Func.params, Func.info]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
theorem dde_spec {n : Nat} {h : σ} {fo : ObjId} {d : FuncData} {t : Value} {s : State}
    {bG : HashMap JSStr Binding} {oG : Option EnvId} {bdT bdD bdE : Binding}
    {RSI RDSI fE : ObjId} {tv pv dn fl ct ne : Value} {te tc pe pc : Bool} {K : Nat}
    {fpE : Footprint} {P : State → σ → Prop} {HI : σ → Prop}
    (hlt : fo < s.heap.size) (hk : (s.objEntry fo).kind = .func d) (hf : K + 100 ≤ s.fuel)
    (hcode : d.code = DDEGen.dispatchDiscreteEvent_func) (hcls : d.isClassCtor = false) (hmode : d.thisMode = .strict)
    (hG : d.env < s.envs.size) (hGe : Scope.declLike? (s.envEntry d.env) = some (bG, oG))
    (hGT : bG[JSStr.ofString "ReactSharedInternals"]? = some bdT) (hGTv : bdT.value = some (.obj RSI))
    (hGD : bG[JSStr.ofString "ReactDOMSharedInternals"]? = some bdD) (hGDv : bdD.value = some (.obj RDSI))
    (hGE : bG[JSStr.ofString "dispatchEvent"]? = some bdE) (hGEv : bdE.value = some (.obj fE))
    (hRSI : RSI < s.heap.size) (hRSIk : (s.objEntry RSI).kind.isPlain = true)
    (hRSIt : (s.objEntry RSI).props.get? (.str (JSStr.ofString "T")) = some (.data tv true te tc))
    (hRDSI : RDSI < s.heap.size) (hRDSIk : (s.objEntry RDSI).kind.isPlain = true)
    (hRDSIp : (s.objEntry RDSI).props.get? (.str (JSStr.ofString "p")) = some (.data pv true pe pc))
    (hEo : fE < s.heap.size) (hEc : ∃ dd, (s.objEntry fE).kind = .func dd)
    (dTD : RSI ≠ RDSI) (dTE : RSI ≠ fE) (dDE : RDSI ≠ fE)
    (hHI : HI h)
    (hD : ∀ w h1, HI h1 → Frame (FPD RSI RDSI) s w → K ≤ w.fuel →
      PropIs w RSI (JSStr.ofString "T") .null →
      PropIs w RDSI (JSStr.ofString "p") (.num (F64.fin false 4503599627370496 (-51))) →
      WP eng answer (n + 1) h1 (callImpl eng (.obj fE) .undefined #[dn, fl, ct, ne]) w fun v w' h' =>
        Frame fpE w w' ∧ w.fuel ≤ w'.fuel + K ∧ P w' h')
    (hfpE : ∀ p ∈ fpE.binds, p.1 < s.envs.size ∧ (p.1 = d.env → p.2 ∉ [JSStr.ofString "ReactSharedInternals",
      JSStr.ofString "ReactDOMSharedInternals"]))
    (hfpEp : ∀ p ∈ fpE.props, p ≠ (RSI, .str (JSStr.ofString "T")) ∧ p ≠ (RDSI, .str (JSStr.ofString "p"))) :
    WP eng answer (n + 2) h (callImpl eng (.obj fo) t #[dn, fl, ct, ne]) s fun v w h' =>
      v = .undefined ∧ s.fuel ≤ w.fuel + K + 100 ∧ Frame ((FPD RSI RDSI).union fpE) s w ∧
      -- (the transition and the update priority restored as they were before the event)
      PropIs w RSI (JSStr.ofString "T") tv ∧ PropIs w RDSI (JSStr.ofString "p") pv ∧
      ∃ w1, P w1 h' ∧ Frame (FPD RSI RDSI) w1 w := by
  apply wp_callGen DDEGen.dispatchDiscreteEvent_eq (by decide) hlt hk (by omega) hcls hmode
    (by rw [hcode]; rfl) (by rw [hcode]; rfl) (simple d hcode) (by rw [hcode]; rfl) (by rw [hcode]; rfl)
  have hpn : d.code.info.fdi.paramNames = #[JSStr.ofString "domEventName", JSStr.ofString "eventSystemFlags",
    JSStr.ofString "container", JSStr.ofString "nativeEvent"] := by rw [hcode]; rfl
  have hv : d.code.info.fdi.varNames = #[JSStr.ofString "prevTransition", JSStr.ofString "previousPriority"] := by
    rw [hcode]; rfl
  have hl : FDI.lexDecls d = #[] := by simp [FDI.lexDecls, hcode, DDEGen.dispatchDiscreteEvent_func, Func.info]
  have ha : d.code.isAsync = false := by rw [hcode]; rfl
  have e1 : d.env ≠ s.envs.size := Nat.ne_of_lt hG
  have e1' : s.envs.size ≠ d.env := Ne.symm e1
  have e4 : d.env < s.envs.size + 1 := Nat.lt_succ_of_lt hG
  obtain ⟨dE, hEk⟩ := hEc
  clear hcode
  simp only [DDEGen.dispatchDiscreteEvent]
  js_until [] [e1, e1', e4, hG, hGe, hGT, hGTv, hGD, hGDv, hGE, hGEv, hRSI, hRSIk, hRSIt, hRDSI, hRDSIk, hRDSIp, hEo,
    dTD, Ne.symm dTD, hpn, hv, hl, ha, FDI.fdiCtx, Sem.inner]
  refine ⟨by js_norm [CallableC, hEo, hEk, dTE, Ne.symm dTE, dDE, Ne.symm dDE], ?_⟩
  refine wp_mono (hD _ _ hHI ?fr ?fu ?pT0 ?pP0) ?_
  case fu => simp; omega
  case pT0 =>
    refine ⟨te, tc, ?_⟩
    simp only [setEnv_objEntry, setProp_objEntry]
    simp [dTD, Ne.symm dTD, hRSI, hRSIt]
  case pP0 =>
    refine ⟨pe, pc, ?_⟩
    simp only [setEnv_objEntry, setProp_objEntry]
    simp [dTD, Ne.symm dTD, hRDSI, hRDSIp]
  case fr =>
    unfold FPD
    frame_go' [hRSI, hRDSI]
  rintro v1 w1 h1 ⟨hF1, hfu1, hP1⟩
  have hfw1 : 50 ≤ w1.fuel := by simp at hfu1; omega
  have hfr1 : s.fuel ≤ w1.fuel + K + 20 := by simp at hfu1; omega
  have hGd1 : d.env < w1.envs.size := Nat.lt_of_lt_of_le (by simp; omega) hF1.envs_le
  have hS1 : s.envs.size < w1.envs.size := Nat.lt_of_lt_of_le (by simp) hF1.envs_le
  have hE1 := envEntry_frame hF1 (e := s.envs.size) (by simp)
    (List.all_eq_true.mpr fun p hp => by have := (hfpE p hp).1; simp; exact Nat.ne_of_lt this)
  have hlT : RSI < w1.heap.size := Nat.lt_of_lt_of_le (by simpa using hRSI) hF1.heap_le
  have hlD : RDSI < w1.heap.size := Nat.lt_of_lt_of_le (by simpa using hRDSI) hF1.heap_le
  obtain ⟨bw1, hd1, hbw1⟩ := declLike_frame hF1 (e := d.env) (by simp; omega) (by
    simp only [js_simp, e1', e1, false_and, if_false]
    first | exact hGe | simp [hGe])
  have b1 := hbw1 (JSStr.ofString "ReactSharedInternals") (fun hm => (hfpE _ hm).2 rfl (by simp))
  have b2 := hbw1 (JSStr.ofString "ReactDOMSharedInternals") (fun hm => (hfpE _ hm).2 rfl (by simp))
  have hTk1 : (w1.objEntry RSI).kind.isPlain = true := by
    rw [kind_frame hF1 (by simpa using hRSI)]; simp [setProp_objEntry, dTD, Ne.symm dTD, hRSI, hRSIk]
  have hDk1 : (w1.objEntry RDSI).kind.isPlain = true := by
    rw [kind_frame hF1 (by simpa using hRDSI)]; simp [setProp_objEntry, dTD, Ne.symm dTD, hRDSI, hRDSIk]
  have hTp1 : (w1.objEntry RSI).props.get? (.str (JSStr.ofString "T")) = some (.data .null true te tc) := by
    rw [props_frame hF1 (by simpa using hRSI) (by simpa using fun hm => (hfpEp _ hm).1 rfl)]
    simp only [setEnv_objEntry, setProp_objEntry]
    simp [dTD, Ne.symm dTD, hRSI, hRSIt]
  have hDp1 : (w1.objEntry RDSI).props.get? (.str (JSStr.ofString "p")) =
      some (.data (.num (F64.fin false 4503599627370496 (-51))) true pe pc) := by
    rw [props_frame hF1 (by simpa using hRDSI) (by simpa using fun hm => (hfpEp _ hm).2 rfl)]
    simp only [setEnv_objEntry, setProp_objEntry]
    simp [dTD, Ne.symm dTD, hRDSI, hRDSIp]
  js_until [] [hfw1, hfr1, hGd1, hS1, hE1, hd1, b1, b2, hGT, hGTv, hGD, hGDv, hlT, hlD, hTk1, hDk1, hTp1, hDp1, dTD, Ne.symm dTD,
    hpn, hv, hl, ha, FDI.fdiCtx, Sem.inner]
  refine ⟨by omega, ?_, ?pT, ?pP, ⟨w1, hP1, ?fw⟩⟩
  case pT =>
    refine ⟨te, tc, ?_⟩
    simp only [restore_objEntry, setEnv_objEntry, setProp_objEntry]
    simp [dTD, Ne.symm dTD, hlT, hTp1]
  case pP =>
    refine ⟨pe, pc, ?_⟩
    simp only [restore_objEntry, setEnv_objEntry, setProp_objEntry]
    simp [dTD, Ne.symm dTD, hlD]
  case fw =>
    unfold FPD
    frame_go' [hlT, hlD]
  refine frame_restore (frame_mono (frame_trans (fp2 := FPD RSI RDSI) (frame_trans (fp1 := FPD RSI RDSI) ?pre hF1) ?post)
    ?mb ?mp ?mj) s
  case pre => unfold FPD; frame_go' [hRSI, hRDSI]
  case post => unfold FPD; frame_go' [hlT, hlD]
  case mb => intro p hp; simpa [Footprint.union, FPD] using hp
  case mp =>
    intro p hp
    simp only [Footprint.union, FPD, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hp ⊢
    rcases hp with (h | h) | h <;> simp_all
  case mj => intro hj; simp_all [Footprint.union, FPD]

end

end ReactDispatchDiscrete

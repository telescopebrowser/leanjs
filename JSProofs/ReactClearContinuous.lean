import JSProofs.CICGen
import JSProofs.ReactDispatchEvent
import JSProofs.Switch

/-!
# React's `clearIfContinuousEvent` for a click (zippy docs/react-proofs.md)

A `switch` on the event's name over the continuous events (focus, drag, mouse and pointer over/out, pointer capture):
`click` is none of them, nothing runs.
-/

open ES ES.M HostRuns Logic

namespace ReactClearContinuous

section
variable {eng : Engine} {σ : Type} {answer : HostAnswer σ}

theorem simple (d : FuncData) (hc : d.code = CICGen.clearIfContinuousEvent_func) : FDI.Simple d := by
  constructor <;> rw [hc] <;> try rfl
  simp [CICGen.clearIfContinuousEvent_func, Func.params, Func.info]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
theorem cic_spec {n : Nat} {h : σ} {fo : ObjId} {d : FuncData} {t : Value} {s : State} {ne : Value}
    (hlt : fo < s.heap.size) (hk : (s.objEntry fo).kind = .func d) (hf : 20 ≤ s.fuel)
    (hcode : d.code = CICGen.clearIfContinuousEvent_func) (hcls : d.isClassCtor = false)
    (hmode : d.thisMode = .strict) :
    WP eng answer n h (callImpl eng (.obj fo) t #[.str (JSStr.ofString "click"), ne]) s fun v w h' =>
      Frame {} s w ∧ s.fuel ≤ w.fuel + 20 ∧ h' = h := by
  apply wp_callGen CICGen.clearIfContinuousEvent_eq (by decide) hlt hk (by omega) hcls hmode
    (by rw [hcode]; rfl) (by rw [hcode]; rfl) (simple d hcode) (by rw [hcode]; rfl) (by rw [hcode]; rfl)
  have hpn : d.code.info.fdi.paramNames = #[JSStr.ofString "domEventName", JSStr.ofString "nativeEvent"] := by
    rw [hcode]; rfl
  have hv : d.code.info.fdi.varNames = #[] := by rw [hcode]; rfl
  have hl : FDI.lexDecls d = #[] := by simp [FDI.lexDecls, hcode, CICGen.clearIfContinuousEvent_func, Func.info]
  have ha : d.code.isAsync = false := by rw [hcode]; rfl
  clear hcode
  simp only [CICGen.clearIfContinuousEvent]
  js [hpn, hv, hl, ha, FDI.fdiCtx, Sem.inner]
  all_goals (try apply And.intro)
  all_goals (try apply And.intro)
  all_goals first | rfl | omega | (simp only [js_simp] at *; omega) | frame_go' []

end

end ReactClearContinuous

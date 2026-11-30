import JSProofs.NOOPGen
import JSProofs.ReactDispatchEvent

/-!
# React's no-op (zippy docs/react-proofs.md)

`function noop$1() {}`: what React sets an element's `onclick` to when it has an `onClick` prop, and the root
container's (Safari needs a click handler for clicks to reach non-interactive elements). Called with anything, it
returns undefined and writes nothing.
-/

open ES ES.M HostRuns Logic

namespace ReactNoop

section
variable {eng : Engine} {σ : Type} {answer : HostAnswer σ}

theorem simple (d : FuncData) (hc : d.code = NOOPGen.fn0_func) : FDI.Simple d := by
  constructor <;> rw [hc] <;> try rfl
  simp [NOOPGen.fn0_func, Func.params, Func.info]

set_option maxRecDepth 20000 in
theorem noop_spec {n : Nat} {h : σ} {fo : ObjId} {d : FuncData} {t : Value} {args : Array Value} {s : State}
    (hlt : fo < s.heap.size) (hk : (s.objEntry fo).kind = .func d) (hf : 10 ≤ s.fuel)
    (hcode : d.code = NOOPGen.fn0_func) (hcls : d.isClassCtor = false) (hmode : d.thisMode = .strict) :
    WP eng answer n h (callImpl eng (.obj fo) t args) s fun v w h' =>
      v = .undefined ∧ Frame {} s w ∧ s.fuel ≤ w.fuel + 10 ∧ h' = h := by
  apply wp_callGen NOOPGen.fn0_eq (by decide) hlt hk (by omega) hcls hmode
    (by rw [hcode]; rfl) (by rw [hcode]; rfl) (simple d hcode) (by rw [hcode]; rfl) (by rw [hcode]; rfl)
  simp only [NOOPGen.fn0]
  js [FDI.fdiCtx, Sem.inner]
  all_goals (try apply And.intro)
  all_goals (try apply And.intro)
  all_goals (try apply And.intro)
  all_goals first | rfl | omega | (simp only [js_simp] at *; omega) | frame_go' []

end

end ReactNoop

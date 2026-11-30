import JSProofs.Loops5

/-!
# `for (;;) body` (zippy docs/react-proofs.md)

React's `dispatchEventForPluginEventSystem`: `a: for (;;) { … }`, left by `break`, `return` or `continue a`'s next
iteration. The iterations as for `for (; true; )` (`ForWP` with a test that is always true).
-/

open ES ES.M HostRuns

namespace Logic

/-- The test `for (;;)` lacks: always true, nothing evaluated. -/
def trueTest : Sem.CExpr := fun _ => Pure.pure (.bool true)

section
variable {eng : Engine} {σ : Type} {answer : HostAnswer σ}

theorem forS_ever_eq (body : Sem.CStmt) (ctx : Ctx) :
    Sem.forS .none none none body ctx = (do
      let r ← M.repeatFrom ((Sem.inner ctx).lex, Value.undefined) (forStep (Sem.inner ctx) ctx.labels trueTest body)
      Pure.pure (Sem.breakToNormal r)) := by
  funext s
  simp only [Sem.forS, withDisposeScope, Bool.not_false, ↓reduceIte, M.bind_eq, M.bind_apply,
    M.bindRes_ok, Array.isEmpty_empty, Sem.inner, pure_bind', forStep, trueTest]
  rfl

/-- **`for (;;) body`**: the iterations from the fuel left (`ForWP`, the test always true); a `break` without a label
ends it normally. -/
theorem wp_forEver {n : Nat} {h : σ} {body : Sem.CStmt} {ctx : Ctx} {s : State}
    {Q : Compl → State → σ → Prop}
    (hw : ForWP eng answer n (Sem.inner ctx) ctx.labels trueTest body s.fuel .undefined h s
      fun r w2 h2 => Q (Sem.breakToNormal r) w2 h2) :
    WP eng answer n h (Sem.forS .none none none body ctx) s Q := by
  rw [forS_ever_eq]
  apply wp_bind
  exact wp_mono (x := fun w => M.loop _ w.fuel _ w) (s := s) hw fun r w2 h2 qq => wp_of_eq rfl qq

/-- The missing test: true, nothing evaluated. -/
theorem wp_trueTest {n : Nat} {h : σ} {ctx : Ctx} {s : State} {Q : Value → State → σ → Prop}
    (hq : Q (.bool true) s h) : WP eng answer n h (trueTest ctx) s Q := wp_pure hq

/-- **One iteration of `for (;;)`**: a step of fuel, then the body and either the rest or the end. -/
theorem forEver_iter {n : Nat} {ctx : Ctx} {labels : Array JSStr} {body : Sem.CStmt} {b : Nat}
    {v : Value} {h : σ} {s : State} {Q : Compl → State → σ → Prop} (hb : 1 ≤ b) (hf : 1 ≤ s.fuel)
    (hw : WP eng answer n h (body ctx) (s.withFuel (s.fuel - 1)) fun r w2 h2 =>
      if loopContinues r labels then ForWP eng answer n ctx labels trueTest body (b - 1) ((r.value?).getD v) h2 w2 Q
      else Q (r.updateEmpty (some v)) w2 h2) :
    ForWP eng answer n ctx labels trueTest body b v h s Q :=
  have ht : toBoolean (Value.bool true) = true := rfl
  for_iter hb hf (wp_pure (by simp only [ht, if_true]; exact hw))

end

end Logic

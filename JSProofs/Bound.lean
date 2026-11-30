import JSProofs.Driver
import JSProofs.Logic

/-!
# Calling a bound function (zippy docs/react-proofs.md)

A hook's state setter is `dispatchSetState.bind(null, fiber, queue)`: calling it is calling its target with the bound
`this` and arguments first. spec: https://tc39.es/ecma262/#sec-bound-function-exotic-objects-call-thisargument-argumentslist
-/

open ES ES.M HostRuns

namespace ES

/-- [[Call]] of a bound function object: one step of fuel, then the target's call with the bound `this`, the bound
arguments before the given ones. -/
theorem callImpl_bound (eng : Engine) (fo : ObjId) (tg : ObjId) (bt : Value) (ba : Array Value) (t : Value)
    (args : Array Value) (s : State) (hfs : fo < s.heap.size) (hk : (s.objEntry fo).kind = .bound tg bt ba)
    (hf : s.fuel ≠ 0) :
    callImpl eng (.obj fo) t args s = ES.call (.obj tg) bt (ba ++ args) { s with fuel := s.fuel - 1 } := by
  have hfs' : fo < ({ s with fuel := s.fuel - 1 } : State).heap.size := hfs
  have hk' : (({ s with fuel := s.fuel - 1 } : State).objEntry fo).kind = .bound tg bt ba := hk
  simp [callImpl, M.tick, hf, M.bind_eq, M.bind_apply, objKind, readObj_entry' _ _ _ hfs', hk']

end ES

namespace Logic

section
variable {eng : Engine} {σ : Type} {answer : HostAnswer σ}

/-- **A bound function's call**: its target's, with the bound `this` and arguments, one level down and one step of
fuel later. -/
theorem wp_callBound {n : Nat} {h : σ} {fo tg : ObjId} {bt t : Value} {ba args : Array Value} {s : State}
    {Q : Value → State → σ → Prop} (hfs : fo < s.heap.size) (hk : (s.objEntry fo).kind = .bound tg bt ba)
    (hf : s.fuel ≠ 0)
    (hw : WP eng answer n h (callImpl eng (.obj tg) bt (ba ++ args)) { s with fuel := s.fuel - 1 } Q) :
    WP eng answer (n + 1) h (callImpl eng (.obj fo) t args) s Q := by
  rw [wp_iff_wpr, ES.callImpl_bound eng fo tg bt ba t args s hfs hk hf]
  exact wp_call hw

end

end Logic

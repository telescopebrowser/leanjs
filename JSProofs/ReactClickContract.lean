import JSProofs.ReactBatched

/-!
# React's event closure, a contract (zippy docs/react-proofs.md)

`dispatchEventForPluginEventSystem` (`ReactPluginDispatch.dep_spec`, proved) hands `batchedUpdates$1`
(`ReactBatched.bu_spec`, proved) a closure: the event plugins' extraction (the synthetic event, the listeners along the
fiber path, the enter/leave, change, select, before-input and form-action plugins) and `processDispatchQueue`, which
calls the listeners. That closure is **not proved**: it is assumed, in the two forms a click needs, and checked by
running the page (Telescope's `check-page`), not by proof. The decision and its trade-offs: Telescope
docs/react-proofs.md ("React's dispatch as a contract").

The contracts are stated for any element whose fiber `X` is a host component (tag 5) whose DOM node's React props
`Pr` have an `onClick` function `H` (not a disabled control's: no `disabled` prop), not for the counter alone:
- the bubble pass (`eventSystemFlags` 0): `H` is called once, with `this` undefined and some event object, two
  levels below the closure; outside `H`, what existed before is written only in `fpMouse`: the synthetic mouse event's
  `movementX`/`movementY` keep the last native event and its movement in react-dom's `lastMouseEvent`,
  `lastMovementX`, `lastMovementY` (found by the page check; the synthetic event, the dispatch queue and the listener
  records are new objects); no job is queued, the host is only read;
- the capture pass (flags 4): no `onClickCapture` (assumed absent), nothing called, nothing written.
-/

open ES ES.M HostRuns Logic
open ReactFacts (BindIs)

namespace ReactClickContract

/-- The closure's own facts: its code, its record `e` (the dispatch's call record) and the bindings it reads. -/
structure Closure (s : State) (F : ObjId) (e g : EnvId) (X : ObjId) (fl : F64) (ne : Value) : Prop where
  lt : F < s.heap.size
  /-- (the record outside the call's: react-dom's module record) -/
  outer : ∃ bm, Scope.declLike? (s.envEntry e) = some (bm, some g)
  func : ∃ dF, (s.objEntry F).kind = .func dF ∧ dF.code = DEPGen.fn3_func ∧ dF.env = e
  ancestor : BindIs s e (JSStr.ofString "ancestorInst") (.obj X)
  name : BindIs s e (JSStr.ofString "domEventName") (.str (JSStr.ofString "click"))
  flags : BindIs s e (JSStr.ofString "eventSystemFlags") (.num fl)
  native : BindIs s e (JSStr.ofString "nativeEvent") ne

/-- **`H` is `X`'s click handler**: `X` a host component whose node `B` carries React's props `Pr` (under the module's
`internalPropsKey`, `g` react-dom's module record), `Pr.onClick` the function `H`, no `disabled` prop. -/
structure OnClickOf (s : State) (g : EnvId) (X H : ObjId) : Prop where
  lt : X < s.heap.size ∧ H < s.heap.size
  host : ∃ a b c, (s.objEntry X).props.get? (.str "tag") =
    some (.data (.num (F64.fin false 5629499534213120 (-50))) a b c)
  node : ∃ B Pr kP a b c a' b' c' a'' b'' c'',
    BindIs s g (JSStr.ofString "internalPropsKey") (.str kP) ∧
    B < s.heap.size ∧ Pr < s.heap.size ∧
    (s.objEntry X).props.get? (.str "stateNode") = some (.data (.obj B) a b c) ∧
    (s.objEntry B).props.get? (.str kP) = some (.data (.obj Pr) a' b' c') ∧
    (s.objEntry Pr).props.get? (.str "onClick") = some (.data (.obj H) a'' b'' c'') ∧
    (s.objEntry Pr).props.get? (.str "disabled") = none ∧
    (∃ dH, (s.objEntry H).kind = .func dH)

/-- What the bubble pass's synthetic mouse event writes: react-dom's last mouse event and its movement. -/
def fpMouse (g : EnvId) : Footprint :=
  ⟨[(g, JSStr.ofString "lastMouseEvent"), (g, JSStr.ofString "lastMovementX"), (g, JSStr.ofString "lastMovementY")],
    [], false⟩

section
variable (eng : Engine) {σ : Type} (answer : HostAnswer σ)

/-- **ASSUMPTION (the bubble pass)**: the closure of a click's bubble dispatch (flags 0) on an element with a click
handler `H` calls `H` (two levels down, with some event, `this` undefined) from a state framed from the start by
`fpMouse`, with all but `C` of the fuel; whatever `H` leads to (`P`, `H` writing within `fpH`), the closure ends after
it within `fpMouse`, returning undefined: from its start, within `fpMouse` and `fpH`. -/
def Bubble (C : Nat) : Prop :=
  ∀ (m : Nat) (s : State) (h : σ) (F X H : ObjId) (e g : EnvId) (ne : Value) (K : Nat)
    (P : Value → State → σ → Prop) (fpH : Footprint),
    Closure s F e g X (F64.fin false 0 (-1074)) ne → OnClickOf s g X H → K + C ≤ s.fuel →
    (∀ w h1 (E : Value), Frame (fpMouse g) s w → K ≤ w.fuel →
      WP eng answer m h1 (callImpl eng (.obj H) .undefined #[E]) w fun v w' h' => Frame fpH w w' ∧ P v w' h') →
    WP eng answer (m + 2) h (callImpl eng (.obj F) .undefined #[.undefined]) s fun v w h' =>
      v = .undefined ∧ s.fuel ≤ w.fuel + K + C ∧ Frame ((fpMouse g).union fpH) s w ∧
      ∃ v1 w1, P v1 w1 h' ∧ Frame (fpMouse g) w1 w

/-- **ASSUMPTION (the capture pass)**: the closure of a click's capture dispatch (flags 4) on an element without an
`onClickCapture` handler calls nothing and writes nothing that existed, reading the host only. -/
def Capture (C : Nat) : Prop :=
  ∀ (m : Nat) (s : State) (h : σ) (F X : ObjId) (e g : EnvId) (ne : Value),
    Closure s F e g X (F64.fin false 4503599627370496 (-50)) ne → C ≤ s.fuel →
    WP eng answer (m + 2) h (callImpl eng (.obj F) .undefined #[.undefined]) s fun v w h' =>
      v = .undefined ∧ s.fuel ≤ w.fuel + C ∧ Frame {} s w ∧ h' = h

/-- `OnClickOf` stays true through a frame that writes no properties and not react-dom's props key. -/
theorem OnClickOf.frame {fp : Footprint} {s w : State} {g : EnvId} {X H : ObjId} (hO : OnClickOf s g X H)
    (hF : Frame fp s w) (hp : fp.props = []) (hg : g < s.envs.size)
    (hk : (g, JSStr.ofString "internalPropsKey") ∉ fp.binds) : OnClickOf w g X H := by
  have eo : ∀ o, o < s.heap.size → w.objEntry o = s.objEntry o := fun o ho => objEntry_frame hF ho (by simp [hp])
  obtain ⟨⟨hX, hH⟩, ⟨a0, b0, c0, ht⟩, ⟨B, Pr, kP, a, b, c, a', b', c', a'', b'', c'', hK, hB, hPr, hs, hBp, hon, hdis,
    dH, hdH⟩⟩ := hO
  refine ⟨⟨Nat.lt_of_lt_of_le hX hF.heap_le, Nat.lt_of_lt_of_le hH hF.heap_le⟩, ⟨a0, b0, c0, by rw [eo _ hX]; exact ht⟩,
    ⟨B, Pr, kP, a, b, c, a', b', c', a'', b'', c'', BindIs.frame hK hF hg hk, Nat.lt_of_lt_of_le hB hF.heap_le,
      Nat.lt_of_lt_of_le hPr hF.heap_le, by rw [eo _ hX]; exact hs, by rw [eo _ hB]; exact hBp,
      by rw [eo _ hPr]; exact hon, by rw [eo _ hPr]; exact hdis, dH, by rw [eo _ hH]; exact hdH⟩⟩

end

end ReactClickContract

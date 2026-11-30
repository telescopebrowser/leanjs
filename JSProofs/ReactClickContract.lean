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
structure OnClickOf (s : State) (g : EnvId) (X H B Pr : ObjId) : Prop where
  lt : X < s.heap.size ∧ H < s.heap.size
  host : ∃ a b c, (s.objEntry X).props.get? (.str "tag") =
    some (.data (.num (F64.fin false 5629499534213120 (-50))) a b c)
  node : ∃ kP a b c a' b' c' a'' b'' c'',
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
  ∀ (m : Nat) (s : State) (h : σ) (F X H B Pr : ObjId) (e g : EnvId) (ne : Value) (K : Nat)
    (P : Value → State → σ → Prop) (fpH : Footprint),
    Closure s F e g X (F64.fin false 0 (-1074)) ne → OnClickOf s g X H B Pr → K + C ≤ s.fuel →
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
theorem OnClickOf.frame {fp : Footprint} {s w : State} {g : EnvId} {X H B Pr : ObjId} (hO : OnClickOf s g X H B Pr)
    (hF : Frame fp s w) (hp : fp.props = []) (hg : g < s.envs.size)
    (hk : (g, JSStr.ofString "internalPropsKey") ∉ fp.binds) : OnClickOf w g X H B Pr := by
  have eo : ∀ o, o < s.heap.size → w.objEntry o = s.objEntry o := fun o ho => objEntry_frame hF ho (by simp [hp])
  obtain ⟨⟨hX, hH⟩, ⟨a0, b0, c0, ht⟩, ⟨kP, a, b, c, a', b', c', a'', b'', c'', hK, hB, hPr, hs, hBp, hon, hdis,
    dH, hdH⟩⟩ := hO
  refine ⟨⟨Nat.lt_of_lt_of_le hX hF.heap_le, Nat.lt_of_lt_of_le hH hF.heap_le⟩, ⟨a0, b0, c0, by rw [eo _ hX]; exact ht⟩,
    ⟨kP, a, b, c, a', b', c', a'', b'', c'', BindIs.frame hK hF hg hk, Nat.lt_of_lt_of_le hB hF.heap_le,
      Nat.lt_of_lt_of_le hPr hF.heap_le, by rw [eo _ hX]; exact hs, by rw [eo _ hB]; exact hBp,
      by rw [eo _ hPr]; exact hon, by rw [eo _ hPr]; exact hdis, dH, by rw [eo _ hH]; exact hdH⟩⟩

/-- `OnClickOf` through a frame whose property writes avoid the properties it reads: `tag`, `stateNode`, `onClick`,
`disabled` and React's props key, `kP` here. -/
theorem OnClickOf.frame' {fp : Footprint} {s w : State} {g : EnvId} {X H B Pr : ObjId} {kP : JSStr}
    (hO : OnClickOf s g X H B Pr) (hF : Frame fp s w) (hg : g < s.envs.size)
    (hk : (g, JSStr.ofString "internalPropsKey") ∉ fp.binds)
    (hKP : BindIs s g (JSStr.ofString "internalPropsKey") (.str kP))
    (hp : ∀ p ∈ fp.props, p.2 ≠ .str "tag" ∧ p.2 ≠ .str "stateNode" ∧ p.2 ≠ .str "onClick" ∧
      p.2 ≠ .str "disabled" ∧ p.2 ≠ .str kP) : OnClickOf w g X H B Pr := by
  have pr : ∀ o (k : JSStr), o < s.heap.size → (∀ p ∈ fp.props, p.2 ≠ .str k) →
      (w.objEntry o).props.get? (.str k) = (s.objEntry o).props.get? (.str k) := fun o k ho hn =>
    props_frame hF ho (by
      cases hc : fp.props.contains (o, .str k)
      · rfl
      · exact absurd rfl (hn _ (List.contains_iff_mem.mp hc)))
  obtain ⟨⟨hX, hH⟩, ⟨a0, b0, c0, ht⟩, ⟨kP', a, b, c, a', b', c', a'', b'', c'', hK, hB, hPr, hs, hBp, hon, hdis,
    dH, hdH⟩⟩ := hO
  have ek : kP' = kP := by
    obtain ⟨bm, o, bd, hd, hb, hv, -⟩ := hK
    obtain ⟨bm', o', bd', hd', hb', hv', -⟩ := hKP
    rw [hd] at hd'; simp only [Option.some.injEq, Prod.mk.injEq] at hd'; obtain ⟨rfl, rfl⟩ := hd'
    rw [hb] at hb'; simp only [Option.some.injEq] at hb'; subst hb'
    rw [hv] at hv'; simpa using hv'
  subst ek
  refine ⟨⟨Nat.lt_of_lt_of_le hX hF.heap_le, Nat.lt_of_lt_of_le hH hF.heap_le⟩,
    ⟨a0, b0, c0, by rw [pr _ _ hX (fun p hm => (hp p hm).1)]; exact ht⟩,
    ⟨kP', a, b, c, a', b', c', a'', b'', c'', BindIs.frame hK hF hg hk, Nat.lt_of_lt_of_le hB hF.heap_le,
      Nat.lt_of_lt_of_le hPr hF.heap_le, by rw [pr _ _ hX (fun p hm => (hp p hm).2.1)]; exact hs,
      by rw [pr _ _ hB (fun p hm => (hp p hm).2.2.2.2)]; exact hBp,
      by rw [pr _ _ hPr (fun p hm => (hp p hm).2.2.1)]; exact hon,
      by rw [pr _ _ hPr (fun p hm => (hp p hm).2.2.2.1)]; exact hdis, dH, by rw [kind_frame hF hH]; exact hdH⟩⟩

/-- `OnClickOf` through a frame that writes no property of `X`, `B`, `Pr` and not react-dom's props key. -/
theorem OnClickOf.frameObj {fp : Footprint} {s w : State} {g : EnvId} {X H B Pr : ObjId}
    (hO : OnClickOf s g X H B Pr) (hF : Frame fp s w) (hg : g < s.envs.size)
    (hk : (g, JSStr.ofString "internalPropsKey") ∉ fp.binds)
    (hp : ∀ p ∈ fp.props, p.1 ≠ X ∧ p.1 ≠ B ∧ p.1 ≠ Pr) : OnClickOf w g X H B Pr := by
  have pr : ∀ o (k : JSStr), o < s.heap.size → (∀ p ∈ fp.props, p.1 ≠ o) →
      (w.objEntry o).props.get? (.str k) = (s.objEntry o).props.get? (.str k) := fun o k ho hn =>
    props_frame hF ho (by
      cases hc : fp.props.contains (o, .str k)
      · rfl
      · exact absurd rfl (hn _ (List.contains_iff_mem.mp hc)))
  obtain ⟨⟨hX, hH⟩, ⟨a0, b0, c0, ht⟩, ⟨kP, a, b, c, a', b', c', a'', b'', c'', hK, hB, hPr, hs, hBp, hon, hdis,
    dH, hdH⟩⟩ := hO
  refine ⟨⟨Nat.lt_of_lt_of_le hX hF.heap_le, Nat.lt_of_lt_of_le hH hF.heap_le⟩,
    ⟨a0, b0, c0, by rw [pr _ _ hX (fun p hm => (hp p hm).1)]; exact ht⟩,
    ⟨kP, a, b, c, a', b', c', a'', b'', c'', BindIs.frame hK hF hg hk, Nat.lt_of_lt_of_le hB hF.heap_le,
      Nat.lt_of_lt_of_le hPr hF.heap_le, by rw [pr _ _ hX (fun p hm => (hp p hm).1)]; exact hs,
      by rw [pr _ _ hB (fun p hm => (hp p hm).2.1)]; exact hBp,
      by rw [pr _ _ hPr (fun p hm => (hp p hm).2.2)]; exact hon,
      by rw [pr _ _ hPr (fun p hm => (hp p hm).2.2)]; exact hdis, dH, by rw [kind_frame hF hH]; exact hdH⟩⟩

end

end ReactClickContract

import JSProofs.GNMGen
import JSProofs.GCIGen
import JSProofs.ReactDispatchEvent
import JSProofs.Loops5

/-!
# React's `getNearestMountedFiber` for the clicked button (zippy docs/react-proofs.md)

```js
function getNearestMountedFiber(fiber) {
  for (var node = fiber, nextNode = node; nextNode && !nextNode.alternate; )
    (node = nextNode), 0 !== (node.flags & 4098) && (fiber = node.return), (nextNode = node.return);
  for (; node.return; ) node = node.return;
  return 3 === node.tag ? fiber : null;
}
```
The button's fiber after the first render has an alternate (the first loop does not run); its `return` chain is the
counter's fiber, then the host root (tag 3): the fiber itself, mounted. Nothing is written.
-/

open ES ES.M HostRuns Logic
open Std (HashMap)

namespace ReactNearestMounted

section
variable {eng : Engine} {σ : Type} {answer : HostAnswer σ}

theorem simple (d : FuncData) (hc : d.code = GNMGen.getNearestMountedFiber_func) : FDI.Simple d := by
  constructor <;> rw [hc] <;> try rfl
  simp [GNMGen.getNearestMountedFiber_func, Func.params, Func.info]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem gnm_spec {n : Nat} {h : σ} {fo : ObjId} {d : FuncData} {t : Value} {s : State}
    {X XA C Rt : ObjId} {aw ae ac xw xe xc cw ce cc rw re rc tw te tc : Bool}
    (hlt : fo < s.heap.size) (hk : (s.objEntry fo).kind = .func d) (hf : 40 ≤ s.fuel)
    (hcode : d.code = GNMGen.getNearestMountedFiber_func) (hcls : d.isClassCtor = false) (hmode : d.thisMode = .strict)
    (hX : X < s.heap.size) (hXk : (s.objEntry X).kind.isPlain = true)
    (hXa : (s.objEntry X).props.get? (.str "alternate") = some (.data (.obj XA) aw ae ac))
    (hXr : (s.objEntry X).props.get? (.str "return") = some (.data (.obj C) xw xe xc))
    (hC : C < s.heap.size) (hCk : (s.objEntry C).kind.isPlain = true)
    (hCr : (s.objEntry C).props.get? (.str "return") = some (.data (.obj Rt) cw ce cc))
    (hRt : Rt < s.heap.size) (hRtk : (s.objEntry Rt).kind.isPlain = true)
    (hRtr : (s.objEntry Rt).props.get? (.str "return") = some (.data .null rw re rc))
    (hRtt : (s.objEntry Rt).props.get? (.str "tag") =
      some (.data (.num (F64.fin false 6755399441055744 (-51))) tw te tc)) :
    WP eng answer n h (callImpl eng (.obj fo) t #[.obj X]) s fun v w h' =>
      v = .obj X ∧ Frame {} s w ∧ s.fuel ≤ w.fuel + 40 ∧ h' = h := by
  apply wp_callGen GNMGen.getNearestMountedFiber_eq (by decide) hlt hk (by omega) hcls hmode
    (by rw [hcode]; rfl) (by rw [hcode]; rfl) (simple d hcode) (by rw [hcode]; rfl) (by rw [hcode]; rfl)
  have hpn : d.code.info.fdi.paramNames = #[JSStr.ofString "fiber"] := by rw [hcode]; rfl
  have hv : d.code.info.fdi.varNames = #[JSStr.ofString "node", JSStr.ofString "nextNode"] := by rw [hcode]; rfl
  have hl : FDI.lexDecls d = #[] := by simp [FDI.lexDecls, hcode, GNMGen.getNearestMountedFiber_func, Func.info]
  have ha : d.code.isAsync = false := by rw [hcode]; rfl
  clear hcode
  simp only [GNMGen.getNearestMountedFiber]
  repeat (first | (refine wp_forVar ?_) | (refine wp_forNone ?_) | js_go | js_norm [hpn, hv, hl, ha, hX, hXk, hXa, hXr, hC, hCk, hCr, hRt, hRtk, hRtr, hRtt, FDI.fdiCtx, Sem.inner] | js_split)
  all_goals (try apply And.intro)
  all_goals (try apply And.intro)
  all_goals (try apply And.intro)
  all_goals first | rfl | omega | frame_go' [*]

/-- **`obj[key]`**, the key a string naming a property found as `obj.key` is (`GetsC`). -/
theorem wp_getStrKey {n : Nat} {h : σ} {obj ke : Sem.CExpr} {ctx : Ctx} {s : State} {Q : Value → State → σ → Prop}
    (hw : WP eng answer n h (obj ctx) s fun bv w1 h1 => WP eng answer n h1 (ke ctx) w1 fun kv w2 h2 =>
      ∃ ks, kv = .str ks ∧ GetsC w2 bv ks fun v => Q v w2 h2) :
    WP eng answer n h (Sem.getValue (Sem.memberRef obj (.computed ke) false) ctx) s Q := by
  rw [wp_iff_wpr]
  simp only [Sem.getValue, Sem.memberRef, M.bind_eq, M.bind_apply]
  apply wpr_bind
  apply wpr_bind
  refine wp_mono hw fun bv w1 h1 hk => ?_
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  apply wp_bind
  refine wp_mono hk fun kv w2 h2 ⟨ks, hkv, hg⟩ => ?_
  subst hkv
  obtain ⟨o, m, hb, hc, hm, hna, q⟩ := getsC_getsTo hg
  subst hb
  refine wp_of_eq (a := Ref.prop (.obj o) (.str ks) ctx.strict none) rfl ?_
  exact wp_of_eq (by rw [getRefValue_prop]; exact Obj'.get_chain w2 _ _ m o hc hm hna) q

theorem simpleC (d : FuncData) (hc : d.code = GCIGen.getClosestInstanceFromNode_func) : FDI.Simple d := by
  constructor <;> rw [hc] <;> try rfl
  simp [GCIGen.getClosestInstanceFromNode_func, Func.params, Func.info]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **`getClosestInstanceFromNode(button)`**: the button's own fiber, which React keeps on its node under the
module's `internalInstanceKey`; nothing written. -/
theorem gci_spec {n : Nat} {h : σ} {fo : ObjId} {d : FuncData} {t : Value} {s : State}
    {bG : HashMap JSStr Binding} {oG : Option EnvId} {bdK : Binding} {k : JSStr}
    {B X : ObjId} {bw be bc : Bool}
    (hlt : fo < s.heap.size) (hk : (s.objEntry fo).kind = .func d) (hf : 60 ≤ s.fuel)
    (hcode : d.code = GCIGen.getClosestInstanceFromNode_func) (hcls : d.isClassCtor = false)
    (hmode : d.thisMode = .strict)
    (hG : d.env < s.envs.size) (hGe : Scope.declLike? (s.envEntry d.env) = some (bG, oG))
    (hGK : bG[JSStr.ofString "internalInstanceKey"]? = some bdK) (hGKv : bdK.value = some (.str k))
    (hB : B < s.heap.size) (hBk : (s.objEntry B).kind.isPlain = true)
    (hBx : (s.objEntry B).props.get? (.str k) = some (.data (.obj X) bw be bc)) :
    WP eng answer n h (callImpl eng (.obj fo) t #[.obj B]) s fun v w h' =>
      v = .obj X ∧ Frame {} s w ∧ s.fuel ≤ w.fuel + 60 ∧ h' = h := by
  apply wp_callGen GCIGen.getClosestInstanceFromNode_eq (by decide) hlt hk (by omega) hcls hmode
    (by rw [hcode]; rfl) (by rw [hcode]; rfl) (simpleC d hcode) (by rw [hcode]; rfl) (by rw [hcode]; rfl)
  have hpn : d.code.info.fdi.paramNames = #[JSStr.ofString "targetNode"] := by rw [hcode]; rfl
  have hv : d.code.info.fdi.varNames = #[JSStr.ofString "targetInst", JSStr.ofString "parentNode"] := by rw [hcode]; rfl
  have hl : FDI.lexDecls d = #[] := by simp [FDI.lexDecls, hcode, GCIGen.getClosestInstanceFromNode_func, Func.info]
  have ha : d.code.isAsync = false := by rw [hcode]; rfl
  have hne : s.envs.size ≠ d.env := Nat.ne_of_gt hG
  have hG1 : d.env < s.envs.size + 1 := Nat.lt_succ_of_lt hG
  clear hcode
  simp only [GCIGen.getClosestInstanceFromNode]
  repeat (first | (refine wp_getStrKey ?_) | (refine ⟨_, rfl, ?_⟩) | (refine wp_forVar ?_) | (refine wp_forNone ?_) | js_go | js_norm [hpn, hv, hl, ha, hG, hG1, hne, Ne.symm hne, hGe, hGK, hGKv, hB, hBk, hBx, FDI.fdiCtx, Sem.inner] | js_split)
  all_goals (try apply And.intro)
  all_goals (try apply And.intro)
  all_goals (try apply And.intro)
  all_goals first | rfl | omega | frame_go' [*, hne, Ne.symm hne, hG1]

end

end ReactNearestMounted

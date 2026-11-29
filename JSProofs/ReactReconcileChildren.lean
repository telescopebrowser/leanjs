import JSProofs.ReactReconcileFibers
import JSProofs.RChGen

/-!
# `reconcileChildren` for the counter's re-render (zippy docs/react-proofs.md)

`reconcileChildren(current, workInProgress, nextChildren, renderLanes)` with a current fiber: the work in
progress's child is `reconcileChildFibers(workInProgress, current.child, nextChildren, renderLanes)`
(`ReactReconcileFibers.click_spec`: the current button fiber's alternate reused).
-/

open ES ES.M HostRuns Logic ReactReconcileImpl ReactReconcileFibers
open Std (HashMap)

namespace ReactReconcileChildren

section
variable {eng : Engine} {σ : Type} {answer : HostAnswer σ}

theorem wp_gen_state {n : Nat} {h : σ} {α : Type} {x : M α} {s : State} {Q : α → State → σ → Prop}
    (hw : ∀ St, St = s → WP eng answer n h x St Q) : WP eng answer n h x s Q := hw s rfl

/-- What it writes: reconcileChildFibers' and the work in progress's child. -/
def fpC (g : EnvId) (X RF : ObjId) : Footprint := ⟨(fpR g X).binds, (fpR g X).props ++ [(RF, .str "child")], false⟩

theorem simpleC (d : FuncData) (hc : d.code = RChGen.reconcileChildren_func) : FDI.Simple d := by
  constructor <;> rw [hc] <;> try rfl
  simp [RChGen.reconcileChildren_func, Func.params, Func.info]

set_option linter.unusedVariables false in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- **`reconcileChildren(current, workInProgress, element, lanes)`** for the button. Its callees are contracts
(`facts_compose` composes it). -/
theorem click_spec_c {n : Nat}
    {h : σ}
    {fo : ObjId}
    {d : FuncData}
    {s : State}
    {fU : ObjId}
    {dU : FuncData}
    {bR bG : HashMap JSStr Binding}
    {g : EnvId}
    {bdCW : Binding}
    {H X : ObjId}
    {fl : F64}
    {vHT vCL vL vC vMP vMS vUQ vI vR vRC o0 o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 : Value}
    {r0w r0e r0c r1w r1e r1c r2w r2e r2c r3w r3e r3c r4w r4e r4c r5w r5e r5c r6w r6e r6c r7w r7e r7c r8w r8e r8c r9w r9e r9c r10w r10e r10c r11w r11e r11c r12w r12e r12c r13w r13e r13c e0 c0 e1 c1 e2 c2 e3 c3 e4 c4 e5 c5 e6 c6 e7 c7 e8 c8 e9 c9 e10 c10 e11 c11 e12 c12 e13 c13 e14 c14 e15 c15 : Bool}
    {oG : Option EnvId}
    -- (useFiber's record: the reconciler's closure, whose outer record is the module's)
    (hE : dU.env < s.envs.size)
    (hG : g < s.envs.size)
    (hGe : Scope.declLike? (s.envEntry g) = some (bG, oG))
    (hf : 170 ≤ s.fuel)
    (hX : X < s.heap.size)
    {fI fDel fPl fCR RF El C OP : ObjId}
    {dI dDel dPl dCR : FuncData}
    {ln vEl vFr : Value}
    {bdDel bdUF bdPl bdST bdFr bdEl bdCR : Binding}
    {ew ee ec kw ke kc yw ye yc pw pe pc bkw bke bkc bew bee bec aw ae ac rew rec : Bool}
    {rv0 : Value}
    -- (reconcileChildFibersImpl, in the reconciler's closure record, as are its helpers)
    -- (the module: the element and fragment symbols, coerceRef)
    -- (the new child: the button element; its props have no ref)
    -- (the current child: a button with no key and no sibling; its alternate, reused, points back to it)
    -- (the closures, the element, its props, Object.prototype are not the reused fiber)
    {fR : ObjId}
    {dR : FuncData}
    {bdRI bdT bdTS : Binding}
    -- (the reconciler's returned function, in its closure record; the module's thenable variables)
    (hR : fR < s.heap.size)
    (hRk : (s.objEntry fR).kind = .func dR)
    {fC C0 : ObjId}
    {dC : FuncData}
    {tC : Value}
    {bdRCF : Binding}
    {c0w c0e c0c cw cc : Bool}
    {ch0 : Value}
    -- (reconcileChildren, a module function; `reconcileChildFibers` the reconciler's returned function)
    (hRC : fC < s.heap.size)
    (hRCk : (s.objEntry fC).kind = .func dC)
    (hRCcode : dC.code = RChGen.reconcileChildren_func)
    (hRCcls : dC.isClassCtor = false)
    (hRCmode : dC.thisMode = .strict)
    (hRCenv : dC.env = g)
    (hGRCF : bG[JSStr.ofString "reconcileChildFibers"]? = some bdRCF)
    (hGRCFv : bdRCF.value = some (.obj fR))
    -- (the current fiber, whose child is the current button fiber; the work in progress's child)
    (hC0 : C0 < s.heap.size)
    (hC0k : (s.objEntry C0).kind.isPlain = true)
    (hC0c : (s.objEntry C0).props.get? (.str "child") = some (.data (.obj H) c0w c0e c0c))
    (hRF : RF < s.heap.size)
    (hRFk : (s.objEntry RF).kind.isPlain = true)
    (hRFc : (s.objEntry RF).props.get? (.str "child") = some (.data ch0 true cw cc))
    (hRFX : RF ≠ X)
    (hcRF : ∀ w h1, Frame {} s w → 150 ≤ w.fuel →
      WP eng answer (n + 3) h1 (callImpl eng (.obj fR) .undefined #[.obj RF, .obj H, .obj El, ln]) w fun v w' h' =>
        v = .obj X ∧ Logic.Frame (fpR g X) w w' ∧ w.fuel ≤ w'.fuel + 150 ∧ h' = h1 ∧
        (w'.objEntry X).props.get? (.str "pendingProps") = some (.data (.obj C) true e0 c0) ∧
        (w'.objEntry X).props.get? (.str "type") = some (.data (vHT) true e1 c1) ∧
        (w'.objEntry X).props.get? (.str "flags") = some (.data (.num (numberBinOp .bitAnd fl (F64.fin false 5062151534280704 (-22)))) true e2 c2) ∧
        (w'.objEntry X).props.get? (.str "subtreeFlags") = some (.data (.num (F64.fin false 0 (-1074))) true e3 c3) ∧
        (w'.objEntry X).props.get? (.str "deletions") = some (.data (.null) true e4 c4) ∧
        (w'.objEntry X).props.get? (.str "childLanes") = some (.data (vCL) true e5 c5) ∧
        (w'.objEntry X).props.get? (.str "lanes") = some (.data (vL) true e6 c6) ∧
        (w'.objEntry X).props.get? (.str "child") = some (.data (vC) true e7 c7) ∧
        (w'.objEntry X).props.get? (.str "memoizedProps") = some (.data (vMP) true e8 c8) ∧
        (w'.objEntry X).props.get? (.str "memoizedState") = some (.data (vMS) true e9 c9) ∧
        (w'.objEntry X).props.get? (.str "updateQueue") = some (.data (vUQ) true e10 c10) ∧
        (w'.objEntry X).props.get? (.str "dependencies") = some (.data (.null) true e11 c11) ∧
        (w'.objEntry X).props.get? (.str "sibling") = some (.data .null true e12 c12) ∧
        (w'.objEntry X).props.get? (.str "index") = some (.data (.num (F64.fin false 0 (-1074))) true e13 c13) ∧
        (w'.objEntry X).props.get? (.str "ref") = some (.data .null true e14 c14) ∧
        (w'.objEntry X).props.get? (.str "refCleanup") = some (.data (vRC) true e15 c15) ∧
        w'.realm = w.realm ∧ (w'.objEntry X).props.get? (.str "return") = some (.data (.obj RF) true rew rec) ∧
        Scope.declLike? (w'.envEntry g) = some ((bG.modify (JSStr.ofString "thenableIndexCounter$1")
          (fun bd => { bd with value := some (.num (F64.fin false 0 (-1074))) })).modify (JSStr.ofString "thenableState$1")
          (fun bd => { bd with value := some .null }), oG)) :
    WP eng answer (n + 4) h (callImpl eng (.obj fC) tC #[.obj C0, .obj RF, .obj El, ln]) s fun v w h' =>
      v = .undefined ∧ Logic.Frame (fpC g X RF) s w ∧ s.fuel ≤ w.fuel + 170 ∧ h' = h ∧
      (w.objEntry X).props.get? (.str "pendingProps") = some (.data (.obj C) true e0 c0) ∧
      (w.objEntry X).props.get? (.str "type") = some (.data (vHT) true e1 c1) ∧
      (w.objEntry X).props.get? (.str "flags") = some (.data (.num (numberBinOp .bitAnd fl (F64.fin false 5062151534280704 (-22)))) true e2 c2) ∧
      (w.objEntry X).props.get? (.str "subtreeFlags") = some (.data (.num (F64.fin false 0 (-1074))) true e3 c3) ∧
      (w.objEntry X).props.get? (.str "deletions") = some (.data (.null) true e4 c4) ∧
      (w.objEntry X).props.get? (.str "childLanes") = some (.data (vCL) true e5 c5) ∧
      (w.objEntry X).props.get? (.str "lanes") = some (.data (vL) true e6 c6) ∧
      (w.objEntry X).props.get? (.str "child") = some (.data (vC) true e7 c7) ∧
      (w.objEntry X).props.get? (.str "memoizedProps") = some (.data (vMP) true e8 c8) ∧
      (w.objEntry X).props.get? (.str "memoizedState") = some (.data (vMS) true e9 c9) ∧
      (w.objEntry X).props.get? (.str "updateQueue") = some (.data (vUQ) true e10 c10) ∧
      (w.objEntry X).props.get? (.str "dependencies") = some (.data (.null) true e11 c11) ∧
      (w.objEntry X).props.get? (.str "sibling") = some (.data .null true e12 c12) ∧
      (w.objEntry X).props.get? (.str "index") = some (.data (.num (F64.fin false 0 (-1074))) true e13 c13) ∧
      (w.objEntry X).props.get? (.str "ref") = some (.data .null true e14 c14) ∧
      (w.objEntry X).props.get? (.str "refCleanup") = some (.data (vRC) true e15 c15) ∧
      w.realm = s.realm ∧ (w.objEntry X).props.get? (.str "return") = some (.data (.obj RF) true rew rec) ∧
      Scope.declLike? (w.envEntry g) = some ((bG.modify (JSStr.ofString "thenableIndexCounter$1")
        (fun bd => { bd with value := some (.num (F64.fin false 0 (-1074))) })).modify (JSStr.ofString "thenableState$1")
        (fun bd => { bd with value := some .null }), oG) ∧
      (w.objEntry RF).props.get? (.str "child") = some (.data (.obj X) true cw cc) := by
  apply wp_callGen RChGen.reconcileChildren_eq (by decide) hRC hRCk (by omega) hRCcls hRCmode
    (by rw [hRCcode]; rfl) (by rw [hRCcode]; rfl) (simpleC dC hRCcode) (by rw [hRCcode]; rfl) (by rw [hRCcode]; rfl)
  have hpn : dC.code.info.fdi.paramNames = #[JSStr.ofString "current", JSStr.ofString "workInProgress",
      JSStr.ofString "nextChildren", JSStr.ofString "renderLanes"] := by rw [hRCcode]; rfl
  have hv : dC.code.info.fdi.varNames = #[] := by rw [hRCcode]; rfl
  have hl : FDI.lexDecls dC = #[] := by simp [FDI.lexDecls, hRCcode, RChGen.reconcileChildren_func, Func.info]
  have ha : dC.code.isAsync = false := by rw [hRCcode]; rfl
  have hne : s.envs.size ≠ dU.env := Nat.ne_of_gt hE
  have hE1 : dU.env < s.envs.size + 1 := Nat.lt_succ_of_lt hE
  have hneG : s.envs.size ≠ g := Nat.ne_of_gt hG
  have hG1 : g < s.envs.size + 1 := Nat.lt_succ_of_lt hG
  clear hRCcode
  simp only [RChGen.reconcileChildren]
  js [hpn, hv, hl, ha, hRCenv, hG, hG1, hneG, Ne.symm hneG, hGe, hGRCF, hGRCFv, hC0, hC0k, hC0c, hRF, hRFk, hR, hRk,
    FDI.fdiCtx, Sem.inner]
  refine ⟨by js_norm [CallableC, hR, hRk], ?_⟩
  refine wp_gen_state fun St hSt => ?_
  have hStO : ∀ o, St.objEntry o = s.objEntry o := by intro o; rw [hSt]; rfl
  have hStz : St.heap.size = s.heap.size := by rw [hSt]; rfl
  have hStE : St.envs.size = s.envs.size + 1 := by rw [hSt]; js_norm
  have hStF : St.fuel = s.fuel - 1 := by rw [hSt]; js_norm
  have hStU : St.envEntry dU.env = s.envEntry dU.env := by rw [hSt]; js_norm [hE, hne, Ne.symm hne]
  have hStg : Scope.declLike? (St.envEntry g) = some (bG, oG) := by rw [hSt]; js_norm [hG, hGe, hneG, Ne.symm hneG]
  have hStK : St.envEntry s.envs.size = (bodyState s fC dC tC #[.obj C0, .obj RF, .obj El, ln]).envEntry s.envs.size := by
    rw [hSt]
  have hF0 : Frame {} s St := by rw [hSt]; exact frame_bodyState (frame_refl _ s) _ _ _ _
  clear hSt
  refine wp_mono (hcRF _ _ hF0 (by rw [hStF]; omega)) ?postR
  intro v1 w1 h1 ⟨hv1, hF1, hfu1, hh1, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, hr1, hret1,
    hg1⟩
  subst v1 h1
  have hRFw : w1.objEntry RF = s.objEntry RF := by
    rw [objEntry_frame hF1 (by rw [hStz]; exact hRF) (by simp [fpR, fpI, ReactCreateWIP.fp, Ne.symm hRFX]), hStO]
  have hRFw1 : RF < w1.heap.size := Nat.lt_of_lt_of_le (by rw [hStz]; exact hRF) hF1.heap_le
  have hXw1 : X < w1.heap.size := Nat.lt_of_lt_of_le (by rw [hStz]; exact hX) hF1.heap_le
  have hw1K : w1.envEntry s.envs.size = St.envEntry s.envs.size :=
    envEntry_frame hF1 (by rw [hStE]; exact Nat.lt_succ_self _) (by simp [fpR, hneG, Ne.symm hneG])
  rw [hStK] at hw1K
  have hw1E : s.envs.size < w1.envs.size := Nat.lt_of_lt_of_le (by rw [hStE]; exact Nat.lt_succ_self _) hF1.envs_le
  js [hpn, hv, hl, ha, hRFw, hRFw1, hRF, hRFk, hRFc, hw1K, hw1E, FDI.fdiCtx, Sem.inner]
  have hFs : Frame (fpR g X) s St := frame_mono hF0 (fun p hp => by simp at hp) (fun p hp => by simp at hp)
    (fun _ => rfl)
  refine ⟨frame_restore (frame_mono (frame_setProp_prop (frame_extend hFs hF1 (by simp [fpR]) (by simp [fpR])
    (fun _ => rfl)) hRF _ _) ?_ ?_ ?_) s, by rw [hStF] at hfu1; omega, rfl⟩
  · intro p hp; simpa [fpC, fpR] using hp
  · intro p hp; revert p; simp [fpC, fpR, fpI, ReactCreateWIP.fp]
  · intro _; rfl

end

end ReactReconcileChildren

import JSProofs.FIBTGen
import JSProofs.ReactNearestMounted

/-!
# React's `findInstanceBlockingTarget` for the clicked button (zippy docs/react-proofs.md)

```js
function findInstanceBlockingTarget(targetNode) {
  return_targetInst = null;
  targetNode = getClosestInstanceFromNode(targetNode);
  if (null !== targetNode) {
    var nearestMounted = getNearestMountedFiber(targetNode);
    if (null === nearestMounted) targetNode = null;
    else {
      var tag = nearestMounted.tag;
      if (13 === tag) { … } else if (31 === tag) { … } else if (3 === tag) { … }
      else nearestMounted !== targetNode && (targetNode = null);
    }
  }
  return_targetInst = targetNode;
  return null;
}
```
The button's node: its fiber (`getClosestInstanceFromNode`, `ReactNearestMounted.gci_spec`), mounted
(`getNearestMountedFiber`, `gnm_spec`), a host component (tag 5): it is the target, nothing blocks. The callees are
hypotheses here.
-/

open ES ES.M HostRuns Logic
open Std (HashMap)
open ReactFacts (BindIs PropIs)

namespace ReactBlockingTarget

section
variable {eng : Engine} {σ : Type} {answer : HostAnswer σ}

theorem simple (d : FuncData) (hc : d.code = FIBTGen.findInstanceBlockingTarget_func) : FDI.Simple d := by
  constructor <;> rw [hc] <;> try rfl
  simp [FIBTGen.findInstanceBlockingTarget_func, Func.params, Func.info]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
theorem fibt_spec {n : Nat} {h : σ} {fo : ObjId} {d : FuncData} {t : Value} {s : State}
    {bG : HashMap JSStr Binding} {oG : Option EnvId} {bdR bdC bdN : Binding}
    {B X fC fN : ObjId} {tw te tc : Bool} {K : Nat}
    (hlt : fo < s.heap.size) (hk : (s.objEntry fo).kind = .func d) (hf : 2 * K + 60 ≤ s.fuel)
    (hcode : d.code = FIBTGen.findInstanceBlockingTarget_func) (hcls : d.isClassCtor = false)
    (hmode : d.thisMode = .strict)
    (hG : d.env < s.envs.size) (hGe : Scope.declLike? (s.envEntry d.env) = some (bG, oG))
    (hGR : bG[JSStr.ofString "return_targetInst"]? = some bdR) (hGRm : bdR.mutable = true)
    (hGRv : bdR.value.isSome = true)
    (hGC : bG[JSStr.ofString "getClosestInstanceFromNode"]? = some bdC) (hGCv : bdC.value = some (.obj fC))
    (hGN : bG[JSStr.ofString "getNearestMountedFiber"]? = some bdN) (hGNv : bdN.value = some (.obj fN))
    (hCo : fC < s.heap.size) (hCc : ∃ dd, (s.objEntry fC).kind = .func dd)
    (hNo : fN < s.heap.size) (hNc : ∃ dd, (s.objEntry fN).kind = .func dd)
    (hX : X < s.heap.size) (hXk : (s.objEntry X).kind.isPlain = true)
    (hXt : (s.objEntry X).props.get? (.str "tag") = some (.data (.num (F64.fin false 5629499534213120 (-50))) tw te tc))
    (hGcl : ∀ w h1, Frame (ReactDispatchEvent.fpB d.env) s w → K ≤ w.fuel →
      WP eng answer (n + 1) h1 (callImpl eng (.obj fC) .undefined #[.obj B]) w fun v w' h' =>
        v = .obj X ∧ Frame {} w w' ∧ w.fuel ≤ w'.fuel + K ∧ h' = h1)
    (hGnm : ∀ w h1, Frame (ReactDispatchEvent.fpB d.env) s w → K ≤ w.fuel →
      WP eng answer (n + 1) h1 (callImpl eng (.obj fN) .undefined #[.obj X]) w fun v w' h' =>
        v = .obj X ∧ Frame {} w w' ∧ w.fuel ≤ w'.fuel + K ∧ h' = h1) :
    WP eng answer (n + 2) h (callImpl eng (.obj fo) t #[.obj B]) s fun v w h' =>
      v = .null ∧ Frame (ReactDispatchEvent.fpB d.env) s w ∧ s.fuel ≤ w.fuel + 2 * K + 60 ∧ h' = h ∧
      BindIs w d.env (JSStr.ofString "return_targetInst") (.obj X) := by
  apply wp_callGen FIBTGen.findInstanceBlockingTarget_eq (by decide) hlt hk (by omega) hcls hmode
    (by rw [hcode]; rfl) (by rw [hcode]; rfl) (simple d hcode) (by rw [hcode]; rfl) (by rw [hcode]; rfl)
  have hpn : d.code.info.fdi.paramNames = #[JSStr.ofString "targetNode"] := by rw [hcode]; rfl
  have hv : d.code.info.fdi.varNames = #[JSStr.ofString "nearestMounted", JSStr.ofString "tag"] := by rw [hcode]; rfl
  have hl : FDI.lexDecls d = #[] := by simp [FDI.lexDecls, hcode, FIBTGen.findInstanceBlockingTarget_func, Func.info]
  have ha : d.code.isAsync = false := by rw [hcode]; rfl
  have e1 : d.env ≠ s.envs.size := Nat.ne_of_lt hG
  have e1' : s.envs.size ≠ d.env := Ne.symm e1
  have e4 : d.env < s.envs.size + 1 := Nat.lt_succ_of_lt hG
  obtain ⟨dC, hCk⟩ := hCc
  obtain ⟨dN, hNk⟩ := hNc
  clear hcode
  simp only [FIBTGen.findInstanceBlockingTarget]
  js_until [] [e1, e1', e4, hG, hGe, hGR, hGRm, hGRv, hGC, hGCv, hCo, hpn, hv, hl, ha, FDI.fdiCtx, Sem.inner]
  refine ⟨by js_norm [CallableC, hCo, hCk], ?_⟩
  refine wp_mono (hGcl _ _ ?frC (by simp; omega)) ?_
  case frC =>
    refine frame_setEnv_with_in (frame_bodyState (frame_refl _ _) _ _ _ _) hG ?_ (by simp [hGe]) (by simp [ReactDispatchEvent.fpB]) _
    simp only [js_simp, e1, false_and, if_false]
  rintro v1 w1 h1 ⟨rfl, hF1, hfu1, rfl⟩
  have hfw1 : K + 50 ≤ w1.fuel := by simp at hfu1; omega
  have hS1 : s.envs.size < w1.envs.size := Nat.lt_of_lt_of_le (by simp) hF1.envs_le
  have hGd1 : d.env < w1.envs.size := Nat.lt_trans hG hS1
  have hE1 := envEntry_frame0 hF1 (e := s.envs.size) (by simp)
  have hD1 := envEntry_frame0 hF1 (e := d.env) (by simp; omega)
  have hX1 : X < w1.heap.size := Nat.lt_of_lt_of_le (by simpa using hX) hF1.heap_le
  have hXo1 := objEntry_frame0 hF1 (o := X) (by simpa using hX)
  have hN1 : fN < w1.heap.size := Nat.lt_of_lt_of_le (by simpa using hNo) hF1.heap_le
  have hNo1 := objEntry_frame0 hF1 (o := fN) (by simpa using hNo)
  simp only [js_simp, e1, false_and, if_false] at hD1 hE1 hXo1 hNo1
  js_until [] [hfw1, hS1, hGd1, hE1, hD1, hX1, hXo1, hN1, hNo1, hGe, hGR, hGRm, hGRv, hGN, hGNv, hNo, hNk, hX, hXk, hXt, hpn, hv, hl, ha, FDI.fdiCtx, Sem.inner]
  refine ⟨by js_norm [CallableC, hN1, hNo1, hNk], ?_⟩
  refine wp_mono (hGnm _ _ ?frN (by first | omega | (simp; omega))) ?_
  case frN =>
    refine frame_setEnv_new ?_ (Nat.le_refl _) _
    refine frame_extend ?_ hF1 rfl rfl (fun _ => rfl)
    refine frame_setEnv_with_in (frame_bodyState (frame_refl _ _) _ _ _ _) hG ?_ (by simp [hGe]) (by simp [ReactDispatchEvent.fpB]) _
    simp only [js_simp, e1, false_and, if_false]
  rintro v2 w2 h2 ⟨rfl, hF2, hfu2, rfl⟩
  have hfw2 : 20 ≤ w2.fuel := by simp at hfu2; omega
  have hS2 : s.envs.size < w2.envs.size := Nat.lt_of_lt_of_le (by simp; omega) hF2.envs_le
  have hGd2 : d.env < w2.envs.size := Nat.lt_trans hG hS2
  have hE2 := envEntry_frame0 hF2 (e := s.envs.size) (by simp; omega)
  have hD2 := envEntry_frame0 hF2 (e := d.env) (by simp; omega)
  have hX2 : X < w2.heap.size := Nat.lt_of_lt_of_le (by simpa using hX1) hF2.heap_le
  have hXo2 := objEntry_frame0 hF2 (o := X) (by simpa using hX1)
  simp only [js_simp] at hD2 hE2 hXo2
  js [hfw2, hS2, hGd2, hE2, hD2, hD1, hE1, hX2, hXo2, hXo1, hGe, hGR, hGRm, hGRv, hX, hXk, hXt, hpn, hv, hl, ha, FDI.fdiCtx, Sem.inner]
  all_goals first | (rename_i hjs; simp at hjs; done) | skip
  all_goals refine ⟨?fr, by simp at hfu1 hfu2 ⊢; omega, ?bi⟩
  case bi =>
    rw [ReactFacts.bindIs_restore]
    refine BindIs.setEnv_assign (bm := bG.modify (JSStr.ofString "return_targetInst") fun bd =>
        { value := some Value.null, mutable := bd.mutable, strict := bd.strict, deletable := bd.deletable }) (o := oG)
      (bd := { value := some Value.null, mutable := bdR.mutable, strict := bdR.strict, deletable := bdR.deletable })
      (by simp; omega) ?_ ?_ (by simp [hGR]) (by simpa using hGRm)
    · simp only [js_simp, e1', e4, hGd2, false_and, and_true, if_false, if_true, hD2, hD1]
    · simp [declLike_withBindings', hGe]
  case fr =>
    refine frame_restore ?_ s
    refine frame_setEnv_with_in ?_ hG ?hent (by simp [declLike_withBindings', hGe]) (by simp [ReactDispatchEvent.fpB]) _
    case hent => simp only [js_simp, e1', e4, hGd2, false_and, and_true, if_false, if_true, hD2, hD1]
    refine frame_setEnv_new ?_ (Nat.le_refl _) _
    refine frame_extend ?_ hF2 rfl rfl (fun _ => rfl)
    refine frame_setEnv_new ?_ (Nat.le_refl _) _
    refine frame_extend ?_ hF1 rfl rfl (fun _ => rfl)
    refine frame_setEnv_with_in (frame_bodyState (frame_refl _ _) _ _ _ _) hG ?_ (by simp [hGe]) (by simp [ReactDispatchEvent.fpB]) _
    simp only [js_simp, e1, false_and, if_false]

end

end ReactBlockingTarget

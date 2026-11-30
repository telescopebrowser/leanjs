import JSProofs.BUGen
import JSProofs.ReactPluginDispatch

/-!
# React's `batchedUpdates$1` outside an event handler (zippy docs/react-proofs.md)

```js
function batchedUpdates$1(fn, a, b) {
  if (isInsideEventHandler) return fn(a, b);
  isInsideEventHandler = !0;
  try { var JSCompiler_inline_result = fn(a); return JSCompiler_inline_result; }
  finally {
    if (((isInsideEventHandler = !1), null !== restoreTarget || null !== restoreQueue)) …
  }
}
```
Not inside a handler: the flag set around `fn(undefined)` (a contract), then cleared; no controlled input to restore
(`restoreTarget`, `restoreQueue` null before and after `fn`), so nothing else runs. `fn`'s result is the result.
-/

open ES ES.M HostRuns Logic
open Std (HashMap)
open ReactFacts (BindIs)

namespace ReactBatched

/-- What `batchedUpdates$1` itself writes: the flag. -/
def fpI (g : EnvId) : Footprint := ⟨[(g, JSStr.ofString "isInsideEventHandler")], [], false⟩

/-- After `fn` returns: the flag, and the call's own record `e` (`fn`'s result kept in it). -/
def fpJ (g e : EnvId) : Footprint :=
  ⟨[(g, JSStr.ofString "isInsideEventHandler"), (e, JSStr.ofString "JSCompiler_inline_result")], [], false⟩

@[simp] theorem fpI_props (g : EnvId) : (fpI g).props = [] := rfl
@[simp] theorem fpI_jobs (g : EnvId) : (fpI g).jobs = false := rfl

section
variable {eng : Engine} {σ : Type} {answer : HostAnswer σ}

theorem simple (d : FuncData) (hc : d.code = BUGen.fn2_func) : FDI.Simple d := by
  constructor <;> rw [hc] <;> try rfl
  simp [BUGen.fn2_func, Func.params, Func.info]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
theorem bu_spec {n : Nat} {h : σ} {fo : ObjId} {d : FuncData} {t : Value} {s : State}
    {bG : HashMap JSStr Binding} {oG : Option EnvId} {bdI bdT bdQ : Binding}
    {F : ObjId} {rv : Value} {K : Nat} {fpF : Footprint} {R : State → σ → Prop} {HI : σ → Prop}
    (hlt : fo < s.heap.size) (hk : (s.objEntry fo).kind = .func d) (hf : K + 60 ≤ s.fuel)
    (hcode : d.code = BUGen.fn2_func) (hcls : d.isClassCtor = false) (hmode : d.thisMode = .strict)
    (hG : d.env < s.envs.size) (hGe : Scope.declLike? (s.envEntry d.env) = some (bG, oG))
    (hGI : bG[JSStr.ofString "isInsideEventHandler"]? = some bdI) (hGIv : bdI.value = some (.bool false))
    (hGIm : bdI.mutable = true)
    (hGT : bG[JSStr.ofString "restoreTarget"]? = some bdT) (hGTv : bdT.value = some .null)
    (hGQ : bG[JSStr.ofString "restoreQueue"]? = some bdQ) (hGQv : bdQ.value = some .null)
    (hFo : F < s.heap.size) (hFc : ∃ dd, (s.objEntry F).kind = .func dd)
    (hHI : HI h)
    (hF : ∀ w h1, HI h1 → Frame (fpI d.env) s w → K ≤ w.fuel →
      BindIs w d.env (JSStr.ofString "isInsideEventHandler") (.bool true) →
      WP eng answer (n + 1) h1 (callImpl eng (.obj F) .undefined #[.undefined]) w fun v w' h' =>
        v = rv ∧ Frame fpF w w' ∧ w.fuel ≤ w'.fuel + K ∧ R w' h')
    (hfpF : ∀ p ∈ fpF.binds, p.1 < s.envs.size ∧ (p.1 = d.env → p.2 ∉ [JSStr.ofString "isInsideEventHandler",
      JSStr.ofString "restoreTarget", JSStr.ofString "restoreQueue"])) :
    WP eng answer (n + 2) h (callImpl eng (.obj fo) t #[.obj F]) s fun v w h' =>
      v = rv ∧ s.fuel ≤ w.fuel + K + 60 ∧ Frame ((fpI d.env).union fpF) s w ∧
      BindIs w d.env (JSStr.ofString "isInsideEventHandler") (.bool false) ∧
      ∃ w1, R w1 h' ∧ Frame (fpJ d.env s.envs.size) w1 w := by
  apply wp_callGen BUGen.fn2_eq (by decide) hlt hk (by omega) hcls hmode
    (by rw [hcode]; rfl) (by rw [hcode]; rfl) (simple d hcode) (by rw [hcode]; rfl) (by rw [hcode]; rfl)
  have hpn : d.code.info.fdi.paramNames = #[JSStr.ofString "fn", JSStr.ofString "a", JSStr.ofString "b"] := by
    rw [hcode]; rfl
  have hv : d.code.info.fdi.varNames = #[JSStr.ofString "JSCompiler_inline_result"] := by rw [hcode]; rfl
  have hl : FDI.lexDecls d = #[] := by simp [FDI.lexDecls, hcode, BUGen.fn2_func, Func.info]
  have ha : d.code.isAsync = false := by rw [hcode]; rfl
  have e1 : d.env ≠ s.envs.size := Nat.ne_of_lt hG
  have e1' : s.envs.size ≠ d.env := Ne.symm e1
  have e4 : d.env < s.envs.size + 1 := Nat.lt_succ_of_lt hG
  obtain ⟨dF, hFk⟩ := hFc
  clear hcode
  simp only [BUGen.fn2]
  js_until [] [e1, e1', e4, hG, hGe, hGI, hGIv, hGIm, hGT, hGTv, hGQ, hGQv, hFo, hpn, hv, hl, ha, FDI.fdiCtx, Sem.inner]
  refine ⟨by js_norm [CallableC, hFo, hFk], ?_⟩
  refine wp_mono (hF _ _ hHI ?fr ?fu ?bi) ?_
  case fu => simp; omega
  case fr => unfold fpI; frame_go' [hG, hGe, e1, e1']
  case bi => exact BindIs.setEnv_assign (bm := bG) (o := oG) (by simp; omega) (by first | rfl | (simp only [js_simp, e1', e1, e4, false_and, ↓reduceIte]) | simp [js_simp, e1', e1, e4]) (by simp [declLike_withBindings', hGe]) hGI hGIm
  rintro v1 w1 h1 ⟨rfl, hF1, hfu1, hR1⟩
  have hfw1 : 20 ≤ w1.fuel := by simp at hfu1; omega
  have hGd1 : d.env < w1.envs.size := Nat.lt_of_lt_of_le (by simp; omega) hF1.envs_le
  have hS1 : s.envs.size < w1.envs.size := Nat.lt_of_lt_of_le (by simp) hF1.envs_le
  have hE1 := envEntry_frame hF1 (e := s.envs.size) (by simp)
    (List.all_eq_true.mpr fun p hp => by have := (hfpF p hp).1; simp; exact Nat.ne_of_lt this)
  obtain ⟨bw1, hd1, hbw1⟩ := declLike_frame hF1 (e := d.env) (by simp; omega) (by
    simp only [js_simp, e1', e1, e4, false_and, ↓reduceIte, declLike_withBindings', hGe]
    first | rfl | simp [hGe])
  have b1 := hbw1 (JSStr.ofString "isInsideEventHandler") (fun hm => (hfpF _ hm).2 rfl (by simp))
  have b2 := hbw1 (JSStr.ofString "restoreTarget") (fun hm => (hfpF _ hm).2 rfl (by simp))
  have b3 := hbw1 (JSStr.ofString "restoreQueue") (fun hm => (hfpF _ hm).2 rfl (by simp))
  js_until [] [hfw1, hGd1, hS1, hE1, hd1, b1, b2, b3, hGI, hGIv, hGIm, hGT, hGTv, hGQ, hGQv, Std.HashMap.getElem?_modify, hpn, hv, hl, ha, FDI.fdiCtx, Sem.inner]
  have hb1 : bw1[JSStr.ofString "isInsideEventHandler"]? = some { value := some (.bool true), mutable := bdI.mutable, strict := bdI.strict, deletable := bdI.deletable } := by
    rw [b1]; simp [Std.HashMap.getElem?_modify, hGI]
  have hent : ∀ E, (w1.setEnv s.envs.size E).envEntry d.env = w1.envEntry d.env := fun E => by
    rw [setEnv_envEntry_ne _ _ _ _ e1']
  refine ⟨by simp at hfu1 ⊢; omega, ?fr2, ?bi2, w1, hR1, ?fw⟩
  case bi2 =>
    rw [ReactFacts.bindIs_restore]
    exact BindIs.setEnv_assign (by simp; omega) (hent _) hd1 hb1 hGIm
  case fr2 =>
    refine frame_restore ?_ s
    refine frame_setEnv_with_in ?_ hG (hent _) (by simp [hd1]) (by simp [fpI, Footprint.union]) _
    refine frame_setEnv_new ?_ (Nat.le_refl _) _
    refine frame_trans (fp1 := fpI d.env) ?_ hF1
    unfold fpI; frame_go' [hG, hGe, e1, e1']
  case fw =>
    refine frame_restore ?_ s
    refine frame_setEnv_with_in ?_ hGd1 (hent _) (by simp [hd1]) (by simp [fpJ]) _
    refine frame_setEnv_func_in (frame_refl _ _) hS1 ?_ (by simp [fpJ]) _
    rw [hE1]
    js_norm [e1, e1', e4, hG, hpn, hv, hl, ha, FDI.fdiCtx, Sem.inner]

end

end ReactBatched

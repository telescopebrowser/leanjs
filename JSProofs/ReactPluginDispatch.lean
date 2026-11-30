import JSProofs.DEPGen
import JSProofs.Loops6
import JSProofs.ReactBlockingEvent

/-!
# React's `dispatchEventForPluginEventSystem`, the outer part (zippy docs/react-proofs.md)

```js
function dispatchEventForPluginEventSystem(domEventName, eventSystemFlags, nativeEvent, targetInst$jscomp$0,
    targetContainer) {
  var ancestorInst = targetInst$jscomp$0;
  if (0 === (eventSystemFlags & 1) && 0 === (eventSystemFlags & 2) && null !== targetInst$jscomp$0)
    a: for (;;) {
      if (null === targetInst$jscomp$0) return;
      var nodeTag = targetInst$jscomp$0.tag;
      if (3 === nodeTag || 4 === nodeTag) {
        var container = targetInst$jscomp$0.stateNode.containerInfo;
        if (container === targetContainer) break;
        …
      }
      targetInst$jscomp$0 = targetInst$jscomp$0.return;
    }
  batchedUpdates$1(function () { … });
}
```
For the button's fiber `X` (tag 5), its return the counter's `C` (tag 0), then the host root `Rt` (tag 3) whose
container is the event's: the loop climbs to the root and stops; `ancestorInst` stays `X`. Then `batchedUpdates$1`
with the closure over this call's record (a contract here, told the closure's code and record).
-/

open ES ES.M HostRuns Logic
open Std (HashMap)
open ReactFacts (BindIs)

namespace ReactPluginDispatch

section
variable {eng : Engine} {σ : Type} {answer : HostAnswer σ}

theorem simple (d : FuncData) (hc : d.code = DEPGen.dispatchEventForPluginEventSystem_func) : FDI.Simple d := by
  constructor <;> rw [hc] <;> try rfl
  simp [DEPGen.dispatchEventForPluginEventSystem_func, Func.params, Func.info]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem dep_spec {n : Nat} {h : σ} {fo : ObjId} {d : FuncData} {t : Value} {s : State}
    {bG : HashMap JSStr Binding} {oG : Option EnvId} {bdB : Binding}
    {fB X C Rt SN Ctn : ObjId} {ne : Value} {fl : F64} {K : Nat} {fp : Footprint} {R : State → σ → Prop}
    {HI : σ → Prop}
    {xw xe xc yw ye yc cw ce cc dw de dc rw re rc qw qe qc pw pe pc : Bool}
    (hlt : fo < s.heap.size) (hk : (s.objEntry fo).kind = .func d) (hf : K + 200 ≤ s.fuel)
    (hcode : d.code = DEPGen.dispatchEventForPluginEventSystem_func) (hcls : d.isClassCtor = false)
    (hmode : d.thisMode = .strict)
    (hfl : fl = F64.fin false 0 (-1074) ∨ fl = F64.fin false 4503599627370496 (-50))
    (hG : d.env < s.envs.size) (hGe : Scope.declLike? (s.envEntry d.env) = some (bG, oG))
    (hGB : bG[JSStr.ofString "batchedUpdates$1"]? = some bdB) (hGBv : bdB.value = some (.obj fB))
    (hBo : fB < s.heap.size) (hBc : ∃ dd, (s.objEntry fB).kind = .func dd)
    (hX : X < s.heap.size) (hXk : (s.objEntry X).kind.isPlain = true)
    (hXt : (s.objEntry X).props.get? (.str "tag") = some (.data (.num (F64.fin false 5629499534213120 (-50))) xw xe xc))
    (hXr : (s.objEntry X).props.get? (.str "return") = some (.data (.obj C) yw ye yc))
    (hC : C < s.heap.size) (hCk : (s.objEntry C).kind.isPlain = true)
    (hCt : (s.objEntry C).props.get? (.str "tag") = some (.data (.num (F64.fin false 0 (-1074))) cw ce cc))
    (hCr : (s.objEntry C).props.get? (.str "return") = some (.data (.obj Rt) dw de dc))
    (hRt : Rt < s.heap.size) (hRtk : (s.objEntry Rt).kind.isPlain = true)
    (hRtt : (s.objEntry Rt).props.get? (.str "tag") =
      some (.data (.num (F64.fin false 6755399441055744 (-51))) rw re rc))
    (hRts : (s.objEntry Rt).props.get? (.str "stateNode") = some (.data (.obj SN) qw qe qc))
    (hSN : SN < s.heap.size) (hSNk : (s.objEntry SN).kind.isPlain = true)
    (hSNc : (s.objEntry SN).props.get? (.str "containerInfo") = some (.data (.obj Ctn) pw pe pc))
    (hFP : (s.realms[d.realm]!.intrinsics["%Function.prototype%"]?).isSome = true)
    (hHI : HI h)
    (hBU : ∀ w h1 F dF, HI h1 → Frame {} s w → K ≤ w.fuel → F < w.heap.size → (w.objEntry F).kind = .func dF →
      dF.code = DEPGen.fn3_func → dF.env = s.envs.size →
      BindIs w s.envs.size (JSStr.ofString "ancestorInst") (.obj X) →
      BindIs w s.envs.size (JSStr.ofString "domEventName") (.str (JSStr.ofString "click")) →
      BindIs w s.envs.size (JSStr.ofString "eventSystemFlags") (.num fl) →
      BindIs w s.envs.size (JSStr.ofString "nativeEvent") ne →
      BindIs w s.envs.size (JSStr.ofString "targetContainer") (.obj Ctn) →
      (∃ bm, Scope.declLike? (w.envEntry s.envs.size) = some (bm, some d.env)) → s.envs.size < w.envs.size →
      WP eng answer n h1 (callImpl eng (.obj fB) .undefined #[.obj F]) w fun v w' h' =>
        Frame fp w w' ∧ w.fuel ≤ w'.fuel + K ∧ R w' h') :
    WP eng answer (n + 1) h (callImpl eng (.obj fo) t
      #[.str (JSStr.ofString "click"), .num fl, ne, .obj X, .obj Ctn]) s fun v w h' =>
      v = .undefined ∧ Frame fp s w ∧ s.fuel ≤ w.fuel + K + 200 ∧ ∃ w1, R w1 h' ∧ Frame {} w1 w := by
  apply wp_callGen DEPGen.dispatchEventForPluginEventSystem_eq (by decide) hlt hk (by omega) hcls hmode
    (by rw [hcode]; rfl) (by rw [hcode]; rfl) (simple d hcode) (by rw [hcode]; rfl) (by rw [hcode]; rfl)
  have hpn : d.code.info.fdi.paramNames = #[JSStr.ofString "domEventName", JSStr.ofString "eventSystemFlags",
      JSStr.ofString "nativeEvent", JSStr.ofString "targetInst$jscomp$0", JSStr.ofString "targetContainer"] := by
    rw [hcode]; rfl
  have hv : d.code.info.fdi.varNames = #[JSStr.ofString "ancestorInst", JSStr.ofString "nodeTag",
      JSStr.ofString "container", JSStr.ofString "grandTag"] := by rw [hcode]; rfl
  have hl : FDI.lexDecls d = #[] := by
    simp [FDI.lexDecls, hcode, DEPGen.dispatchEventForPluginEventSystem_func, Func.info]
  have ha : d.code.isAsync = false := by rw [hcode]; rfl
  have e1 : d.env ≠ s.envs.size := Nat.ne_of_lt hG
  have e1' : s.envs.size ≠ d.env := Ne.symm e1
  have e4 : d.env < s.envs.size + 1 := Nat.lt_succ_of_lt hG
  obtain ⟨dB, hBk⟩ := hBc
  have hBo2 : fB < s.heap.size + 2 := Nat.lt_of_lt_of_le hBo (Nat.le_add_right _ _)
  clear hcode
  simp only [DEPGen.dispatchEventForPluginEventSystem]
  rcases hfl with rfl | rfl
  all_goals
    repeat (first | (refine wp_labeled ?_) | (refine wp_forEver ?_) | (refine wp_trueTest ?_) | (rw [if_neg Bool.false_ne_true]) | (refine wp_funcExpr ⟨rfl, rfl, rfl, rfl, rfl⟩ (by first | (simp only [js_simp]; exact hFP) | (simp only [js_simp, State.curRealm, bodyState, entryState, State.setEnv, State.withFuel] at hFP ⊢; exact hFP) | (simp [State.curRealm, bodyState, entryState] at hFP ⊢; exact hFP)) ?_) | js_go | js_norm [beq_self_eq_true, e1, e1', e4, hG, hGe, hGB, hGBv, hBo, hBk, hX, hXk, hXt, hXr, hC, hCk, hCt, hCr, hRt, hRtk, hRtt, hRts, hSN, hSNk, hSNc, hpn, hv, hl, ha, FDI.fdiCtx, Sem.inner] | js_split)
  all_goals
    refine ⟨by js_norm [CallableC, closState_objEntry_lt, hBo, hBk, hBo2], ?_⟩
    refine wp_mono (hBU _ _ _ _ hHI ?fr (by simp only [js_simp]; omega) (by first | (simp only [js_simp]; done) | (simp only [js_simp]; omega)) (closState_kind _ _ _ _) rfl rfl ?b1 ?b2 ?b3 ?b4 ?b5 ?bo (by simp [js_simp])) ?post
    case fr =>
      refine frame_extend (fp2 := {}) ?_ (frame_closState _ _ _ _) rfl rfl (fun _ => rfl)
      frame_go' [e1, e1', e4, hG]
    case b1 => simp (config := {decide := true}) [BindIs, js_simp, Std.HashMap.getElem?_modify, Std.HashMap.getElem?_insert, Std.HashMap.getElem_modify, Std.HashMap.getElem_insert]
    case b2 => simp (config := {decide := true}) [BindIs, js_simp, Std.HashMap.getElem?_modify, Std.HashMap.getElem?_insert, Std.HashMap.getElem_modify, Std.HashMap.getElem_insert]
    case b3 => simp (config := {decide := true}) [BindIs, js_simp, Std.HashMap.getElem?_modify, Std.HashMap.getElem?_insert, Std.HashMap.getElem_modify, Std.HashMap.getElem_insert]
    case b4 => simp (config := {decide := true}) [BindIs, js_simp, Std.HashMap.getElem?_modify, Std.HashMap.getElem?_insert, Std.HashMap.getElem_modify, Std.HashMap.getElem_insert]
    case b5 => simp (config := {decide := true}) [BindIs, js_simp, Std.HashMap.getElem?_modify, Std.HashMap.getElem?_insert, Std.HashMap.getElem_modify, Std.HashMap.getElem_insert]
    case bo => exact ⟨_, by first | rfl | (simp only [js_simp]; done) | (simp only [js_simp]; rfl) | (simp only [js_simp, Option.some.injEq, Prod.mk.injEq]; exact ⟨rfl, trivial⟩)⟩
    case post =>
      rintro v2 w2 h2 ⟨hF2, hfu2, hR2⟩
      js [FDI.fdiCtx, Sem.inner]
      refine ⟨frame_restore (frame_mono (frame_trans (fp1 := {}) ?_ hF2) ?_ ?_ ?_) s,
        by simp only [js_simp] at hfu2 ⊢; omega, w2, hR2, frame_restore (frame_refl _ _) s⟩
      · refine frame_extend (fp2 := {}) ?_ (frame_closState _ _ _ _) rfl rfl (fun _ => rfl)
        frame_go' [e1, e1', e4, hG]
      · intro p hp; simpa [Footprint.union] using hp
      · intro p hp; simpa [Footprint.union] using hp
      · intro hj; simp [Footprint.union, hj]

end

end ReactPluginDispatch

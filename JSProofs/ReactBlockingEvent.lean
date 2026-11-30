import JSProofs.FIBEGen
import JSProofs.ReactBlockingTarget
import JSProofs.GETGen
import JSProofs.ReactHostContainer

/-!
# React's `findInstanceBlockingEvent` (zippy docs/react-proofs.md)

```js
function findInstanceBlockingEvent(nativeEvent) {
  nativeEvent = getEventTarget(nativeEvent);
  return findInstanceBlockingTarget(nativeEvent);
}
```
The event's target node (`getEventTarget`, a contract: host reads), then `findInstanceBlockingTarget` on it
(`ReactBlockingTarget.fibt_spec`, a contract here); its result is the function's.
-/

open ES ES.M HostRuns Logic
open Std (HashMap)

namespace ReactBlockingEvent

section
variable {eng : Engine} {σ : Type} {answer : HostAnswer σ}

theorem simple (d : FuncData) (hc : d.code = FIBEGen.findInstanceBlockingEvent_func) : FDI.Simple d := by
  constructor <;> rw [hc] <;> try rfl
  simp [FIBEGen.findInstanceBlockingEvent_func, Func.params, Func.info]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
/-- **`findInstanceBlockingEvent(ne)`**: the target `B` from `getEventTarget` (contract `hT`: nothing written, its
own fact `Q` on the host), then `findInstanceBlockingTarget(B)` (contract `hB`, footprint `fp`, post `R`). -/
theorem fibe_spec {n : Nat} {h : σ} {fo : ObjId} {d : FuncData} {t : Value} {s : State}
    {bG : HashMap JSStr Binding} {oG : Option EnvId} {bdT bdB : Binding}
    {fT fB B : ObjId} {ne rv : Value} {K : Nat} {fp : Footprint}
    {Q : σ → Prop} {R : State → σ → Prop} {HI : σ → Prop}
    (hlt : fo < s.heap.size) (hk : (s.objEntry fo).kind = .func d) (hf : 2 * K + 20 ≤ s.fuel)
    (hcode : d.code = FIBEGen.findInstanceBlockingEvent_func) (hcls : d.isClassCtor = false)
    (hmode : d.thisMode = .strict)
    (hG : d.env < s.envs.size) (hGe : Scope.declLike? (s.envEntry d.env) = some (bG, oG))
    (hGT : bG[JSStr.ofString "getEventTarget"]? = some bdT) (hGTv : bdT.value = some (.obj fT))
    (hGB : bG[JSStr.ofString "findInstanceBlockingTarget"]? = some bdB) (hGBv : bdB.value = some (.obj fB))
    (hTo : fT < s.heap.size) (hTc : ∃ dd, (s.objEntry fT).kind = .func dd)
    (hBo : fB < s.heap.size) (hBc : ∃ dd, (s.objEntry fB).kind = .func dd)
    (hHI : HI h)
    (hT : ∀ w h1, HI h1 → Frame {} s w → K ≤ w.fuel →
      WP eng answer n h1 (callImpl eng (.obj fT) .undefined #[ne]) w fun v w' h' =>
        v = .obj B ∧ Frame {} w w' ∧ w.fuel ≤ w'.fuel + K ∧ Q h')
    (hB : ∀ w h1, Frame {} s w → Q h1 → K ≤ w.fuel →
      WP eng answer n h1 (callImpl eng (.obj fB) .undefined #[.obj B]) w fun v w' h' =>
        v = rv ∧ Frame fp w w' ∧ w.fuel ≤ w'.fuel + K ∧ R w' h') :
    WP eng answer (n + 1) h (callImpl eng (.obj fo) t #[ne]) s fun v w h' =>
      v = rv ∧ Frame fp s w ∧ s.fuel ≤ w.fuel + 2 * K + 20 ∧ ∃ w1, R w1 h' ∧ Frame {} w1 w := by
  apply wp_callGen FIBEGen.findInstanceBlockingEvent_eq (by decide) hlt hk (by omega) hcls hmode
    (by rw [hcode]; rfl) (by rw [hcode]; rfl) (simple d hcode) (by rw [hcode]; rfl) (by rw [hcode]; rfl)
  have hpn : d.code.info.fdi.paramNames = #[JSStr.ofString "nativeEvent"] := by rw [hcode]; rfl
  have hv : d.code.info.fdi.varNames = #[] := by rw [hcode]; rfl
  have hl : FDI.lexDecls d = #[] := by simp [FDI.lexDecls, hcode, FIBEGen.findInstanceBlockingEvent_func, Func.info]
  have ha : d.code.isAsync = false := by rw [hcode]; rfl
  have e1 : d.env ≠ s.envs.size := Nat.ne_of_lt hG
  have e1' : s.envs.size ≠ d.env := Ne.symm e1
  have e4 : d.env < s.envs.size + 1 := Nat.lt_succ_of_lt hG
  obtain ⟨dT, hTk⟩ := hTc
  obtain ⟨dB, hBk⟩ := hBc
  clear hcode
  simp only [FIBEGen.findInstanceBlockingEvent]
  js_until [] [e1, e1', e4, hG, hGe, hGT, hGTv, hTo, hpn, hv, hl, ha, FDI.fdiCtx, Sem.inner]
  refine ⟨by js_norm [CallableC, hTo, hTk], ?_⟩
  refine wp_mono (hT _ _ hHI (frame_bodyState (frame_refl _ _) _ _ _ _) (by simp; omega)) ?_
  rintro v1 w1 h1 ⟨rfl, hF1, hfu1, hQ1⟩
  have hfw1 : K + 10 ≤ w1.fuel := by simp at hfu1; omega
  have hS1 : s.envs.size < w1.envs.size := Nat.lt_of_lt_of_le (by simp) hF1.envs_le
  have hGd1 : d.env < w1.envs.size := Nat.lt_trans hG hS1
  have hE1 := envEntry_frame0 hF1 (e := s.envs.size) (by simp)
  have hD1 := envEntry_frame0 hF1 (e := d.env) (by simp; omega)
  have hB1 : fB < w1.heap.size := Nat.lt_of_lt_of_le (by simpa using hBo) hF1.heap_le
  have hBo1 := objEntry_frame0 hF1 (o := fB) (by simpa using hBo)
  simp only [js_simp] at hD1 hE1 hBo1
  js_until [] [hfw1, hS1, hGd1, hE1, hD1, hB1, hBo1, e1, e1', hGe, hGB, hGBv, hBo, hBk, hpn, hv, hl, ha, FDI.fdiCtx, Sem.inner]
  refine ⟨by js_norm [CallableC, hB1, hBo1, hBk], ?_⟩
  refine wp_mono (hB _ _ ?fr hQ1 (by simp at hfu1 ⊢; omega)) ?_
  case fr =>
    refine frame_setEnv_new ?_ (Nat.le_refl _) _
    exact frame_extend (frame_bodyState (frame_refl _ _) _ _ _ _) hF1 rfl rfl (fun _ => rfl)
  rintro v2 w2 h2 ⟨rfl, hF2, hfu2, hR2⟩
  js [FDI.fdiCtx, Sem.inner]
  refine ⟨frame_restore (frame_mono (frame_trans (fp1 := {}) ?a hF2) ?b ?c ?d) s, by simp at hfu1 hfu2 ⊢; omega,
    w2, hR2, frame_restore (frame_refl _ _) s⟩
  case a =>
    refine frame_setEnv_new ?_ (Nat.le_refl _) _
    exact frame_extend (frame_bodyState (frame_refl _ _) _ _ _ _) hF1 rfl rfl (fun _ => rfl)
  case b => intro p hp; simpa [Footprint.union] using hp
  case c => intro p hp; simpa [Footprint.union] using hp
  case d => intro hj; simp [Footprint.union, hj]

theorem simpleT (d : FuncData) (hc : d.code = GETGen.getEventTarget_func) : FDI.Simple d := by
  constructor <;> rw [hc] <;> try rfl
  simp [GETGen.getEventTarget_func, Func.params, Func.info]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
/-- **`getEventTarget(e)`** for a click on an element `B`: `e.target` is `B` (not a text node: `nodeType` 1, and no
`correspondingUseElement`); three DOM reads (`ReactHostContainer.DomRead2`: a getter, or a wrapper's [[Get]]),
nothing written. -/
theorem get_spec {n : Nat} {h : σ} {HI : σ → Prop} {fo : ObjId} {d : FuncData} {t : Value} {s : State}
    {E B : ObjId}
    (hlt : fo < s.heap.size) (hk : (s.objEntry fo).kind = .func d) (hf : 30 ≤ s.fuel)
    (hcode : d.code = GETGen.getEventTarget_func) (hcls : d.isClassCtor = false) (hmode : d.thisMode = .strict)
    (hTg : ReactHostContainer.DomRead2 eng answer HI n s {} E "target" (.obj B))
    (hCU : ReactHostContainer.DomRead2 eng answer HI n s {} B "correspondingUseElement" .undefined)
    (hNT : ReactHostContainer.DomRead2 eng answer HI n s {} B "nodeType"
      (.num (F64.fin false 4503599627370496 (-52)))) (hHI : HI h) :
    WP eng answer (n + 1) h (callImpl eng (.obj fo) t #[.obj E]) s fun v w h' =>
      v = .obj B ∧ Frame {} s w ∧ s.fuel ≤ w.fuel + 30 ∧ HI h' := by
  apply wp_callGen GETGen.getEventTarget_eq (by decide) hlt hk (by omega) hcls hmode
    (by rw [hcode]; rfl) (by rw [hcode]; rfl) (simpleT d hcode) (by rw [hcode]; rfl) (by rw [hcode]; rfl)
  have hpn : d.code.info.fdi.paramNames = #[JSStr.ofString "nativeEvent"] := by rw [hcode]; rfl
  have hv : d.code.info.fdi.varNames = #[] := by rw [hcode]; rfl
  have hl : FDI.lexDecls d = #[] := by simp [FDI.lexDecls, hcode, GETGen.getEventTarget_func, Func.info]
  have ha : d.code.isAsync = false := by rw [hcode]; rfl
  clear hcode
  simp only [GETGen.getEventTarget]
  js_until ["target", "correspondingUseElement", "nodeType"] [hpn, hv, hl, ha, FDI.fdiCtx, Sem.inner]
  refine wp_getMemberAcc ?_
  js_until [] [hpn, hv, hl, ha, FDI.fdiCtx, Sem.inner]
  refine getsAcc_mono (hTg _ _ ?fr1 hHI ?fu1) ?k1
  case fr1 => frame_go' []
  case fu1 => (try simp only [js_simp]); omega
  case k1 =>
  intro v1 w1 h1 ⟨hv1, hh1, f1, hw1, hf1⟩
  subst hv1 hw1 hh1
  try simp only [js_simp] at hf1
  js_until ["target", "correspondingUseElement", "nodeType"] [hpn, hv, hl, ha, FDI.fdiCtx, Sem.inner]
  refine wp_getMemberAcc ?_
  js_until [] [hpn, hv, hl, ha, FDI.fdiCtx, Sem.inner]
  refine getsAcc_mono (hCU _ _ ?fr2 hHI ?fu2) ?k2
  case fr2 => frame_go' []
  case fu2 => (try simp only [js_simp]); omega
  case k2 =>
  intro v2 w2 h2 ⟨hv2, hh2, f2, hw2, hf2⟩
  subst hv2 hw2 hh2
  try simp only [js_simp] at hf2
  js_until ["target", "correspondingUseElement", "nodeType"] [hpn, hv, hl, ha, FDI.fdiCtx, Sem.inner]
  refine wp_getMemberAcc ?_
  js_until [] [hpn, hv, hl, ha, FDI.fdiCtx, Sem.inner]
  refine getsAcc_mono (hNT _ _ ?fr3 hHI ?fu3) ?k3
  case fr3 => frame_go' []
  case fu3 => (try simp only [js_simp]); omega
  case k3 =>
  intro v3 w3 h3 ⟨hv3, hh3, f3, hw3, hf3⟩
  subst hv3 hw3 hh3
  try simp only [js_simp] at hf3
  js [hpn, hv, hl, ha, FDI.fdiCtx, Sem.inner]
  all_goals (try apply And.intro)
  all_goals (try apply And.intro)
  all_goals (try apply And.intro)
  all_goals first | rfl | assumption | omega | (simp only [js_simp] at *; omega) | frame_go' []

end

end ReactBlockingEvent

import JSProofs.DEVGen
import JSProofs.ReactDispatchDiscrete

/-!
# React's `dispatchEvent` for a click (zippy docs/react-proofs.md)

```js
function dispatchEvent(domEventName, eventSystemFlags, targetContainer, nativeEvent) {
  if (_enabled) {
    var blockedOn = findInstanceBlockingEvent(nativeEvent);
    if (null === blockedOn)
      dispatchEventForPluginEventSystem(domEventName, eventSystemFlags, nativeEvent, return_targetInst,
        targetContainer), clearIfContinuousEvent(domEventName, nativeEvent);
    else …   // (an event blocked on a dehydrated root: none in a client-rendered page)
  }
}
```
Events enabled and nothing blocking (`findInstanceBlockingEvent` returns null, leaving the target's fiber in
`return_targetInst`): the plugin event system gets the event, then `clearIfContinuousEvent` (a click is not continuous:
nothing). The three callees are hypotheses here.
-/

open ES ES.M HostRuns Logic
open Std (HashMap)
open ReactFacts (BindIs PropIs)

namespace ReactDispatchEvent

/-- What `findInstanceBlockingEvent` writes. -/
def fpB (g : EnvId) : Footprint := ⟨[(g, JSStr.ofString "return_targetInst")], [], false⟩

@[simp] theorem fpB_jobs (g : EnvId) : (fpB g).jobs = false := rfl
@[simp] theorem fpB_props (g : EnvId) : (fpB g).props = [] := rfl

section
variable {eng : Engine} {σ : Type} {answer : HostAnswer σ}

theorem simple (d : FuncData) (hc : d.code = DEVGen.dispatchEvent_func) : FDI.Simple d := by
  constructor <;> rw [hc] <;> try rfl
  simp [DEVGen.dispatchEvent_func, Func.params, Func.info]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
theorem dev_spec {n : Nat} {h : σ} {fo : ObjId} {d : FuncData} {t : Value} {s : State}
    {bG : HashMap JSStr Binding} {oG : Option EnvId} {bdN bdB bdP bdC : Binding}
    {fB fP fC : ObjId} {dn fl ct ne tI : Value} {K : Nat} {fpP : Footprint} {P : State → σ → Prop}
    {HI : σ → Prop}
    (hlt : fo < s.heap.size) (hk : (s.objEntry fo).kind = .func d) (hf : 3 * K + 100 ≤ s.fuel)
    (hcode : d.code = DEVGen.dispatchEvent_func) (hcls : d.isClassCtor = false) (hmode : d.thisMode = .strict)
    (hG : d.env < s.envs.size) (hGe : Scope.declLike? (s.envEntry d.env) = some (bG, oG))
    (hGN : bG[JSStr.ofString "_enabled"]? = some bdN) (hGNv : bdN.value = some (.bool true))
    (hGB : bG[JSStr.ofString "findInstanceBlockingEvent"]? = some bdB) (hGBv : bdB.value = some (.obj fB))
    (hGP : bG[JSStr.ofString "dispatchEventForPluginEventSystem"]? = some bdP) (hGPv : bdP.value = some (.obj fP))
    (hGC : bG[JSStr.ofString "clearIfContinuousEvent"]? = some bdC) (hGCv : bdC.value = some (.obj fC))
    (hBo : fB < s.heap.size) (hBc : ∃ dd, (s.objEntry fB).kind = .func dd)
    (hPo : fP < s.heap.size) (hPc : ∃ dd, (s.objEntry fP).kind = .func dd)
    (hCo : fC < s.heap.size) (hCc : ∃ dd, (s.objEntry fC).kind = .func dd)
    -- (`findInstanceBlockingEvent(nativeEvent)`: nothing blocks; the target's fiber left in `return_targetInst`)
    (hHI : HI h)
    (hB : ∀ w h1, HI h1 → Frame {} s w → K ≤ w.fuel →
      WP eng answer (n + 1) h1 (callImpl eng (.obj fB) .undefined #[ne]) w fun v w' h' =>
        v = .null ∧ Frame (fpB d.env) w w' ∧ w.fuel ≤ w'.fuel + K ∧ BindIs w' d.env (JSStr.ofString "return_targetInst") tI ∧
          HI h')
    -- (`dispatchEventForPluginEventSystem(…, return_targetInst, targetContainer)`)
    (hP : ∀ w h1, HI h1 → Frame (fpB d.env) s w → K ≤ w.fuel →
      WP eng answer (n + 1) h1 (callImpl eng (.obj fP) .undefined #[dn, fl, ne, tI, ct]) w fun v w' h' =>
        Frame fpP w w' ∧ w.fuel ≤ w'.fuel + K ∧ P w' h')
    (hfpP : ∀ p ∈ fpP.binds, p.1 < s.envs.size ∧ (p.1 = d.env → p.2 ∉ [JSStr.ofString "clearIfContinuousEvent",
      JSStr.ofString "return_targetInst"]))
    (hfpPp : ∀ p ∈ fpP.props, p.1 ≠ fC)
    -- (`clearIfContinuousEvent(domEventName, nativeEvent)`: a click is not continuous)
    (hC : ∀ w h1, Frame ((fpB d.env).union fpP) s w → K ≤ w.fuel →
      WP eng answer (n + 1) h1 (callImpl eng (.obj fC) .undefined #[dn, ne]) w fun v w' h' =>
        Frame {} w w' ∧ w.fuel ≤ w'.fuel + K ∧ h' = h1) :
    WP eng answer (n + 2) h (callImpl eng (.obj fo) t #[dn, fl, ct, ne]) s fun v w h' =>
      v = .undefined ∧ s.fuel ≤ w.fuel + 3 * K + 100 ∧ Frame ((fpB d.env).union fpP) s w ∧
      BindIs w d.env (JSStr.ofString "return_targetInst") tI ∧
      ∃ w1, P w1 h' ∧ Frame {} w1 w := by
  apply wp_callGen DEVGen.dispatchEvent_eq (by decide) hlt hk (by omega) hcls hmode
    (by rw [hcode]; rfl) (by rw [hcode]; rfl) (simple d hcode) (by rw [hcode]; rfl) (by rw [hcode]; rfl)
  have hpn : d.code.info.fdi.paramNames = #[JSStr.ofString "domEventName", JSStr.ofString "eventSystemFlags",
    JSStr.ofString "targetContainer", JSStr.ofString "nativeEvent"] := by rw [hcode]; rfl
  have hv : d.code.info.fdi.varNames = #[JSStr.ofString "blockedOn", JSStr.ofString "fiber", JSStr.ofString "lanes",
    JSStr.ofString "root", JSStr.ofString "lane"] := by rw [hcode]; rfl
  have hl : FDI.lexDecls d = #[] := by simp [FDI.lexDecls, hcode, DEVGen.dispatchEvent_func, Func.info]
  have ha : d.code.isAsync = false := by rw [hcode]; rfl
  have e1 : d.env ≠ s.envs.size := Nat.ne_of_lt hG
  have e1' : s.envs.size ≠ d.env := Ne.symm e1
  have e4 : d.env < s.envs.size + 1 := Nat.lt_succ_of_lt hG
  obtain ⟨dB, hBk⟩ := hBc
  obtain ⟨dP, hPk⟩ := hPc
  obtain ⟨dC, hCk⟩ := hCc
  clear hcode
  simp only [DEVGen.dispatchEvent]
  js_until [] [e1, e1', e4, hG, hGe, hGN, hGNv, hGB, hGBv, hBo, hpn, hv, hl, ha, FDI.fdiCtx, Sem.inner]
  -- (`findInstanceBlockingEvent(nativeEvent)`)
  refine ⟨by js_norm [CallableC, hBo, hBk], ?_⟩
  refine wp_mono (hB _ _ hHI ?fr1 ?fu1) ?_
  case fu1 => simp; omega
  case fr1 => frame_go' []
  rintro v1 w1 h1 ⟨rfl, hF1, hfu1, hT1, hHI1⟩
  have hfw1 : 2 * K + 50 ≤ w1.fuel := by simp at hfu1; omega
  have hS1 : s.envs.size < w1.envs.size := Nat.lt_of_lt_of_le (by simp) hF1.envs_le
  have hGd1 : d.env < w1.envs.size := Nat.lt_trans hG hS1
  have hE1 := envEntry_frame hF1 (e := s.envs.size) (by simp) (by simp [fpB, e1])
  obtain ⟨bw1, hd1, hbw1⟩ := declLike_frame hF1 (e := d.env) (by simp; omega) (by
    simp only [js_simp, e1', e1, false_and, if_false]
    first | exact hGe | simp [hGe])
  have bP := hbw1 (JSStr.ofString "dispatchEventForPluginEventSystem") (by simp [fpB])
  have bC := hbw1 (JSStr.ofString "clearIfContinuousEvent") (by simp [fpB])
  have hT1' := hT1
  obtain ⟨bm, o, bdR, hdR, hbR, hvR, -⟩ := hT1
  have ebR : bm = bw1 := by rw [hd1] at hdR; simp only [Option.some.injEq, Prod.mk.injEq] at hdR; exact hdR.1.symm
  rw [ebR] at hbR
  have hP1 : fP < w1.heap.size := Nat.lt_of_lt_of_le (by simpa using hPo) hF1.heap_le
  have hPk1 : (w1.objEntry fP).kind = .func dP := by rw [kind_frame hF1 (by simpa using hPo)]; simpa using hPk
  have hC1 : fC < w1.heap.size := Nat.lt_of_lt_of_le (by simpa using hCo) hF1.heap_le
  have hCk1 : (w1.objEntry fC).kind = .func dC := by rw [kind_frame hF1 (by simpa using hCo)]; simpa using hCk
  js_until [] [hfw1, hS1, hGd1, hE1, hd1, bP, bC, hGP, hGPv, hGC, hGCv, hbR, hvR, hP1, hPk1, hpn, hv, hl, ha,
    FDI.fdiCtx, Sem.inner]
  -- (`dispatchEventForPluginEventSystem(…)`)
  refine ⟨by js_norm [CallableC, hP1, hPk1], ?_⟩
  refine wp_mono (hP _ _ hHI1 ?fr2 ?fu2) ?_
  case fu2 => simp; omega
  case fr2 => unfold fpB; frame_go' [fpB]
  rintro v2 w2 h2 ⟨hF2, hfu2, hP2⟩
  have hfw2 : K + 20 ≤ w2.fuel := by simp at hfu2 hfu1; omega
  have hS2 : s.envs.size < w2.envs.size := Nat.lt_of_lt_of_le (by simp; omega) hF2.envs_le
  have hGd2 : d.env < w2.envs.size := Nat.lt_trans hG hS2
  have hE2 := envEntry_frame hF2 (e := s.envs.size) (by simp; omega)
    (List.all_eq_true.mpr fun p hp => by have := (hfpP p hp).1; simp; exact Nat.ne_of_lt this)
  obtain ⟨bw2, hd2, hbw2⟩ := declLike_frame hF2 (e := d.env) (by simp; omega) (by
    simp only [js_simp, e1', e1, false_and, if_false]; first | exact hd1 | simp [hd1])
  have bC2 := hbw2 (JSStr.ofString "clearIfContinuousEvent") (fun hm => (hfpP _ hm).2 rfl (by simp))
  have hC2 : fC < w2.heap.size := Nat.lt_of_lt_of_le (by simpa using hC1) hF2.heap_le
  have hCk2 : (w2.objEntry fC).kind = .func dC := by rw [kind_frame hF2 (by simpa using hC1)]; simpa using hCk1
  js_until [] [hfw2, hS2, hGd2, hE2, hd2, bC2, bC, hGC, hGCv, hC2, hCk2, hpn, hv, hl, ha, FDI.fdiCtx, Sem.inner]
  -- (`clearIfContinuousEvent(domEventName, nativeEvent)`)
  refine ⟨by js_norm [CallableC, hC2, hCk2], ?_⟩
  refine wp_mono (hC _ _ (frame_trans (fp1 := fpB d.env) ?preC hF2) (by first | omega | (simp; omega) | (simp at hfu2 ⊢; omega))) ?_
  case preC => unfold fpB; frame_go' [fpB]
  rintro v3 w3 h3 ⟨hF3, hfu3, rfl⟩
  js_until [] [FDI.fdiCtx, Sem.inner]
  refine ⟨by simp at hfu1 hfu2 hfu3 ⊢; omega, ?fr, ?bR, w2, hP2, frame_restore hF3 s⟩
  case bR =>
    rw [ReactFacts.bindIs_restore]
    exact BindIs.frame (BindIs.frame (BindIs.setEnv_other hT1' e1' _) hF2 (by simp; omega) (fun hm => (hfpP _ hm).2 rfl (by simp))) hF3 hGd2 (by simp)
  refine frame_restore (frame_then_empty (frame_mono (frame_trans (fp1 := fpB d.env) ?pre hF2) ?mb ?mp ?mj) hF3) s
  case pre => unfold fpB; frame_go' [fpB]
  case mb => intro p hp; simpa [Footprint.union, fpB] using hp
  case mp => intro p hp; simpa [Footprint.union, fpB] using hp
  case mj => intro hj; simp_all [Footprint.union, fpB]

end

end ReactDispatchEvent

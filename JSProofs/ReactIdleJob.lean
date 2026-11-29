import JSProofs.ReactMicrotaskClick

/-!
# React's microtask with nothing pending (zippy docs/react-proofs.md)

The commit's `ensureRootIsScheduled` queues React's microtask callback again; it runs after the click's, when the root
has nothing pending (`pendingLanes` 0). `processRootScheduleInMicrotask` reads the time, the root's task gives no lanes
(`scheduleTaskForRootDuringMicrotask`: `getNextLanes` 0, the callback cleared), the root leaves the schedule
(`firstScheduledRoot`, `lastScheduledRoot` null), and `flushSyncWorkAcrossRoots_impl` finds no sync work. Every callee by
its theorem; left: the host's clock, as for the click's microtask.
-/

open ES ES.M HostRuns Logic
open Std (HashMap)

namespace ReactIdleJob


section
variable {eng : Engine} {σ : Type} {answer : HostAnswer σ} {HI : σ → Prop}

/-- What the job writes: the schedule's flags and ends, the root's link and callback. -/
def fpJob (g : EnvId) (R : ObjId) : Footprint :=
  ⟨[(g, "mightHavePendingSyncWork"), (g, "didScheduleMicrotask"), (g, "firstScheduledRoot"), (g, "lastScheduledRoot")],
    [(R, .str "next"), (R, .str "callbackNode"), (R, .str "callbackPriority")], false⟩

/-- What it leaves: no sync work, no root scheduled. -/
def Idle (w : State) (g : EnvId) (oG : Option EnvId) : Prop :=
  ∃ bm, Scope.declLike? (w.envEntry g) = some (bm, oG) ∧
    (bm[JSStr.ofString "mightHavePendingSyncWork"]?.bind (·.value)) = some (.bool false) ∧
    (bm[JSStr.ofString "firstScheduledRoot"]?.bind (·.value)) = some .null ∧
    (bm[JSStr.ofString "lastScheduledRoot"]?.bind (·.value)) = some .null

set_option maxHeartbeats 2000000 in
/-- `scheduleTaskForRootDuringMicrotask` with nothing pending, `getNextLanes` by `next_none`. -/
theorem schedTask_idle {n : Nat} {h : σ} {fo : ObjId} {d : FuncData} {t tm : Value} {s : State}
    {bG : HashMap JSStr Binding} {oG : Option EnvId}
    {bdW bdL bdG : Binding} {R A fG : ObjId} {dG : FuncData}
    {wl : Value} {cp : Value}
    {sw se sc pw pe pc xw xe xc lw le lc cw ce cc tw te tc ne nc qe qc : Bool}
    (hlt : fo < s.heap.size) (hk : (s.objEntry fo).kind = .func d) (hf : 100 ≤ s.fuel)
    (hcode : d.code = STRGen.scheduleTaskForRootDuringMicrotask_func) (hcls : d.isClassCtor = false)
    (hmode : d.thisMode = .strict)
    (hG : d.env < s.envs.size) (hGe : Scope.declLike? (s.envEntry d.env) = some (bG, oG))
    (hGW : bG[JSStr.ofString "workInProgressRoot"]? = some bdW) (hGWv : bdW.value = some .null)
    (hGL : bG[JSStr.ofString "workInProgressRootRenderLanes"]? = some bdL) (hGLv : bdL.value = some wl)
    (hGG : bG[JSStr.ofString "getNextLanes"]? = some bdG) (hGGv : bdG.value = some (.obj fG))
    (hGo : fG < s.heap.size) (hGk : (s.objEntry fG).kind = .func dG)
    (hGcode : dG.code = GNLGen.getNextLanes_func) (hGcls : dG.isClassCtor = false) (hGmode : dG.thisMode = .strict)
    (hR : R < s.heap.size) (hRk : (s.objEntry R).kind.isPlain = true) (hRG : R ≠ fG)
    (hRs : (s.objEntry R).props.get? (.str "suspendedLanes") = some (.data (.num (F64.fin false 0 (-1074))) sw se sc))
    (hRi : (s.objEntry R).props.get? (.str "pingedLanes") = some (.data (.num (F64.fin false 0 (-1074))) pw pe pc))
    (hRx : (s.objEntry R).props.get? (.str "expirationTimes") = some (.data (.obj A) xw xe xc))
    (hRp : (s.objEntry R).props.get? (.str "pendingLanes") = some (.data (.num (F64.fin false 0 (-1074))) lw le lc))
    (hRc : (s.objEntry R).props.get? (.str "cancelPendingCommit") = some (.data .null cw ce cc))
    (hRt : (s.objEntry R).props.get? (.str "timeoutHandle") =
      some (.data (.num (F64.fin false 4503599627370496 (-52)).neg) tw te tc))
    (hRn : (s.objEntry R).props.get? (.str "callbackNode") = some (.data .null true ne nc))
    (hRq : (s.objEntry R).props.get? (.str "callbackPriority") = some (.data cp true qe qc)) :
    WP eng answer (n + 1) h (callImpl eng (.obj fo) t #[.obj R, tm]) s fun v w h' =>
      v = .num (F64.fin false 0 (-1074)) ∧ Frame (ReactSchedTaskRoot.fpIdle R) s w ∧ s.fuel ≤ w.fuel + 60 ∧ h' = h ∧
      (w.objEntry R).props.get? (.str "callbackPriority") = some (.data (.num (F64.fin false 0 (-1074))) true qe qc) ∧
      (w.objEntry R).props.get? (.str "callbackNode") = some (.data .null true ne nc) :=
  ReactSchedTaskRoot.idle_spec hlt hk hf hcode hcls hmode hG hGe hGW hGWv hGL hGLv hGG hGGv hGo hGk hR hRk hRG
    hRs hRi hRx hRp hRc hRt hRn hRq (fun w h1 hF hfu =>
      wp_mono (ReactLanesPick.next_none (heap_frame hF hGo) (by rw [kind_frame hF hGo]; exact hGk) (by omega)
        hGcode hGcls hGmode (heap_frame hF hR) (by rw [kind_frame hF hR]; exact hRk)
        (by rw [props_frame hF hR (by simp [ReactSchedTaskRoot.fpIdle])]; exact hRp))
        fun _ _ _ ⟨hv, hF', hfu', hh⟩ => ⟨hv, hF', by omega, hh⟩)

set_option maxHeartbeats 4000000 in
/-- **`processRootScheduleInMicrotask()` with nothing pending**, every callee by its theorem (the clock left). -/
theorem processRoot_idle {m : Nat} {h : σ} {fo : ObjId} {d : FuncData} {t : Value} {s : State}
    {bG : HashMap JSStr Binding} {oG : Option EnvId}
    {bdM bdD bdC bdF bdS bdN bdT bdP0 bdL bdI bdW bdRL bdG : Binding}
    {R A fN fT fL fG : ObjId} {dN dT dL dG : FuncData} {wl : Value} {fl : Bool}
    {gS : EnvId} {bS : HashMap JSStr Binding} {oS : Option EnvId} {bdLP : Binding} {Pf PfP fPN : ObjId}
    {bPN : BuiltinData} {pfw pfe pfc : Bool} {tm : F64} {cp : Value}
    {re rc sw se sc pw pe pc xw xe xc lw le lc cw ce cc tw te tc ne nc qe qc : Bool}

    (hlt : fo < s.heap.size) (hk : (s.objEntry fo).kind = .func d)
    (hcode : d.code = PRSGen.processRootScheduleInMicrotask_func) (hcls : d.isClassCtor = false)
    (hmode : d.thisMode = .strict)
    (hG : d.env < s.envs.size) (hGe : Scope.declLike? (s.envEntry d.env) = some (bG, oG))
    (hGM : bG[JSStr.ofString "mightHavePendingSyncWork"]? = some bdM) (hGMm : bdM.mutable = true)
    (hGMv : bdM.value.isSome = true)
    (hGD : bG[JSStr.ofString "didScheduleMicrotask"]? = some bdD) (hGDm : bdD.mutable = true)
    (hGDv : bdD.value.isSome = true)
    (hGC : bG[JSStr.ofString "currentEventTransitionLane"]? = some bdC)
    (hGCv : bdC.value = some (.num (F64.fin false 0 (-1074))))
    (hGF : bG[JSStr.ofString "firstScheduledRoot"]? = some bdF) (hGFv : bdF.value = some (.obj R))
    (hGFm : bdF.mutable = true)
    (hGS : bG[JSStr.ofString "lastScheduledRoot"]? = some bdS) (hGSm : bdS.mutable = true)
    (hGSv : bdS.value.isSome = true)
    (hGN : bG[JSStr.ofString "now"]? = some bdN) (hGNv : bdN.value = some (.obj fN))
    (hGT : bG[JSStr.ofString "scheduleTaskForRootDuringMicrotask"]? = some bdT) (hGTv : bdT.value = some (.obj fT))
    (hGP0 : bG[JSStr.ofString "pendingEffectsStatus"]? = some bdP0)
    (hGP0v : bdP0.value = some (.num (F64.fin false 0 (-1074))))
    (hGL : bG[JSStr.ofString "flushSyncWorkAcrossRoots_impl"]? = some bdL) (hGLv : bdL.value = some (.obj fL))
    (hGI : bG[JSStr.ofString "isFlushingWork"]? = some bdI) (hGIv : bdI.value = some (.bool fl))
    (hGW : bG[JSStr.ofString "workInProgressRoot"]? = some bdW) (hGWv : bdW.value = some .null)
    (hGRL : bG[JSStr.ofString "workInProgressRootRenderLanes"]? = some bdRL) (hGRLv : bdRL.value = some wl)
    (hGG : bG[JSStr.ofString "getNextLanes"]? = some bdG) (hGGv : bdG.value = some (.obj fG))
    (hNo : fN < s.heap.size) (hNk : (s.objEntry fN).kind = .func dN) (hNcode : dN.code = NOWGen.fn0_func)
    (hNcls : dN.isClassCtor = false) (hNmode : dN.thisMode = .strict) (hNenv : dN.env = gS)
    (hTo : fT < s.heap.size) (hTk : (s.objEntry fT).kind = .func dT)
    (hTcode : dT.code = STRGen.scheduleTaskForRootDuringMicrotask_func) (hTcls : dT.isClassCtor = false)
    (hTmode : dT.thisMode = .strict) (hTenv : dT.env = d.env)
    (hLo : fL < s.heap.size) (hLk : (s.objEntry fL).kind = .func dL)
    (hLcode : dL.code = FSWGen.flushSyncWorkAcrossRoots_impl_func) (hLcls : dL.isClassCtor = false)
    (hLmode : dL.thisMode = .strict) (hLenv : dL.env = d.env)
    (hGo : fG < s.heap.size) (hGk : (s.objEntry fG).kind = .func dG)
    (hGcode : dG.code = GNLGen.getNextLanes_func) (hGcls : dG.isClassCtor = false) (hGmode : dG.thisMode = .strict)
    (hgS : gS < s.envs.size) (hgSg : gS ≠ d.env) (hSe : Scope.declLike? (s.envEntry gS) = some (bS, oS))
    (hSLP : bS[JSStr.ofString "localPerformance"]? = some bdLP) (hSLPv : bdLP.value = some (.obj Pf))
    (hPf : Pf < s.heap.size) (hPfk : (s.objEntry Pf).kind.isPlain = true)
    (hPfn0 : (s.objEntry Pf).props.get? (.str "now") = none) (hPfp : (s.objEntry Pf).proto = .obj PfP)
    (hPfP : PfP < s.heap.size) (hPfPk : (s.objEntry PfP).kind.isPlain = true)
    (hPfn : (s.objEntry PfP).props.get? (.str "now") = some (.data (.obj fPN) pfw pfe pfc))
    (hPNo : fPN < s.heap.size) (hPNk : (s.objEntry fPN).kind = .builtin bPN)
    (hR : R < s.heap.size) (hRk : (s.objEntry R).kind.isPlain = true) (hRF : R ≠ fL) (hRG : R ≠ fG)
    (hRn : (s.objEntry R).props.get? (.str "next") = some (.data .null true re rc))
    (hRs : (s.objEntry R).props.get? (.str "suspendedLanes") = some (.data (.num (F64.fin false 0 (-1074))) sw se sc))
    (hRi : (s.objEntry R).props.get? (.str "pingedLanes") = some (.data (.num (F64.fin false 0 (-1074))) pw pe pc))
    (hRx : (s.objEntry R).props.get? (.str "expirationTimes") = some (.data (.obj A) xw xe xc))
    (hRp : (s.objEntry R).props.get? (.str "pendingLanes") = some (.data (.num (F64.fin false 0 (-1074))) lw le lc))
    (hRc : (s.objEntry R).props.get? (.str "cancelPendingCommit") = some (.data .null cw ce cc))
    (hRt : (s.objEntry R).props.get? (.str "timeoutHandle") =
      some (.data (.num (F64.fin false 4503599627370496 (-52)).neg) tw te tc))
    (hRnode : (s.objEntry R).props.get? (.str "callbackNode") = some (.data .null true ne nc))
    (hRq : (s.objEntry R).props.get? (.str "callbackPriority") = some (.data cp true qe qc))
    (hClock : ∀ w, Frame (ReactProcessRoot.fpA d.env) s w →
      SchedulerNow.HostReads eng answer HI (m + 1) fPN (.obj Pf) #[] (.num tm) w 5)
    (hf : 400 ≤ s.fuel) (hHI : HI h) :
    WP eng answer (m + 3) h (callImpl eng (.obj fo) t #[]) s fun v w h' =>
      v = .undefined ∧ (Frame (fpJob d.env R) s w ∧ Idle w d.env oG) ∧ HI h' := by
  have objA : ∀ {w : State}, Frame (ReactProcessRoot.fpA d.env) s w → ∀ {o : ObjId}, o < s.heap.size →
      w.objEntry o = s.objEntry o := fun hF _ ho => objEntry_frame hF ho (by simp [ReactProcessRoot.fpA])
  refine ReactProcessRoot.idle_spec (n := m + 2) (fpF := {}) (kF := 30)
    (Q := fun x _ => Frame (fpJob d.env R) s x ∧ Idle x d.env oG)
    hlt hk (by omega) hcode hcls hmode hG hGe hGM hGMm hGMv hGD hGDm hGDv hGC hGCv hGF hGFv hGFm hGS hGSm hGSv
    hGN hGNv hGT hGTv hGP0 hGP0v hGL hGLv hNo hNk hTo hTk hLo hLk hR hRk hRF hRn ?now ?task ?flush
    (by rfl) (by simp) hHI
  case now =>
    intro w h1 hF hHI1 hfu
    have hgSw : w.envEntry gS = s.envEntry gS := envEntry_frame hF hgS (by simp [ReactProcessRoot.fpA, Ne.symm hgSg])
    exact wp_mono (SchedulerNow.call_spec (n := m + 1) (heap_frame hF hNo) (by rw [objA hF hNo]; exact hNk) (by omega)
      hNcode hNcls hNmode (by rw [hNenv]; exact envs_frame hF hgS) (by rw [hNenv, hgSw]; exact hSe) hSLP hSLPv
      (heap_frame hF hPf) (by rw [objA hF hPf]; exact hPfk) (by rw [objA hF hPf]; exact hPfn0) (by rw [objA hF hPf]; exact hPfp)
      (heap_frame hF hPfP) (by rw [objA hF hPfP]; exact hPfPk) (by rw [objA hF hPfP]; exact hPfn) (heap_frame hF hPNo)
      (by rw [objA hF hPNo]; exact hPNk) (hClock w hF) hHI1) fun r w' h' ⟨hv, hF', hfu', hHI'⟩ => ⟨⟨tm, hv⟩, hF', hfu', hHI'⟩
  case task =>
    intro w h1 tv hF hHI1 hfu
    obtain ⟨bW, hW, hWx⟩ := declLike_frame hF hG hGe
    have b : ∀ {x : JSStr}, (d.env, x) ∉ (ReactProcessRoot.fpA d.env).binds → bW[x]? = bG[x]? := fun hx => hWx _ hx
    exact wp_mono (schedTask_idle (n := m + 1) (bG := bW) (oG := oG) (tm := .num tv) (qe := qe) (qc := qc) (ne := ne) (nc := nc)
      (hlt := heap_frame hF hTo) (hk := by rw [objA hF hTo]; exact hTk) (hf := by omega) (hcode := hTcode)
      (hcls := hTcls) (hmode := hTmode) (hG := by rw [hTenv]; exact envs_frame hF hG) (hGe := by rw [hTenv]; exact hW)
      (hGW := by rw [b (by simp [ReactProcessRoot.fpA, js_simp])]; exact hGW) (hGWv := hGWv)
      (hGL := by rw [b (by simp [ReactProcessRoot.fpA, js_simp])]; exact hGRL) (hGLv := hGRLv)
      (hGG := by rw [b (by simp [ReactProcessRoot.fpA, js_simp])]; exact hGG) (hGGv := hGGv)
      (hGo := heap_frame hF hGo) (hGk := by rw [objA hF hGo]; exact hGk) (hGcode := hGcode) (hGcls := hGcls)
      (hGmode := hGmode) (hR := heap_frame hF hR) (hRk := by rw [objA hF hR]; exact hRk) (hRG := hRG)
      (hRs := by rw [objA hF hR]; exact hRs) (hRi := by rw [objA hF hR]; exact hRi) (hRx := by rw [objA hF hR]; exact hRx)
      (hRp := by rw [objA hF hR]; exact hRp) (hRc := by rw [objA hF hR]; exact hRc) (hRt := by rw [objA hF hR]; exact hRt)
      (hRn := by rw [objA hF hR]; exact hRnode) (hRq := by rw [objA hF hR]; exact hRq))
      fun v w' h' ⟨hv, hF', hfu', hh, _, _⟩ => ⟨hv, hF', hfu', by rw [hh]; exact hHI1⟩
  case flush =>
    intro w h1 hHI1 hFr ⟨bm, hbm, hmv, hfv, hlv⟩ hfu
    have hFw : Frame (fpJob d.env R) s w := hFr
    obtain ⟨bW, hW, hWx⟩ := declLike_frame hFw hG hGe
    have hbmW : bm = bW := by rw [hW] at hbm; simp only [Option.some.injEq, Prod.mk.injEq] at hbm; exact hbm.1.symm
    subst hbmW
    obtain ⟨bdM', hGM', hGMv'⟩ : ∃ bd, bm[JSStr.ofString "mightHavePendingSyncWork"]? = some bd ∧
        bd.value = some (.bool false) := by
      cases hx : bm[JSStr.ofString "mightHavePendingSyncWork"]? with
      | none => rw [hx] at hmv; simp at hmv
      | some bd => rw [hx] at hmv; exact ⟨bd, rfl, by simpa using hmv⟩
    have hGI' : bm[JSStr.ofString "isFlushingWork"]? = some bdI := by
      rw [hWx _ (by simp [fpJob, js_simp])]; exact hGI
    have hGw : d.env < w.envs.size := envs_frame hFw hG
    exact wp_mono (ReactFlushSync.idle_spec (n := m + 1) (heap_frame hFw hLo) (by rw [kind_frame hFw hLo]; exact hLk)
      (by omega) hLcode hLcls hLmode (by rw [hLenv]; exact hGw) (by rw [hLenv]; exact hW) hGI' hGIv hGM' hGMv')
      fun _ w' h' ⟨_, hF', hfu', hh⟩ => ⟨hF', by omega,
        ⟨frame_restore (by simpa [Footprint.union] using frame_trans hFw hF') s,
          bm, by rw [show (w'.restore s).envEntry d.env = w'.envEntry d.env from rfl, envEntry_frame0 hF' hGw]; exact hW,
          hmv, hfv, hlv⟩, by rw [hh]; exact hHI1⟩

set_option maxHeartbeats 4000000 in
/-- **The microtask the commit queues**: React's callback with nothing pending. It leaves the root out of the schedule
and writes nothing else (`fpJob`); left: the host's clock. -/
theorem microtask_idle {m : Nat} {h : σ} {fo : ObjId} {d : FuncData} {t : Value} {s : State}
    {bG : HashMap JSStr Binding} {oG : Option EnvId}
    {bdM bdD bdC bdF bdS bdN bdT bdP0 bdL bdI bdW bdRL bdG : Binding}
    {R A fN fT fL fG : ObjId} {dN dT dL dG : FuncData} {wl : Value} {fl : Bool}
    {gS : EnvId} {bS : HashMap JSStr Binding} {oS : Option EnvId} {bdLP : Binding} {Pf PfP fPN : ObjId}
    {bPN : BuiltinData} {pfw pfe pfc : Bool} {tm : F64} {cp : Value}
    {re rc sw se sc pw pe pc xw xe xc lw le lc cw ce cc tw te tc ne nc qe qc : Bool}
    {c : ObjId} {e : EnvId} {bdX bdPRS : Binding} {ec : F64}
    (hcb : ReactSchedTask.Callback s c e d.env)
    (hGX : bG[JSStr.ofString "executionContext"]? = some bdX) (hGXv : bdX.value = some (.num ec))
    (hec : isStrictlyEqual (.num (F64.fin false 0 (-1074)))
      (.num (numberBinOp .bitAnd ec (F64.fin false 6755399441055744 (-50)))) = true)
    (hGPRS : bG[JSStr.ofString "processRootScheduleInMicrotask"]? = some bdPRS) (hGPRSv : bdPRS.value = some (.obj fo))

    (hlt : fo < s.heap.size) (hk : (s.objEntry fo).kind = .func d)
    (hcode : d.code = PRSGen.processRootScheduleInMicrotask_func) (hcls : d.isClassCtor = false)
    (hmode : d.thisMode = .strict)
    (hG : d.env < s.envs.size) (hGe : Scope.declLike? (s.envEntry d.env) = some (bG, oG))
    (hGM : bG[JSStr.ofString "mightHavePendingSyncWork"]? = some bdM) (hGMm : bdM.mutable = true)
    (hGMv : bdM.value.isSome = true)
    (hGD : bG[JSStr.ofString "didScheduleMicrotask"]? = some bdD) (hGDm : bdD.mutable = true)
    (hGDv : bdD.value.isSome = true)
    (hGC : bG[JSStr.ofString "currentEventTransitionLane"]? = some bdC)
    (hGCv : bdC.value = some (.num (F64.fin false 0 (-1074))))
    (hGF : bG[JSStr.ofString "firstScheduledRoot"]? = some bdF) (hGFv : bdF.value = some (.obj R))
    (hGFm : bdF.mutable = true)
    (hGS : bG[JSStr.ofString "lastScheduledRoot"]? = some bdS) (hGSm : bdS.mutable = true)
    (hGSv : bdS.value.isSome = true)
    (hGN : bG[JSStr.ofString "now"]? = some bdN) (hGNv : bdN.value = some (.obj fN))
    (hGT : bG[JSStr.ofString "scheduleTaskForRootDuringMicrotask"]? = some bdT) (hGTv : bdT.value = some (.obj fT))
    (hGP0 : bG[JSStr.ofString "pendingEffectsStatus"]? = some bdP0)
    (hGP0v : bdP0.value = some (.num (F64.fin false 0 (-1074))))
    (hGL : bG[JSStr.ofString "flushSyncWorkAcrossRoots_impl"]? = some bdL) (hGLv : bdL.value = some (.obj fL))
    (hGI : bG[JSStr.ofString "isFlushingWork"]? = some bdI) (hGIv : bdI.value = some (.bool fl))
    (hGW : bG[JSStr.ofString "workInProgressRoot"]? = some bdW) (hGWv : bdW.value = some .null)
    (hGRL : bG[JSStr.ofString "workInProgressRootRenderLanes"]? = some bdRL) (hGRLv : bdRL.value = some wl)
    (hGG : bG[JSStr.ofString "getNextLanes"]? = some bdG) (hGGv : bdG.value = some (.obj fG))
    (hNo : fN < s.heap.size) (hNk : (s.objEntry fN).kind = .func dN) (hNcode : dN.code = NOWGen.fn0_func)
    (hNcls : dN.isClassCtor = false) (hNmode : dN.thisMode = .strict) (hNenv : dN.env = gS)
    (hTo : fT < s.heap.size) (hTk : (s.objEntry fT).kind = .func dT)
    (hTcode : dT.code = STRGen.scheduleTaskForRootDuringMicrotask_func) (hTcls : dT.isClassCtor = false)
    (hTmode : dT.thisMode = .strict) (hTenv : dT.env = d.env)
    (hLo : fL < s.heap.size) (hLk : (s.objEntry fL).kind = .func dL)
    (hLcode : dL.code = FSWGen.flushSyncWorkAcrossRoots_impl_func) (hLcls : dL.isClassCtor = false)
    (hLmode : dL.thisMode = .strict) (hLenv : dL.env = d.env)
    (hGo : fG < s.heap.size) (hGk : (s.objEntry fG).kind = .func dG)
    (hGcode : dG.code = GNLGen.getNextLanes_func) (hGcls : dG.isClassCtor = false) (hGmode : dG.thisMode = .strict)
    (hgS : gS < s.envs.size) (hgSg : gS ≠ d.env) (hSe : Scope.declLike? (s.envEntry gS) = some (bS, oS))
    (hSLP : bS[JSStr.ofString "localPerformance"]? = some bdLP) (hSLPv : bdLP.value = some (.obj Pf))
    (hPf : Pf < s.heap.size) (hPfk : (s.objEntry Pf).kind.isPlain = true)
    (hPfn0 : (s.objEntry Pf).props.get? (.str "now") = none) (hPfp : (s.objEntry Pf).proto = .obj PfP)
    (hPfP : PfP < s.heap.size) (hPfPk : (s.objEntry PfP).kind.isPlain = true)
    (hPfn : (s.objEntry PfP).props.get? (.str "now") = some (.data (.obj fPN) pfw pfe pfc))
    (hPNo : fPN < s.heap.size) (hPNk : (s.objEntry fPN).kind = .builtin bPN)
    (hR : R < s.heap.size) (hRk : (s.objEntry R).kind.isPlain = true) (hRF : R ≠ fL) (hRG : R ≠ fG)
    (hRn : (s.objEntry R).props.get? (.str "next") = some (.data .null true re rc))
    (hRs : (s.objEntry R).props.get? (.str "suspendedLanes") = some (.data (.num (F64.fin false 0 (-1074))) sw se sc))
    (hRi : (s.objEntry R).props.get? (.str "pingedLanes") = some (.data (.num (F64.fin false 0 (-1074))) pw pe pc))
    (hRx : (s.objEntry R).props.get? (.str "expirationTimes") = some (.data (.obj A) xw xe xc))
    (hRp : (s.objEntry R).props.get? (.str "pendingLanes") = some (.data (.num (F64.fin false 0 (-1074))) lw le lc))
    (hRc : (s.objEntry R).props.get? (.str "cancelPendingCommit") = some (.data .null cw ce cc))
    (hRt : (s.objEntry R).props.get? (.str "timeoutHandle") =
      some (.data (.num (F64.fin false 4503599627370496 (-52)).neg) tw te tc))
    (hRnode : (s.objEntry R).props.get? (.str "callbackNode") = some (.data .null true ne nc))
    (hRq : (s.objEntry R).props.get? (.str "callbackPriority") = some (.data cp true qe qc))
    (hClock : ∀ w, Frame (ReactProcessRoot.fpA d.env) s w →
      SchedulerNow.HostReads eng answer HI (m + 1) fPN (.obj Pf) #[] (.num tm) w 5)
    (hf : 410 ≤ s.fuel) (hHI : HI h) :
    WP eng answer (m + 4) h (callImpl eng (.obj c) .undefined #[]) s fun v w _ =>
      v = .undefined ∧ Frame (({} : Footprint).union (fpJob d.env R)) s w ∧ Idle w d.env oG := by
  refine wp_mono (ReactMicrotask.call_spec (n := m + 3)
    (Q := fun x _ => Frame (({} : Footprint).union (fpJob d.env R)) s x ∧ Idle x d.env oG) hcb (by omega) hG hGe hGX
    hGXv hec hGPRS hGPRSv hlt hk ?spec hHI) fun v w h' ⟨hv, hq⟩ => ⟨hv, hq⟩
  case spec =>
  intro w h1 hF hHI1 hfu
  refine wp_mono (processRoot_idle (m := m) (t := .undefined) (R := R) (A := A) (hlt := by transfer hF, hlt) (hk := by transfer hF, hk) (hcode := by transfer hF, hcode) (hcls := by transfer hF, hcls) (hmode := by transfer hF, hmode) (hG := by transfer hF, hG) (hGe := by transfer hF, hGe) (hGM := by transfer hF, hGM) (hGMm := by transfer hF, hGMm) (hGMv := by transfer hF, hGMv) (hGD := by transfer hF, hGD) (hGDm := by transfer hF, hGDm) (hGDv := by transfer hF, hGDv) (hGC := by transfer hF, hGC) (hGCv := by transfer hF, hGCv) (hGF := by transfer hF, hGF) (hGFv := by transfer hF, hGFv) (hGFm := by transfer hF, hGFm) (hGS := by transfer hF, hGS) (hGSm := by transfer hF, hGSm) (hGSv := by transfer hF, hGSv) (hGN := by transfer hF, hGN) (hGNv := by transfer hF, hGNv) (hGT := by transfer hF, hGT) (hGTv := by transfer hF, hGTv) (hGP0 := by transfer hF, hGP0) (hGP0v := by transfer hF, hGP0v) (hGL := by transfer hF, hGL) (hGLv := by transfer hF, hGLv) (hGI := by transfer hF, hGI) (hGIv := by transfer hF, hGIv) (hGW := by transfer hF, hGW) (hGWv := by transfer hF, hGWv) (hGRL := by transfer hF, hGRL) (hGRLv := by transfer hF, hGRLv) (hGG := by transfer hF, hGG) (hGGv := by transfer hF, hGGv) (hNo := by transfer hF, hNo) (hNk := by transfer hF, hNk) (hNcode := by transfer hF, hNcode) (hNcls := by transfer hF, hNcls) (hNmode := by transfer hF, hNmode) (hNenv := by transfer hF, hNenv) (hTo := by transfer hF, hTo) (hTk := by transfer hF, hTk) (hTcode := by transfer hF, hTcode) (hTcls := by transfer hF, hTcls) (hTmode := by transfer hF, hTmode) (hTenv := by transfer hF, hTenv) (hLo := by transfer hF, hLo) (hLk := by transfer hF, hLk) (hLcode := by transfer hF, hLcode) (hLcls := by transfer hF, hLcls) (hLmode := by transfer hF, hLmode) (hLenv := by transfer hF, hLenv) (hGo := by transfer hF, hGo) (hGk := by transfer hF, hGk) (hGcode := by transfer hF, hGcode) (hGcls := by transfer hF, hGcls) (hGmode := by transfer hF, hGmode) (hgS := by transfer hF, hgS) (hgSg := by transfer hF, hgSg) (hSe := by transfer hF, hSe) (hSLP := by transfer hF, hSLP) (hSLPv := by transfer hF, hSLPv) (hPf := by transfer hF, hPf) (hPfk := by transfer hF, hPfk) (hPfn0 := by transfer hF, hPfn0) (hPfp := by transfer hF, hPfp) (hPfP := by transfer hF, hPfP) (hPfPk := by transfer hF, hPfPk) (hPfn := by transfer hF, hPfn) (hPNo := by transfer hF, hPNo) (hPNk := by transfer hF, hPNk) (hR := by transfer hF, hR) (hRk := by transfer hF, hRk) (hRF := by transfer hF, hRF) (hRG := by transfer hF, hRG) (hRn := by transfer hF, hRn) (hRs := by transfer hF, hRs) (hRi := by transfer hF, hRi) (hRx := by transfer hF, hRx) (hRp := by transfer hF, hRp) (hRc := by transfer hF, hRc) (hRt := by transfer hF, hRt) (hRnode := by transfer hF, hRnode) (hRq := by transfer hF, hRq)
    (hClock := fun w' hF' => hClock w' (by simpa [Footprint.union] using frame_trans hF hF'))
    (hf := by omega) (hHI := hHI1))
    fun v w' h' ⟨_, ⟨hFj, hId⟩, _⟩ => ⟨frame_restore (frame_trans hF hFj) s, hId⟩


set_option maxHeartbeats 4000000 in
/-- The follow-up job from `IdleReady`: React's callback `c` (`QueuedB`'s), the host's clock at the job. -/
theorem of_ready {m : Nat} {h : σ} {s : State} {g : EnvId} {oG : Option EnvId} {R fo : ObjId} {gS : EnvId}
    {Pf fPN : ObjId} {c : ObjId} {e : EnvId} {tm : F64}
    (hRd : ReactMicrotaskClick.IdleReady s g oG R fo gS Pf fPN) (hcb : ReactSchedTask.Callback s c e g)
    (hClock : ∀ w, Frame (ReactProcessRoot.fpA g) s w →
      SchedulerNow.HostReads eng answer HI (m + 1) fPN (.obj Pf) #[] (.num tm) w 5)
    (hf : 410 ≤ s.fuel) (hHI : HI h) :
    WP eng answer (m + 4) h (callImpl eng (.obj c) .undefined #[]) s fun v w _ =>
      v = .undefined ∧ Frame (({} : Footprint).union (fpJob g R)) s w ∧ Idle w g oG := by
  obtain ⟨d, d, bG, bdM, bdD, bdC, bdF, bdS, bdN, bdT, bdP0, bdL, bdI, bdW, bdRL, bdG, A, fN, fT, fL, fG, dN, dT, dL, dG, wl, fl, bS, oS, bdLP, PfP, bPN, pfw, pfe, pfc, cp, re, rc, sw, se, sc, pw, pe, pc, xw, xe, xc, lw, le, lc, cw, ce, cc, tw, te, tc, ne, nc, qe, qc, bdX, bdPRS, ec, hdenv, hGX, hGXv, hec, hGPRS, hGPRSv, hlt, hk, hcode, hcls, hmode, hG, hGe, hGM, hGMm, hGMv, hGD, hGDm, hGDv, hGC, hGCv, hGF, hGFv, hGFm, hGS, hGSm, hGSv, hGN, hGNv, hGT, hGTv, hGP0, hGP0v, hGL, hGLv, hGI, hGIv, hGW, hGWv, hGRL, hGRLv, hGG, hGGv, hNo, hNk, hNcode, hNcls, hNmode, hNenv, hTo, hTk, hTcode, hTcls, hTmode, hTenv, hLo, hLk, hLcode, hLcls, hLmode, hLenv, hGo, hGk, hGcode, hGcls, hGmode, hgS, hgSg, hSe, hSLP, hSLPv, hPf, hPfk, hPfn0, hPfp, hPfP, hPfPk, hPfn, hPNo, hPNk, hR, hRk, hRF, hRG, hRn, hRs, hRi, hRx, hRp, hRc, hRt, hRnode, hRq⟩ := hRd
  subst hdenv
  exact microtask_idle (m := m) (t := .undefined) hcb hGX hGXv hec hGPRS hGPRSv hlt hk hcode hcls hmode hG hGe hGM hGMm hGMv hGD hGDm hGDv hGC hGCv hGF hGFv hGFm hGS hGSm hGSv hGN hGNv hGT hGTv hGP0 hGP0v hGL hGLv hGI hGIv hGW hGWv hGRL hGRLv hGG hGGv hNo hNk hNcode hNcls hNmode hNenv hTo hTk hTcode hTcls hTmode hTenv hLo hLk hLcode hLcls hLmode hLenv hGo hGk hGcode hGcls hGmode hgS hgSg hSe hSLP hSLPv hPf hPfk hPfn0 hPfp hPfP hPfPk hPfn hPNo hPNk hR hRk hRF hRG hRn hRs hRi hRx hRp hRc hRt hRnode hRq hClock hf hHI

end

end ReactIdleJob

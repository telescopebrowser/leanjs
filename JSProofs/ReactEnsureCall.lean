import JSProofs.ReactFacts
import JSProofs.ReactEnsureRoot
import JSProofs.ReactSchedTask
import JSProofs.QueueJob

/-!
# `ensureRootIsScheduled` inside the commit (zippy docs/react-proofs.md)

The commit's `flushSpawnedWork` calls `ensureRootIsScheduled(root)` with the root already scheduled and
`didScheduleMicrotask` false (`processRootScheduleInMicrotask` reset it): `ReactEnsureRoot.call_scheduled`, then
`scheduleImmediateRootScheduleTask` (`ReactSchedTask.call_spec_h`), then the host's `queueMicrotask`, a built-in that
appends the job (`QueueJob.QueuesJob`, which Zippy proves of its binding). What it writes: the two flags and the job
queue (`fpEn`); after it the schedule is as `ReactEnsureRoot.Scheduled` says, and the host is untouched.
-/

open ES ES.M HostRuns Logic
open Std (HashMap)

namespace ReactEnsureCall

/-- What the call writes: the two flags, and a job queued. -/
def fpEn (e : EnvId) : Footprint :=
  ⟨[(e, "mightHavePendingSyncWork"), (e, "didScheduleMicrotask")], [], true⟩

/-- **The job the commit queues**: since `s`, the queue grew by one job, React's microtask callback `c` (a closure
of the module `g`, its record `e` newer than `s`). What the follow-up job runs (`ReactIdleJob.microtask_idle`). -/
def QueuedB (s : State) (b : Nat) (w : State) (g : EnvId) : Prop :=
  ∃ c e, w.jobs = s.jobs.push (.obj c, #[]) ∧ ReactSchedTask.Callback w c e g ∧ b ≤ e

/-- `QueuedB` with the callback's record newer than `s`. -/
abbrev Queued (s w : State) (g : EnvId) : Prop := QueuedB s s.envs.size w g

/-- Kept by a later frame that queues nothing and leaves records as old as `s` (the callback's is newer). -/
theorem queued_after {s w w' : State} {g : EnvId} {fp : Footprint} (hQ : Queued s w g) (hF : Frame fp w w')
    (hj : fp.jobs = false) (hb : ∀ p ∈ fp.binds, p.1 < s.envs.size) : Queued s w' g := by
  obtain ⟨c, e, hjobs, ⟨hc, dc, hk, h1, h2, h3, h4, he, hd⟩, hes⟩ := hQ
  refine ⟨c, e, by rw [hF.jobs_eq hj, hjobs], ⟨Nat.lt_of_lt_of_le hc hF.heap_le, dc, by rw [kind_frame hF hc]; exact hk,
    h1, h2, h3, h4, Nat.lt_of_lt_of_le he hF.envs_le, ?_⟩, hes⟩
  rw [envEntry_frame hF he (List.all_eq_true.mpr fun p hp => by
    have h1 := hb p hp
    exact bne_iff_ne.mpr (fun h2 => by rw [h2] at h1; exact absurd h1 (Nat.not_lt.mpr hes)))]
  exact hd

/-- Read from an earlier start, the frame between queueing nothing. -/
theorem queued_before {s0 s w : State} {g : EnvId} {fp : Footprint} (hF : Frame fp s0 s) (hj : fp.jobs = false)
    (hQ : Queued s w g) : Queued s0 w g := by
  obtain ⟨c, e, hjobs, hcb, hes⟩ := hQ
  exact ⟨c, e, by rw [hjobs, hF.jobs_eq hj], hcb, Nat.le_trans hF.envs_le hes⟩

/-- Kept by a write to a record older than `s`. -/
theorem queued_setEnv {s w : State} {g i : EnvId} {ev : Env} (hQ : Queued s w g) (hi : i < s.envs.size) :
    Queued s (w.setEnv i ev) g := by
  obtain ⟨c, e, hjobs, ⟨hc, dc, hk, h1, h2, h3, h4, he, hd⟩, hes⟩ := hQ
  have hie : i ≠ e := Nat.ne_of_lt (Nat.lt_of_lt_of_le hi hes)
  refine ⟨c, e, by simpa [State.setEnv] using hjobs, ⟨by simpa using hc, dc, by simpa using hk, h1, h2, h3, h4,
    by simpa [State.setEnv] using he, ?_⟩, hes⟩
  rw [setEnv_envEntry_ne _ _ _ _ hie]; exact hd

@[simp] theorem setEnv_jobs (s : State) (e : EnvId) (ev : Env) : (s.setEnv e ev).jobs = s.jobs := by
  simp [State.setEnv]

@[simp] theorem setEnv_jobHead (s : State) (e : EnvId) (ev : Env) : (s.setEnv e ev).jobHead = s.jobHead := by
  simp [State.setEnv]

/-- Read from another start with the same queue, no newer. -/
theorem queued_mono {s s' w : State} {g : EnvId} (hQ : Queued s' w g) (hj : s.jobs = s'.jobs)
    (he : s.envs.size ≤ s'.envs.size) : Queued s w g := by
  obtain ⟨c, e, hjobs, hcb, hes⟩ := hQ
  exact ⟨c, e, by rw [hjobs, hj], hcb, Nat.le_trans he hes⟩

/-- The bound kept, read from another start with the same queue. -/
theorem queuedB_of {s s' w : State} {g : EnvId} (hQ : Queued s' w g) (hj : s.jobs = s'.jobs) :
    QueuedB s s'.envs.size w g := by
  obtain ⟨c, e, hjobs, hcb, hes⟩ := hQ
  exact ⟨c, e, by rw [hjobs, hj], hcb, hes⟩

theorem queuedB_weaken {s w : State} {g : EnvId} {b b' : Nat} (hQ : QueuedB s b w g) (hb : b' ≤ b) :
    QueuedB s b' w g := by
  obtain ⟨c, e, hjobs, hcb, hes⟩ := hQ
  exact ⟨c, e, hjobs, hcb, Nat.le_trans hb hes⟩

/-- Kept by a later frame that queues nothing and writes records below the bound. -/
theorem queuedB_after {s w w' : State} {g : EnvId} {b : Nat} {fp : Footprint} (hQ : QueuedB s b w g)
    (hF : Frame fp w w') (hj : fp.jobs = false) (hb : ∀ p ∈ fp.binds, p.1 < b) : QueuedB s b w' g := by
  obtain ⟨c, e, hjobs, ⟨hc, dc, hk, h1, h2, h3, h4, he, hd⟩, hes⟩ := hQ
  refine ⟨c, e, by rw [hF.jobs_eq hj, hjobs], ⟨Nat.lt_of_lt_of_le hc hF.heap_le, dc, by rw [kind_frame hF hc]; exact hk,
    h1, h2, h3, h4, Nat.lt_of_lt_of_le he hF.envs_le, ?_⟩, hes⟩
  rw [envEntry_frame hF he (List.all_eq_true.mpr fun p hp => by
    have h1 := hb p hp
    exact bne_iff_ne.mpr (fun h2 => by rw [h2] at h1; exact absurd h1 (Nat.not_lt.mpr hes)))]
  exact hd

theorem queuedB_before {s0 s w : State} {g : EnvId} {b : Nat} {fp : Footprint} (hF : Frame fp s0 s)
    (hj : fp.jobs = false) (hQ : QueuedB s b w g) : QueuedB s0 b w g := by
  obtain ⟨c, e, hjobs, hcb, hes⟩ := hQ
  exact ⟨c, e, by rw [hjobs, hF.jobs_eq hj], hcb, hes⟩

@[simp] theorem queuedB_restore {s w c : State} {g : EnvId} {b : Nat} :
    QueuedB s b (w.restore c) g ↔ QueuedB s b w g := Iff.rfl

@[simp] theorem queued_restore {s w c : State} {g : EnvId} : Queued s (w.restore c) g ↔ Queued s w g := Iff.rfl

section
variable {eng : Engine} {σ : Type} {answer : HostAnswer σ}

theorem en_call {n : Nat} {h : σ} {fo : ObjId} {d : FuncData} {t : Value} {s : State}
    {bG : HashMap JSStr Binding} {oG : Option EnvId} {bdF bdL bdM bdD bdS bdQ : Binding} {R fS fQ : ObjId}
    {dS : FuncData} {bQ : BuiltinData} {fn : BuiltinFn}
    (hlt : fo < s.heap.size) (hk : (s.objEntry fo).kind = .func d) (hf : 60 ≤ s.fuel)
    (hcode : d.code = ERSGen.ensureRootIsScheduled_func) (hcls : d.isClassCtor = false)
    (hmode : d.thisMode = .strict)
    (hG : d.env < s.envs.size) (hGe : Scope.declLike? (s.envEntry d.env) = some (bG, oG))
    (hGF : bG[JSStr.ofString "firstScheduledRoot"]? = some bdF) (hGFv : bdF.value = some (.obj R))
    (hGL : bG[JSStr.ofString "lastScheduledRoot"]? = some bdL) (hGLv : bdL.value = some (.obj R))
    (hGM : bG[JSStr.ofString "mightHavePendingSyncWork"]? = some bdM) (hGMm : bdM.mutable = true)
    (hGMv : bdM.value.isSome = true)
    (hGD : bG[JSStr.ofString "didScheduleMicrotask"]? = some bdD) (hGDm : bdD.mutable = true)
    (hGDv : bdD.value = some (.bool false))
    (hGS : bG[JSStr.ofString "scheduleImmediateRootScheduleTask"]? = some bdS) (hGSv : bdS.value = some (.obj fS))
    (hSo : fS < s.heap.size) (hSk : (s.objEntry fS).kind = .func dS)
    (hScode : dS.code = SIRGen.scheduleImmediateRootScheduleTask_func) (hScls : dS.isClassCtor = false)
    (hSmode : dS.thisMode = .strict) (hSenv : dS.env = d.env)
    (hGQ : bG[JSStr.ofString "scheduleMicrotask"]? = some bdQ) (hGQv : bdQ.value = some (.obj fQ))
    (hQo : fQ < s.heap.size) (hQk : (s.objEntry fQ).kind = .builtin bQ)
    (hfn : eng.builtins[bQ.id]? = some fn) (hq : QueueJob.QueuesJob fn fQ bQ)
    (hP : ((s.realms[dS.realm]!).intrinsics["%Function.prototype%"]?).isSome = true)
    (hR : R < s.heap.size) (hRk : (s.objEntry R).kind.isPlain = true) :
    WP eng answer (n + 3) h (callImpl eng (.obj fo) t #[.obj R]) s fun v w h' =>
      v = .undefined ∧ Frame (fpEn d.env) s w ∧ s.fuel ≤ w.fuel + 60 ∧ h' = h ∧
        ReactEnsureRoot.Scheduled w d.env oG R ∧ Queued s w d.env := by
  refine ReactEnsureRoot.call_scheduled (n := n + 2) (Q := fun w h' => Frame (fpEn d.env) s w ∧
    s.fuel ≤ w.fuel + 60 ∧ h' = h ∧ ReactEnsureRoot.Scheduled w d.env oG R ∧ Queued s w d.env) hlt hk (by omega) hcode hcls hmode hG hGe
    hGF hGFv hGL hGLv hGM hGMm hGMv hGD hGDm hGDv hGS hGSv hSo hSk hR hRk ?sir
  case sir =>
  intro w hF1 hSch1 hfu1
  have hGw : d.env < w.envs.size := envs_frame hF1 hG
  obtain ⟨bW, hW, hWx⟩ := declLike_frame hF1 hG hGe
  have hWQ : bW[JSStr.ofString "scheduleMicrotask"]? = some bdQ := by
    rw [hWx _ (by simp [ReactEnsureRoot.fpS])]; exact hGQ
  have hobj : ∀ o, o < s.heap.size → w.objEntry o = s.objEntry o := fun o ho =>
    objEntry_frame hF1 ho (by simp [ReactEnsureRoot.fpS])
  refine wp_mono (ReactSchedTask.call_spec_h (n := n + 1) (h := h) (fo := fS) (d := dS) (t := .undefined) (s := w)
    (bG := bW) (oG := oG) (fM := fQ) (bM := bQ) (Q := fun x h' => Frame (fpEn d.env) s (x.restore s) ∧
      s.fuel ≤ (x.restore s).fuel + 60 ∧ h' = h ∧ ReactEnsureRoot.Scheduled (x.restore s) d.env oG R ∧
      Queued s (x.restore s) d.env)
    (heap_frame hF1 hSo) (by rw [hobj _ hSo]; exact hSk) (by omega) hScode hScls hSmode (by rw [hSenv]; exact hGw)
    (by rw [hSenv]; exact hW) hWQ hGQv (heap_frame hF1 hQo) (by rw [hobj _ hQo]; exact hQk)
    (by rw [hF1.realms_eq]; exact hP) ?qm) fun _ w' h' ⟨_, q⟩ => q
  case qm =>
  intro w2 hF2 hCb hfu2
  rw [hSenv] at hCb
  have hCb0 := hCb
  obtain ⟨hclt, dc, hck, -⟩ := hCb
  have hQ1 : fQ < w.heap.size := heap_frame hF1 hQo
  refine wp_mono (QueueJob.call_spec_h (n := n + 1) (h := h) (fo := fQ) (c := w.heap.size) (bd := bQ) (fn := fn) (w := w2)
    (heap_frame hF2 hQ1) (by rw [objEntry_frame0 hF2 hQ1, hobj _ hQo]; exact hQk) hfn hq (by omega)
    ⟨hclt, by rw [hck]; trivial⟩) ?post
  case post =>
  rintro _ w3 h3 ⟨hF3, hfu3, hjobs3, rfl⟩
  have hG2 : d.env < w2.envs.size := envs_frame hF2 hGw
  refine ⟨frame_restore ?fr s, by simp only [restore_restore, restore_fuel]; omega, rfl, ?sch, ?qd⟩
  case qd =>
    simp only [restore_restore, queued_restore]
    obtain ⟨_, dc', hk', h1, h2, h3, h4, he, hd⟩ := hCb0
    refine ⟨w.heap.size, w.envs.size, ?_, ⟨heap_frame hF3 hclt, dc', by rw [kind_frame hF3 hclt]; exact hk',
      h1, h2, h3, h4, envs_frame hF3 he, ?_⟩, hF1.envs_le⟩
    · rw [hjobs3, hF2.jobs_eq rfl, hF1.jobs_eq rfl]
    · rw [envEntry_frame hF3 he (by simp)]; exact hd
  case fr =>
    have := frame_trans (frame_trans hF1 hF2) hF3
    refine frame_restore ?_ _
    simpa [Footprint.union, ReactEnsureRoot.fpS, fpEn] using this
  case sch =>
    obtain ⟨bS, hS1, hS2⟩ := hSch1
    refine ⟨bS, ?_, hS2⟩
    simp only [restore_restore, restore_envEntry]
    rw [envEntry_frame hF3 hG2 (by simp), envEntry_frame0 hF2 hGw]
    exact hS1

end

end ReactEnsureCall

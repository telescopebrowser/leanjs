import JSProofs.Calls2
import JSProofs.Frame

/-!
# Calling an arrow function with an expression body (zippy docs/react-proofs.md)

The counter's `onClick: () => setN(n + 1)`: an arrow (lexical `this`), strict, no parameters' expressions, its body an
expression. Its [[Call]]: a record whose `this` is lexical, the declarations instantiated (`FDI.fdi_strict`), the
expression evaluated; the caller's realm and script restored after.
-/

open ES ES.M HostRuns

namespace Logic

section
variable {eng : Engine} {σ : Type} {answer : HostAnswer σ}

/-- An arrow's record before instantiation: `this` lexical. -/
def arrowCallEnv (fo : ObjId) (d : FuncData) : Env := .func {} (some d.env) .lexical .undefined fo .undefined

/-- The state an arrow's body starts in: one step of fuel taken, its realm and script, its record pushed. -/
def arrowCallEntry (s : State) (fo : ObjId) (d : FuncData) : State :=
  { s with fuel := s.fuel - 1, realm := d.realm, script := d.script, envs := s.envs.push (arrowCallEnv fo d) }

/-- The state an arrow's expression starts in: its record filled by instantiation. -/
def arrowCallState (s : State) (fo : ObjId) (d : FuncData) (args : Array Value) : State :=
  (arrowCallEntry s fo d).setEnv s.envs.size (FDI.mkF (some d.env) .lexical .undefined fo .undefined
    (FDI.fdiMap d.code.info.fdi.paramNames args d.code.info.fdi.varNames (FDI.lexDecls d)))

theorem arrowCallEntry_setEnv (s : State) (fo : ObjId) (d : FuncData) :
    (arrowCallEntry s fo d).setEnv s.envs.size (FDI.mkF (some d.env) .lexical .undefined fo .undefined {}) =
      arrowCallEntry s fo d := by
  simp only [arrowCallEntry, State.setEnv, arrowCallEnv]
  congr 1
  exact modify_push_last s.envs _ _

section
variable (s : State) (fo : ObjId) (d : FuncData) (args : Array Value)

@[simp] theorem arrowCallState_envs_size : (arrowCallState s fo d args).envs.size = s.envs.size + 1 := by
  simp [arrowCallState, arrowCallEntry]

@[simp] theorem arrowCallState_fuel : (arrowCallState s fo d args).fuel = s.fuel - 1 := by
  simp [arrowCallState, arrowCallEntry]

@[simp] theorem arrowCallState_heap : (arrowCallState s fo d args).heap = s.heap := by
  simp [arrowCallState, arrowCallEntry, State.setEnv]

@[simp] theorem arrowCallState_objEntry (o : ObjId) : (arrowCallState s fo d args).objEntry o = s.objEntry o := by
  simp [State.objEntry]

@[simp] theorem arrowCallState_realm : (arrowCallState s fo d args).realm = d.realm := by
  simp [arrowCallState, arrowCallEntry, State.setEnv]

@[simp] theorem arrowCallState_realms : (arrowCallState s fo d args).realms = s.realms := by
  simp [arrowCallState, arrowCallEntry, State.setEnv]

/-- A record of an arrow's body state: the arrow's own one, or the caller's. -/
theorem arrowCallState_envEntry (e : EnvId) :
    (arrowCallState s fo d args).envEntry e = if e = s.envs.size then .func
      (FDI.fdiMap d.code.info.fdi.paramNames args d.code.info.fdi.varNames (FDI.lexDecls d))
      (some d.env) .lexical .undefined fo .undefined else s.envEntry e := by
  split
  · next h =>
    subst h
    have h : s.envs.size < (arrowCallEntry s fo d).envs.size := by simp [arrowCallEntry]
    simp [arrowCallState, h]
  · next h =>
    by_cases hl : e < s.envs.size
    · have hne : s.envs.size ≠ e := Nat.ne_of_gt hl
      simp [arrowCallState, arrowCallEntry, State.envEntry, State.setEnv, Array.getElem?_modify, hne,
        Array.getElem?_push, Ne.symm hne]
    · have hge : s.envs.size ≤ e := Nat.le_of_not_lt hl
      have hgt : s.envs.size < e := Nat.lt_of_le_of_ne hge (fun h' => h h'.symm)
      have h1 : (arrowCallState s fo d args).envs.size ≤ e := by rw [arrowCallState_envs_size]; exact hgt
      simp [State.envEntry, Array.getElem?_eq_none h1, Array.getElem?_eq_none hge]

end

attribute [js_simp] arrowCallState_envs_size arrowCallState_fuel arrowCallState_heap arrowCallState_objEntry
  arrowCallState_realm arrowCallState_realms arrowCallState_envEntry

theorem arrowCallState_envEntry_lt (s : State) (fo : ObjId) (d : FuncData) (args : Array Value) (e : EnvId)
    (he : e < s.envs.size) : (arrowCallState s fo d args).envEntry e = s.envEntry e := by
  rw [arrowCallState_envEntry, if_neg (Nat.ne_of_lt he)]

/-- An arrow's call: its record pushed and filled (`arrowCallState`). -/
theorem frame_arrowCallState {fp : Footprint} {s u : State} (hF : Frame fp s u) (fo : ObjId) (d : FuncData)
    (args : Array Value) : Frame fp s (arrowCallState u fo d args) where
  envs_le := by simp; have := hF.envs_le; omega
  heap_le := by simpa using hF.heap_le
  env_agree i hi := by
    rw [arrowCallState_envEntry_lt _ _ _ _ _ (Nat.lt_of_lt_of_le hi hF.envs_le)]; exact hF.env_agree i hi
  obj_agree i hi := by simpa using hF.obj_agree i hi
  env_eq i hi hn := by
    rw [arrowCallState_envEntry_lt _ _ _ _ _ (Nat.lt_of_lt_of_le hi hF.envs_le)]; exact hF.env_eq i hi hn
  obj_eq i hi hn := by simpa using hF.obj_eq i hi hn
  realms_eq := by simpa [arrowCallState, arrowCallEntry, State.setEnv] using hF.realms_eq
  jobs_prefix := by simpa [arrowCallState, arrowCallEntry, State.setEnv] using hF.jobs_prefix
  jobs_eq hj := by simpa [arrowCallState, arrowCallEntry, State.setEnv] using hF.jobs_eq hj
  jobHead_eq := by simpa [arrowCallState, arrowCallEntry, State.setEnv] using hF.jobHead_eq
  binds_ok i x hi h := by
    rw [arrowCallState_envEntry_lt _ _ _ _ _ (Nat.lt_of_lt_of_le hi hF.envs_le)]; exact hF.binds_ok i x hi h

/-- **The [[Call]] of an arrow function with an expression body** (strict, `Simple`, not async, not a generator),
for any `this` and arguments: its expression from `arrowCallState`, the caller's realm and script restored after. -/
theorem wp_callArrow {n : Nat} {h : σ} {fo : ObjId} {d : FuncData} {t : Value} {args : Array Value}
    {s : State} {Q : Value → State → σ → Prop} {e : Expr}
    (hlt : fo < s.heap.size) (hk : (s.objEntry fo).kind = .func d) (hf : 2 ≤ s.fuel)
    (hcls : d.isClassCtor = false) (hmode : d.thisMode = .lexical)
    (hasync : d.code.isAsync = false) (hgen : d.code.isGenerator = false) (hs : FDI.Simple d)
    (hbody : d.code.body = .expr e) (hkind : d.code.kind = .arrow)
    (hb : WP eng answer n h (evalExpr 999999 (FDI.fdiCtx fo d s.envs.size) e) (arrowCallState s fo d args)
      fun v w h' => Q v (w.restore s) h') :
    WP eng answer n h (callImpl eng (.obj fo) t args) s Q := by
  have hfz : (s.fuel == 0) = false := by simp; omega
  have hrd := readObj_entry fo (·.kind) { s with fuel := s.fuel - 1 } hlt
  have hk' : ({ s with fuel := s.fuel - 1 } : State).objEntry fo = s.objEntry fo := rfl
  rw [hk', hk] at hrd
  have hl : (d.thisMode == .lexical) = true := by rw [hmode]; rfl
  have hcall : callImpl eng (.obj fo) t args s = inCallee d.realm d.script (do
      let env ← newFunctionEnv fo d .undefined
      ordinaryCallBindThis d env t
      evalFunctionBody evalDepth fo d env args) { s with fuel := s.fuel - 1 } := by
    simp only [callImpl, M.bind_eq, M.bind_apply, M.tick, hfz, Bool.false_eq_true, ↓reduceIte, M.bindRes_ok,
      objKind, hrd, callECMA, hcls, hasync, hgen]
  rw [wp_iff_wpr, hcall, ← wp_iff_wpr]
  apply wp_inCallee
  have hbody' : (do
      let env ← newFunctionEnv fo d .undefined
      ordinaryCallBindThis d env t
      evalFunctionBody evalDepth fo d env args : M Value)
        { s with fuel := s.fuel - 1, realm := d.realm, script := d.script } =
      evalFunctionBody evalDepth fo d s.envs.size args (arrowCallEntry s fo d) := by
    simp only [M.bind_eq, M.bind_apply, newFunctionEnv, hl, ↓reduceIte, allocEnv, M.bindRes_ok,
      ordinaryCallBindThis, M.pure]
    rfl
  rw [wp_iff_wpr, hbody']
  have hE : s.envs.size < (arrowCallEntry s fo d).envs.size := by simp [arrowCallEntry]
  have hfd := FDI.fdi_strict (o := some d.env) (ts := .lexical) (tv := .undefined) (f' := fo) (nt := .undefined)
    999998 fo d s.envs.size args (arrowCallEntry s fo d) hs (by omega) hE (by simp [arrowCallEntry]; omega)
  rw [arrowCallEntry_setEnv] at hfd
  have hev : evalFunctionBody evalDepth fo d s.envs.size args (arrowCallEntry s fo d) =
      evalExpr 999999 (FDI.fdiCtx fo d s.envs.size) e (arrowCallState s fo d args) := by
    rw [show evalDepth = 999999 + 1 from rfl]
    simp only [evalFunctionBody, M.bind_eq, M.bind_apply, hfd, M.bindRes_ok, hbody, hkind]
    rfl
  rw [hev]
  exact hb

end

end Logic

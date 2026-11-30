import JSProofs.Arrow
import JSProofs.Bound
import JSProofs.ReactCounter
import JSProofs.Switch
import JSProofs.JsStop

/-!
# The counter's `onClick` handler (zippy docs/react-proofs.md)

`onClick: () => setN(n + 1)`: the arrow over the component's record (`n`, `setN`), `setN` the hook's setter, a bound
function (`dispatchSetState.bind(null, fiber, queue)`). Calling it calls `dispatchSetState(fiber, queue, n + 1)` (a
contract here; `ReactSetState.click` proves it); its result is the handler's.
-/

open ES ES.M HostRuns Logic
open Std (HashMap)

namespace ReactOnClick

/-- `setN(n + 1)`, compiled. -/
def body : Sem.CExpr :=
  Sem.call (Sem.identRef "setN") (Sem.args #[(Sem.ArgD.expr (Sem.binary BinOp.add (Sem.ident "n")
    (Sem.lit (Lit.num (F64.fin false 4503599627370496 (-52))))))]) false (CalleeDesc.ident "setN")

set_option maxRecDepth 100000 in
theorem body_eq (ctx : Ctx) : evalExpr 999999 ctx (Expr.call (Expr.ident "setN") #[(Arg.expr (Expr.binary BinOp.add
    (Expr.ident "n") (Expr.lit (Lit.num (F64.fin false 4503599627370496 (-52))))))] false) = body ctx := by
  rfl

section
variable {eng : Engine} {σ : Type} {answer : HostAnswer σ}

theorem simple (d : FuncData) (hc : d.code = ReactCounter.onClickFunc) : FDI.Simple d := by
  constructor <;> rw [hc] <;> try rfl
  simp [ReactCounter.onClickFunc, Func.params, Func.info]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
/-- **`onClick()`** from the component's record (`n` holding `v`, `setN` the bound setter `SF` of `fiber`'s `queue`):
`dispatchSetState(fiber, queue, v + 1)`, whose post `P` (from any state framed from the start) is the handler's. -/
theorem onClick_spec {n : Nat} {h : σ} {fo : ObjId} {d : FuncData} {t : Value} {args : Array Value} {s : State}
    {bK : HashMap JSStr Binding} {oK : Option EnvId} {bdn bds : Binding} {SF DSS F Qo : ObjId} {v : F64} {K : Nat}
    {P : Value → State → σ → Prop}
    (hlt : fo < s.heap.size) (hk : (s.objEntry fo).kind = .func d) (hf : K + 20 ≤ s.fuel)
    (hcode : d.code = ReactCounter.onClickFunc) (hcls : d.isClassCtor = false) (hmode : d.thisMode = .lexical)
    (hG : d.env < s.envs.size) (hGe : Scope.declLike? (s.envEntry d.env) = some (bK, oK))
    (hGn : bK[JSStr.ofString "n"]? = some bdn) (hGnv : bdn.value = some (.num v))
    (hGs : bK[JSStr.ofString "setN"]? = some bds) (hGsv : bds.value = some (.obj SF))
    (hSF : SF < s.heap.size) (hSFk : (s.objEntry SF).kind = .bound DSS .null #[.obj F, .obj Qo])
    (hD : ∀ w h1, Frame {} s w → K ≤ w.fuel →
      WP eng answer n h1 (callImpl eng (.obj DSS) .null
        #[.obj F, .obj Qo, .num (numberBinOp .add v (F64.fin false 4503599627370496 (-52)))]) w P) :
    WP eng answer (n + 2) h (callImpl eng (.obj fo) t args) s fun r w h' =>
      ∃ w1, P r w1 h' ∧ Frame {} w1 w := by
  have hs := simple d hcode
  refine wp_callArrow hlt hk (by omega) hcls hmode (by rw [hcode]; rfl) (by rw [hcode]; rfl) hs
    (by rw [hcode]; rfl) (by rw [hcode]; rfl) ?_
  have hpn : d.code.info.fdi.paramNames = #[] := by rw [hcode]; rfl
  have hv : d.code.info.fdi.varNames = #[] := by rw [hcode]; rfl
  have hl : FDI.lexDecls d = #[] := by simp [FDI.lexDecls, hcode, ReactCounter.onClickFunc, Func.info]
  have e1 : d.env ≠ s.envs.size := Nat.ne_of_lt hG
  have e1' : s.envs.size ≠ d.env := Ne.symm e1
  have hpn' : ReactCounter.onClickFunc.info.fdi.paramNames = #[] := rfl
  have hv' : ReactCounter.onClickFunc.info.fdi.varNames = #[] := rfl
  have hlx : ReactCounter.onClickFunc.info.fdi.hasLexical = false := rfl
  have e4 : d.env < s.envs.size + 1 := Nat.lt_succ_of_lt hG
  have has : ReactCounter.onClickFunc.isAsync = false := rfl
  rw [body_eq]
  simp only [body]
  js_until [] [e1, e1', e4, has, hG, hGe, hGn, hGnv, hGs, hGsv, hSF, hpn, hv, hl, hpn', hv', hlx, FDI.lexDecls, FDI.fdiCtx, Sem.inner]
  have hSF1 : SF < (arrowCallState s fo d args).heap.size := by simpa using hSF
  have hSFk1 : ((arrowCallState s fo d args).objEntry SF).kind = .bound DSS .null #[.obj F, .obj Qo] := by
    simpa using hSFk
  refine ⟨by simp only [CallableC, js_simp]; exact ⟨hSF, by rw [hSFk]; trivial⟩, ?_⟩
  refine wp_callBound hSF1 hSFk1 (by simp; omega) ?_
  have hargs : (#[Value.obj F, .obj Qo] ++ #[].push (Value.num (numberBinOp .add v (F64.fin false 4503599627370496 (-52))))) =
      #[.obj F, .obj Qo, .num (numberBinOp .add v (F64.fin false 4503599627370496 (-52)))] := rfl
  rw [hargs]
  refine wp_mono (hD _ _ ?fr (by simp; omega)) fun r w h' q => ⟨w, q, frame_restore (frame_refl _ _) s⟩
  exact frame_extend (fp2 := {}) (frame_refl _ _) (frame_withFuel (frame_arrowCallState (frame_refl _ _) _ _ _) _)
    rfl rfl (fun _ => rfl)

end

end ReactOnClick

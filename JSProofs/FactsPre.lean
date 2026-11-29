import Lean

/-!
# A theorem's premises as one predicate (`facts_pre T keeping x₁ …`)

For a theorem `T : ∀ xs, p₁ → … → pₖ → C` (its binders `xs`, its premises the binders whose types are propositions),
`facts_pre T keeping x₁ …` declares

- `T.PreAll xs : Prop`, the premises' conjunction, over all of `T`'s non-proof binders;
- `T.ofPreAll : ∀ xs, T.PreAll xs → C`;
- `T.Pre ks : Prop`, `T.PreAll` with every binder but the kept ones `ks` (and those their types name) quantified
  existentially;

A run from `T.Pre` takes the witnesses and applies `T.ofPreAll`; a theorem that unpacks the thousands of existentials
generically is left out (the kernel checks such a term slowly, and a proof across runs builds its witnesses explicitly).
Thousands of binders nest deep: use it under `set_option maxRecDepth 200000`.

What an inductive invariant across runs of `T` starts from: `T.Pre` of a run's state (kept: the state and the host's),
from which `T.ofPreAll` gives `T`'s conclusion once its witnesses are taken.
-/

namespace Logic.FactsPre
open Lean Meta Elab Command

/-- `facts_pre T keeping x₁ …`: see the module's doc. -/
elab "facts_pre " id:ident " keeping" ks:ident+ : command => liftTermElabM do
  let n ← realizeGlobalConstNoOverloadWithInfo id
  let keep := ks.map (·.getId)
  let ci ← getConstInfo n
  let lps := ci.levelParams.map mkLevelParam
  forallTelescope ci.type fun xs concl => do
    let mut props : Array Expr := #[]
    let mut vars : Array Expr := #[]
    for x in xs do
      if ← isProp (← inferType x) then props := props.push x else vars := vars.push x
    for k in keep do
      unless ← vars.anyM (fun v => return (← v.fvarId!.getUserName) == k) do throwError "{n}: no binder {k} to keep"
    let tys ← props.mapM fun p => inferType p
    if tys.isEmpty then throwError "{n}: no premises"
    let conj := tys.pop.foldr (fun t acc => mkAnd t acc) tys.back!
    -- `PreAll vars`
    let allN := n ++ `PreAll
    addDecl (.defnDecl (mkDefinitionValEx allN ci.levelParams (← mkForallFVars vars (mkSort .zero))
      (← mkLambdaFVars vars conj) .abbrev .safe []))
    let allApp := mkAppN (mkConst allN lps) vars
    -- `ofPreAll : ∀ vars, PreAll vars → concl`: the premises as the conjunction's projections
    let (ty, val) ← withLocalDeclD `hpre allApp fun hpre => do
      let mut cur := hpre
      let mut prfs : Array Expr := #[]
      for i in [:props.size] do
        if i + 1 == props.size then prfs := prfs.push cur
        else
          prfs := prfs.push (mkProj ``And 0 cur)
          cur := mkProj ``And 1 cur
      let args := xs.map fun x => match props.findIdx? (· == x) with
        | some i => prfs[i]!
        | none => x
      return (← mkForallFVars (vars.push hpre) concl,
        ← mkLambdaFVars (vars.push hpre) (mkAppN (mkConst n lps) args))
    addDecl (.thmDecl { name := n ++ `ofPreAll, levelParams := ci.levelParams, type := ty, value := val })
    -- `Pre ks := ∃ others, PreAll vars`
    -- (and every binder a kept one's type names: `h : σ` keeps `σ`)
    -- (the first binder of each kept name: a long theorem reuses names)
    let mut keepSet : Array Expr := #[]
    for k in keep do
      if let some v ← vars.findM? (fun v => return (← v.fvarId!.getUserName) == k) then keepSet := keepSet.push v
    let mut changed := true
    while changed do
      changed := false
      for v in vars do
        if keepSet.contains v then continue
        if ← keepSet.anyM (fun k => do return (← inferType k).containsFVar v.fvarId!) then
          keepSet := keepSet.push v; changed := true
    let kept := vars.filter (keepSet.contains ·)
    let others := vars.filter (!keepSet.contains ·)
    let body ← others.foldrM (fun x acc => do mkAppM ``Exists #[← mkLambdaFVars #[x] acc]) allApp
    addDecl (.defnDecl (mkDefinitionValEx (n ++ `Pre) ci.levelParams (← mkForallFVars kept (mkSort .zero))
      (← mkLambdaFVars kept body) (.regular 0) .safe []))
    logInfo m!"facts_pre: {n}.Pre over {kept.size} kept binders, {others.size} quantified, {props.size} premises"

end Logic.FactsPre

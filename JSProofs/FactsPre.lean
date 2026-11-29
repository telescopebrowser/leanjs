import Lean

/-!
# A theorem's premises as one predicate (`facts_pre T keeping x₁ …`)

For a theorem `T : ∀ xs, p₁ → … → pₖ → C` (its binders `xs`, its premises the binders whose types are propositions),
`facts_pre T keeping x₁ …` declares

- `T.PreAll xs : Prop`, the premises' conjunction, over all of `T`'s non-proof binders;
- `T.ofPreAll : ∀ xs, T.PreAll xs → C`;
- `T.W ks`, a structure with a field per binder but the kept ones `ks` (and those their types name), and
  `T.PreW ks w`, `T.PreAll` with those binders `w`'s fields;
- `T.Pre ks : Prop := ∃ w, T.PreW ks w`;
- `T.ofPreW : ∀ ks w, T.PreW ks w → C`, `C` for `w`'s fields; when `C` is a `WP`, `T.Post ks w` its postcondition;

A run from `T.Pre` takes the one witness `w` and applies `T.ofPreW`. (Thousands of nested existentials instead: a
theorem unpacking them is too slow for the kernel, an hour at 7.5 GB for `counter_top`'s 4536.) The structure's
projections are cheap only while no field's type names another field, which `facts_pre` checks.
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
    let mut keepSet : Array Expr := #[]
    -- (of the binders named `k`, the one `T`'s conclusion names, else the first: a long theorem reuses names)
    for k in keep do
      let named ← vars.filterM (fun v => return (← v.fvarId!.getUserName) == k)
      match named.find? (fun v => concl.containsFVar v.fvarId!) <|> named[0]? with
      | some v => keepSet := keepSet.push v
      | none => pure ()
    let mut changed := true
    while changed do
      changed := false
      for v in vars do
        if keepSet.contains v then continue
        if ← keepSet.anyM (fun k => do return (← inferType k).containsFVar v.fvarId!) then
          keepSet := keepSet.push v; changed := true
    let kept := vars.filter (keepSet.contains ·)
    let others := vars.filter (!keepSet.contains ·)
    -- (the witnesses as one structure `W ks`, a field per quantified binder: its projections are cheap for the kernel
    -- only while no field's type names another field, checked here)
    let otherIds := others.map (·.fvarId!)
    for x in others do
      let ty ← inferType x
      if otherIds.any (fun i => i != x.fvarId! && ty.containsFVar i) then
        throwError "{n}: the quantified binder {← x.fvarId!.getUserName} has a type naming another quantified binder"
    let mut lvl : Level := levelOne
    for x in others do lvl := mkLevelMax' lvl (← getLevel (← inferType x))
    lvl := lvl.normalize
    let wN := n ++ `W
    let wTy ← mkForallFVars kept (mkSort lvl)
    let wApp := mkAppN (mkConst wN lps) kept
    let ctorTy ← mkForallFVars kept (← mkForallFVars others wApp)
    addDecl (.inductDecl ci.levelParams kept.size [⟨wN, wTy, [⟨wN ++ `mk, ctorTy⟩]⟩] false)
    -- `PreW ks w := PreAll vars`, each quantified binder `w`'s field
    let (preWTy, preWVal, ofTy, ofVal) ← withLocalDeclD `w wApp fun w => do
      let args := vars.map fun v => match others.idxOf? v with
        | some i => Expr.proj wN i w
        | none => v
      let body := mkAppN (mkConst allN lps) args
      let concl' := concl.replaceFVars others (others.mapIdx fun i _ => Expr.proj wN i w)
      -- (`Post ks w`: a `WP` conclusion's postcondition, `w`'s fields for the quantified binders)
      if concl'.isAppOf `Logic.WP then
        let post := concl'.appArg!
        addDecl (.defnDecl (mkDefinitionValEx (n ++ `Post) ci.levelParams (← mkForallFVars (kept.push w) (← inferType post))
          (← mkLambdaFVars (kept.push w) post) (.regular 0) .safe []))
      let preWApp := mkAppN (mkConst (n ++ `PreW) lps) (kept.push w)
      withLocalDeclD `hw preWApp fun hw => do
        return (← mkForallFVars (kept.push w) (mkSort .zero), ← mkLambdaFVars (kept.push w) body,
          ← mkForallFVars (kept.push w) (← mkArrow preWApp concl'),
          ← mkLambdaFVars ((kept.push w).push hw) (mkApp (mkAppN (mkConst (n ++ `ofPreAll) lps) args) hw))
    addDecl (.defnDecl (mkDefinitionValEx (n ++ `PreW) ci.levelParams preWTy preWVal (.regular 0) .safe []))
    addDecl (.thmDecl { name := n ++ `ofPreW, levelParams := ci.levelParams, type := ofTy, value := ofVal })
    -- `Pre ks := ∃ w, PreW ks w`
    let preBody ← withLocalDeclD `w wApp fun w => do
      mkAppM ``Exists #[← mkLambdaFVars #[w] (mkAppN (mkConst (n ++ `PreW) lps) (kept.push w))]
    addDecl (.defnDecl (mkDefinitionValEx (n ++ `Pre) ci.levelParams (← mkForallFVars kept (mkSort .zero))
      (← mkLambdaFVars kept preBody) (.regular 0) .safe []))
    logInfo m!"facts_pre: {n}.Pre over {kept.size} kept binders, {others.size} quantified, {props.size} premises"

end Logic.FactsPre

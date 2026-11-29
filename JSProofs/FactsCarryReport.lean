import JSProofs.FactsForm

/-!
# What a click carries to the next (`#carry_report T`)

For a theorem `T` whose premises are start facts (`Facts.holds L s`, as `facts_top` declares them) and whose conclusion
states frames between the states it names: the frames are collected (through `∧`, `∃`, `λ`, `WP` posts and `…Post`
abbreviations), a path of them from `s` to the post's state composed, and `L` carried through it. The facts kept hold
after the run by the frame alone; the others, by kind, are what the run's post must give back for an invariant that
holds again (or facts on objects the carry cannot tell from the footprint's). A diagnostic: run it in a scratch file,
`import JSProofs.ReactTopMicro` and `#carry_report microtask_top`.
-/

namespace Logic.FactsCarry
open Lean Meta Elab Command

/-- Walks the worklist (through ∧, ∃, λ, WP posts, `…Post` abbreviations), every binder opened and kept in scope,
collecting the frames; `k` gets them and the WP post's state binder. -/
partial def walk (es : List Expr) (acc : Array Expr) (fin : Option Expr) (k : Array Expr → Option Expr → TermElabM Unit)
    (fuel : Nat := 4000) : TermElabM Unit := do
  match es, fuel with
  | [], _ | _, 0 => k acc fin
  | e :: rest, fuel + 1 =>
    let e := e.headBeta
    if e.isAppOfArity ``Logic.Frame 3 || e.isAppOfArity ``Logic.Facts.holds 2 then
      if e.hasLooseBVars then walk rest acc fin k fuel else walk rest (acc.push e) fin k fuel
    else if e.isAppOfArity `ReactFacts.PropIs 4 && !e.hasLooseBVars then
      -- (a property a post states as `PropIs w o k v`: the fact `propP o k (∃ e c, · = some (.data v true e c))`)
      let w := e.getArg! 0; let o := e.getArg! 1; let key := e.getArg! 2; let v := e.getArg! 3
      let P ← withLocalDeclD `r (← mkAppM ``Option #[mkConst ``ES.Property]) fun r => do
        let body ← withLocalDeclD `e (mkConst ``Bool) fun e1 => withLocalDeclD `c (mkConst ``Bool) fun c1 => do
          let d := mkAppN (mkConst ``ES.Property.data) #[v, mkConst ``Bool.true, e1, c1]
          let eq ← mkEq r (← mkAppM ``Option.some #[d])
          mkAppM ``Exists #[← mkLambdaFVars #[e1] (← mkAppM ``Exists #[← mkLambdaFVars #[c1] eq])]
        mkLambdaFVars #[r] body
      let f := mkApp3 (mkConst ``Logic.Fact.propP) o (← mkAppM ``ES.PropKey.str #[key]) P
      let L ← mkListLit (mkConst ``Logic.Fact) [f]
      walk rest (acc.push (mkApp2 (mkConst ``Logic.Facts.holds) L w)) fin k fuel
    else if e.isAppOfArity ``And 2 then walk (e.appFn!.appArg! :: e.appArg! :: rest) acc fin k fuel
    else if e.isAppOfArity ``Exists 2 then walk (e.appArg! :: rest) acc fin k fuel
    else if e.isAppOf ``Logic.WP then
      -- the post `fun v w h => …`: `w` the final state
      match e.appArg! with
      | .lam n1 t1 (.lam n2 t2 (.lam n3 t3 b _) _) _ =>
        withLocalDeclD n1 t1 fun v => withLocalDeclD n2 (t2.instantiate1 v) fun w =>
          withLocalDeclD n3 ((t3.instantiate1 v).instantiate1 w) fun h =>
            walk ((b.instantiate #[h, w, v]) :: rest) acc (some w) k fuel
      | _ => walk rest acc fin k fuel
    else match e with
      | .lam n ty b _ => withLocalDeclD n ty fun x => walk (b.instantiate1 x :: rest) acc fin k fuel
      | _ =>
        if let .const c _ := e.getAppFn then
          if c.toString.endsWith "Post" then
            if let some e2 ← unfoldDefinition? e then return ← walk (e2 :: rest) acc fin k fuel
        walk rest acc fin k fuel

def factTag (f : Expr) : MetaM String := do
  let f ← whnfR f
  let c := f.getAppFn.constName?.getD .anonymous
  if c == ``Logic.Fact.prop || c == ``Logic.Fact.propP then
    let k := toString (← ppExpr (f.getArg! 1))
    return s!"prop {(k.replace "ES.PropKey.str (ES.JSStr.ofString " "").replace ")" ""}"
  if c == ``Logic.Fact.bind then return s!"bind {← ppExpr (f.getArg! 2)}"
  return (c.toString.replace "Logic.Fact." "")

/-- A list term's elements, reduced (`whnfD`, as far as `List.cons`): a footprint's entries. -/
partial def listOf (l : Expr) (acc : Array Expr := #[]) (fuel : Nat := 20000) : MetaM (Array Expr) := do
  if fuel == 0 then return acc
  let l ← whnfD l
  if l.isAppOfArity ``List.cons 3 then listOf l.appArg! (acc.push l.appFn!.appArg!) (fuel - 1) else return acc

/-- A pair's components, reduced. -/
def pairOf (p : Expr) : MetaM (Option (Expr × Expr)) := do
  let p ← whnfD p
  unless p.isAppOfArity ``Prod.mk 4 do return none
  return some (← instantiateMVars p.appFn!.appArg!, ← instantiateMVars p.appArg!)

/-- Two keys the same: syntactically, else by reducible definitional equality. -/
def sameKey (a b : Expr) : MetaM Bool := do
  if a == b then return true
  withNewMCtxDepth (withReducible (isDefEq a b))

/-- Why a dropped fact is not carried, against the footprint's entries: `written` (an entry on its object and key, its
binding), `distinct?` (an entry with its key on another object: a distinctness the carry lacks), `objAll` (a whole-object
fact on an object with an entry), `other`. -/
def whyDropped (f : Expr) (props binds : Array (Expr × Expr)) : MetaM String := do
  let f ← whnfR f
  let c := f.getAppFn.constName?.getD .anonymous
  if c == ``Logic.Fact.prop || c == ``Logic.Fact.propP then
    let o ← instantiateMVars (f.getArg! 0)
    let k ← instantiateMVars (f.getArg! 1)
    let mut other := false
    let mut varKey := false
    for (o', k') in props do
      if ← sameKey k k' then
        if o' == o then return "written"
        other := true
      -- (an entry whose key is a variable, React's `__reactProps$…` on the DOM node: apart only by its object)
      else if k'.hasFVar && o' != o then varKey := true
    return if other then "distinct?" else if varKey then "distinct? (variable key)" else "other"
  if c == ``Logic.Fact.bind then
    let e ← instantiateMVars (f.getArg! 0)
    let x ← instantiateMVars (f.getArg! 2)
    let mut other := false
    for (e', x') in binds do
      if ← sameKey x x' then
        if e' == e then return "written"
        other := true
    return if other then "distinct?" else "other"
  if c == ``Logic.Fact.objP then
    let o ← instantiateMVars (f.getArg! 0)
    if props.any (·.1 == o) then return "objAll" else return "distinct?"
  return "other"

def carryReport (n : Name) (distinct : Bool) : TermElabM Unit := do
  let ci ← getConstInfo n
  forallTelescope ci.type fun xs concl => do
    if distinct then
      Logic.FactsForm.topNeAllow.set (some (xs.map (·.fvarId!)))
      Logic.FactsForm.topNes.set #[]
    let some s ← xs.findM? (fun x => return (← x.fvarId!.getUserName) == `s) | throwError "no s"
    let some hX ← xs.findM? (fun x => return (← inferType x).isAppOfArity ``Logic.Facts.holds 2) | throwError "no hX"
    let L := (← inferType hX).appFn!.appArg!
    let some elems ← Logic.FactsForm.listElems L 4096 | throwError "facts not a list"
    walk [concl] #[] none fun frames fin => do
      let some w := fin | throwError "no final state"
      let factLists := frames.filter (·.isAppOfArity ``Logic.Facts.holds 2)
      let frames := frames.filter (·.isAppOfArity ``Logic.Frame 3)
      logInfo m!"{frames.size} frames; final state {w}"
      let edges := frames.map fun f => (f, f.appFn!.appArg!, f.appArg!)
      -- a path s → w (breadth first over the frames' sources and targets)
      let mut seen : Array Expr := #[s]
      let mut via : Array (Option (Nat × Nat)) := #[none]
      let mut i := 0
      let mut found : Option Nat := none
      while i < seen.size && found.isNone do
        for j in [:edges.size] do
          let (_, a, b) := edges[j]!
          if a == seen[i]! && !seen.contains b then
            seen := seen.push b; via := via.push (some (j, i))
            if b == w then found := some (seen.size - 1)
        i := i + 1
      logInfo m!"states reached from s: {seen.toList}"
      let some fi := found | throwError "no path from s to the final state"
      let mut path : Array Nat := #[]
      let mut cur := fi
      for _ in [:seen.size] do
        match via[cur]! with
        | some (j, p) => path := path.push j; cur := p
        | none => break
      let pathR := path.reverse
      logInfo m!"path: {pathR.size} frames"
      let tys := pathR.map fun j => edges[j]!.1
      withLocalDeclsDND (tys.map fun t => (`hF, t)) fun hs => do
        let mut pf := hs[0]!
        for h in hs.extract 1 hs.size do pf ← mkAppM ``Logic.frame_trans #[pf, h]
        let (L2, _, nk, ne) ← Logic.FactsForm.carry hX pf
        let some kept ← Logic.FactsForm.listElems L2 4096 | throwError "kept not a list"
        let mut drop : Std.HashMap String Nat := {}
        -- (the composed footprint's entries)
        let fp := (← whnfR (← inferType pf)).appFn!.appFn!.appArg!
        let props ← ((do (← listOf (← mkAppM ``Logic.Footprint.props #[fp])).filterMapM pairOf) : MetaM _)
        let binds ← ((do (← listOf (← mkAppM ``Logic.Footprint.binds #[fp])).filterMapM pairOf) : MetaM _)
        let mut why : Std.HashMap String (Std.HashMap String Nat) := {}
        for f in elems do
          unless kept.contains f do
            let t ← factTag f
            drop := drop.insert t (drop.getD t 0 + 1)
            let r ← whyDropped f props binds
            let m := why.getD r {}
            why := why.insert r (m.insert t (m.getD t 0 + 1))
        let sorted := drop.toArray.qsort (fun a b => a.2 > b.2)
        logInfo m!"CARRY: {nk} of {ne} start facts kept through the click; dropped by kind ({ne - nk}): {sorted.toList.take 100}"
        logInfo m!"footprint: {props.size} property entries, {binds.size} binding entries"
        for (r, m) in why.toList do
          let n := m.fold (fun a _ v => a + v) 0
          let srt := m.toArray.qsort (fun a b => a.2 > b.2)
          logInfo m!"WHY {r} ({n}): {srt.toList.take 60}"
        -- the conclusion's own facts carried to the end: which written start facts they restate (a fact on the same
        -- object and key)
        let reach (a : Expr) : Option (Array Nat) := Id.run do
          let mut seen : Array Expr := #[a]
          let mut via : Array (Option (Nat × Nat)) := #[none]
          let mut i := 0
          let mut found : Option Nat := if a == w then some 0 else none
          while i < seen.size && found.isNone do
            for j in [:edges.size] do
              let (_, x, y) := edges[j]!
              if x == seen[i]! && !seen.contains y then
                seen := seen.push y; via := via.push (some (j, i))
                if y == w then found := some (seen.size - 1)
            i := i + 1
          let some fi := found | return none
          let mut path : Array Nat := #[]
          let mut cur := fi
          for _ in [:seen.size] do
            match via[cur]! with
            | some (j, q) => path := path.push j; cur := q
            | none => break
          return some path.reverse
        let mut endFacts : Array Expr := #[]
        let mut nLists := 0
        for fl0 in factLists do
          let X := fl0.appArg!
          let some path := reach X | logInfo m!"no path from {X}"; continue
          -- (the list unfolded: a post's `PL` is a definition)
          let L0 ← whnfD fl0.appFn!.appArg!
          let fl := mkApp2 (mkConst ``Logic.Facts.holds) L0 X
          nLists := nLists + 1
          let some fs ← Logic.FactsForm.listElems L0 4096 | logInfo m!"list at {X} not a list"; continue
          logInfo m!"list at {X}: {fs.size} facts, path {path.size} frames"
          if path.isEmpty then endFacts := endFacts ++ fs; continue
          let tys := path.map fun j => edges[j]!.1
          let r ← withLocalDeclsDND ((tys.push fl).map fun t => (`h, t)) fun hs2 => do
            let mut pf2 := hs2[0]!
            for h in (hs2.extract 1 (hs2.size - 1)) do pf2 ← mkAppM ``Logic.frame_trans #[pf2, h]
            let (L3, _, _, _) ← Logic.FactsForm.carry hs2.back! pf2
            let kept3 := (← Logic.FactsForm.listElems L3 4096).getD #[]
            -- (why the others are not carried, against this path's footprint)
            let fp3 := (← whnfR (← inferType pf2)).appFn!.appFn!.appArg!
            let props3 ← ((do (← listOf (← mkAppM ``Logic.Footprint.props #[fp3])).filterMapM pairOf) : MetaM _)
            let binds3 ← ((do (← listOf (← mkAppM ``Logic.Footprint.binds #[fp3])).filterMapM pairOf) : MetaM _)
            let mut why3 : Std.HashMap String (Std.HashMap String Nat) := {}
            for f in fs do
              unless kept3.contains f do
                let r ← whyDropped f props3 binds3
                let t ← factTag f
                let m := why3.getD r {}
                why3 := why3.insert r (m.insert t (m.getD t 0 + 1))
            for (r, m) in why3.toList do
              logInfo m!"  {X} → end, {r}: {(m.toArray.qsort (fun a b => a.2 > b.2)).toList.take 40}"
            pure kept3
          endFacts := endFacts ++ r
        let place (f : Expr) : TermElabM (Option (Name × Expr × Expr)) := do
          let f ← whnfR f
          let c := f.getAppFn.constName?.getD .anonymous
          if c == ``Logic.Fact.prop || c == ``Logic.Fact.propP then
            return some (`prop, ← instantiateMVars (f.getArg! 0), ← instantiateMVars (f.getArg! 1))
          if c == ``Logic.Fact.bind then
            return some (`bind, ← instantiateMVars (f.getArg! 0), ← instantiateMVars (f.getArg! 2))
          return none
        let endPlaces ← endFacts.filterMapM place
        let mut restated : Std.HashMap String Nat := {}
        let mut missing : Std.HashMap String Nat := {}
        for f in elems do
          unless kept.contains f do
            if (← whyDropped f props binds) != "written" then continue
            let some (c, o, k) ← place f | continue
            let t ← factTag f
            let mut hit := false
            for (c', o', k') in endPlaces do
              if c == c' && o == o' then
                if ← sameKey k k' then hit := true; break
            if hit then restated := restated.insert t (restated.getD t 0 + 1)
            else
              let t2 := s!"{t} @ {← ppExpr o}"
              missing := missing.insert t2 (missing.getD t2 0 + 1)
        let nR := restated.fold (fun a _ v => a + v) 0
        let nM := missing.fold (fun a _ v => a + v) 0
        logInfo m!"POST: {endFacts.size} facts at the end from {nLists} of the conclusion's {factLists.size} lists; written start facts restated {nR}, not {nM}"
        logInfo m!"NOT RESTATED: {(missing.toArray.qsort (fun a b => a.2 > b.2)).toList.take 80}"

/-- `#carry_report T`: what `T`'s run carries by its frames, why the rest is not, which its post restates. -/
elab "#carry_report " id:ident : command => liftTermElabM (carryReport id.getId false)

/-- `#carry_report_distinct T`: the same, the carry allowed to assume two of `T`'s binders distinct (as `facts_top`'s
distinct-object premises do; their number is reported). -/
elab "#carry_report_distinct " id:ident : command => liftTermElabM do
  carryReport id.getId true
  logInfo m!"DISTINCT: {(← Logic.FactsForm.topNes.get).size} distinctness premises assumed"
  Logic.FactsForm.topNeAllow.set none

end Logic.FactsCarry

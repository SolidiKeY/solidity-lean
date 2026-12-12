import Solidity.Calculus.LeafExport.State

/-!
# `sol_export`: a leaf as a plain Lean goal

After `sol_prove` a leaf is a sequent `H ⊢ φ` with no modality left.
`sol_export` turns it into an ordinary Lean goal over `Int`, `Nat`, `Bool`
and functions between them, with no `Fml`, `State` or `Storage` left, so
`omega`, `grind`, `bv_decide` and hand lemmas apply to it directly:

1. the leaf read as `Fml.Valid (H.wrap φ)` (`sol_leaf_keep`, that is
   `Proves.closeValid`), unwrapped in a typed state and evaluated
   (`sol_close_unwrap_th; intro σ; sol_close_eval; sol_close_landed`).
   The closer's heavier passes (`sol_close_facts`, `sol_close_reads`) are
   not run: they exceed the heartbeat budget on most benchmark leaves;
2. each landed write `st'.find r = some v` read as an equation of integers
   (`LeafExport.rdU_of_find`, `rdI_of_find`);
3. each `uint` read named: a root slot `rdU st r`, a slot of a `uint`-keyed
   mapping `m1 st r h a`, of a two-level one `m2 st r h a b`
   (`Calculus/LeafExport/Reads.lean`);
4. each frame hypothesis instantiated with `frame_root`, `frame_m1`,
   `frame_m2`, its side condition (`Theory.diverges`) simplified to
   disequalities of keys, and each read's range recalled;
5. the range of every typed value read as an integer (`x.val`, and the
   value `v` of every `⟨v, h⟩` a checked operation wrote) recalled, and
   defaults and in-range conversions read as integers (`dflt_uint_val`,
   `uintOf_val_ite`);
6. every closed subterm of plain type that reads the state (a mapping as a
   function `Int → Int`, a slot or a transaction field as an `Int`)
   generalized to a fresh variable named after its root, and the state and
   every hypothesis that still mentions it cleared;
7. duplicate hypotheses, and variables only their own range mentions,
   cleared.

Steps 1–5 are equations and instances of hypotheses; steps 6–7 only
strengthen the goal (`generalize`, `clear`).  The proof the exported goal
receives is therefore a proof of the leaf, through `sol_leaf_keep`
(`Proves.closeValid`, that is `Proves.closeHolds`), checked by the kernel
like any other tactic proof.

Strengthening can lose what a proof needs: a hypothesis that still reads
the state after step 6 (a struct member, an array length) is cleared, so
an exported goal can be unprovable although the leaf holds.  The count of
such dropped hypotheses is what `#sol_export_measure` reports.

`sol_export` fails, leaving the goal as it was, when the goal itself still
reads the state after these steps (a struct member, an array slot, a memory
read, a `Fml` or `holds` the evaluation did not unfold): the message names
the heads left.  `sol_export_partial` keeps what it could export instead.
-/
namespace Solidity

/-- `sol_export`: a leaf as a plain Lean goal (`Calculus/LeafExport/Tactic.lean`).
Fails where a state read is left. -/
syntax (name := solExport) "sol_export" : tactic
/-- `sol_export`, keeping whatever could be exported where a state read is left. -/
syntax (name := solExportPartial) "sol_export_partial" : tactic
/-- `sol_export` with every hypothesis reverted: the leaf as one closed
statement over plain values, for `exact` with a theorem proved on its own
(`sol_export?` prints it). -/
syntax (name := solExportRevert) "sol_export_revert" : tactic
/-- `sol_export_revert`, the closed statement printed as a theorem to paste:
its proof is then checked in a declaration of its own. -/
syntax (name := solExportShow) "sol_export?" : tactic
/-- `sol_export_into p`, for `p : ?P` a hypothesis of a statement still to
be chosen: the leaf exported and each goal closed (`sol_export_revert`),
and `p` their proof, so `?P` becomes the conjunction of the closed plain
statements.  With
`def X : (P : Prop) ×' (P → leaf) := by apply PSigma.mk; intro p; …;
sol_export_into p`, `X.1` is the exported statement, proved in a
declaration of its own (a heartbeat budget of its own) and handed back by
`X.2`; nothing is pasted. -/
syntax (name := solExportInto) "sol_export_into " ident : tactic

/-- `sol_plain`: an exported goal split into its conjuncts under every
premise, each closed by `omega` or `grind`.  Fails where one is left. -/
macro "sol_plain" : tactic => `(tactic| (
  repeat' (first | intro _ | apply And.intro)
  all_goals first | omega | grind))

namespace LeafExport
open Lean Meta Elab Tactic

/-- The evaluation: the leaf read in every typed state and evaluated
(`sol_close_eval`), each write named with its landed value and frame, the
landed states opened (`sol_close_landed`).  The
closer's later naming passes (`sol_close_facts`, `sol_close_reads`) are not
run: the export instantiates the frames itself, and on a leaf of two or
more writes those passes alone exceed a declaration's heartbeats. -/
def evaluate : TacticM Unit := do
  let t ← whnfR (← instantiateMVars (← getMainTarget))
  if t.isAppOf ``Proves then evalTactic (← `(tactic| sol_leaf_keep))
  let t ← instantiateMVars (← getMainTarget)
  if t.isAppOf ``Fml.Valid then
    evalTactic (← `(tactic| (sol_close_unwrap_th; intro σ; sol_close_eval)))
  -- the landed states as binders (`CloseS.landedAll_def`), then introduced
  evalTactic (← `(tactic| all_goals (try sol_close_landed); all_goals try intros))

/-- Landed writes as equations, reads named. -/
def nameReads : TacticM Unit := withMainContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    for lem in [``rdU_of_find, ``rdI_of_find] do
      try
        let pf ← mkAppM lem #[d.toExpr]
        let ty ← inferType pf
        let g ← getMainGoal
        let (_, g) ← (← g.assert `hw ty pf).intro1P
        replaceMainGoal [g]
      catch _ => pure ()
  evalTactic (← `(tactic| (
    simp (config := { failIfUnchanged := false }) only
      [LeafExport.read_rdU, LeafExport.read_rdI] at *
    simp (config := { failIfUnchanged := false }) only
      [LeafExport.rdU_m1, LeafExport.rdU_m2, LeafExport.rdU_m1v, LeafExport.rdU_m2v] at *)))

/-- Frames instantiated at every read function, ranges recalled. -/
def instantiateFrames : TacticM Unit := withMainContext do
  let heads ← readHeads
  let mut facts : Array Expr := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    unless (d.type.find? fun x => x.isConstOf ``Theory.diverges).isSome do continue
    let hf := d.toExpr
    for (k, r, h) in heads do
      let lem := if k == ``m1 then ``frame_m1 else if k == ``m2 then ``frame_m2 else ``frame_root
      try facts := facts.push (← mkAppM lem #[hf, r, h]) catch e =>
        if (← getBoolOption `sol_export.debug) then logInfo m!"frame {lem}: {e.toMessageData}"
        pure ()
  let mut g ← getMainGoal
  let mut names : Array Lean.Name := #[]
  for pf in facts do
    let ty ← inferType pf
    let n := Lean.Name.mkSimple s!"hframe_{names.size}"
    let (_, g') ← (← g.assert n ty pf).intro1P
    g := g'
    names := names.push n
  replaceMainGoal [g]
  -- ranges of the read functions on every storage
  withMainContext do
    let mut g ← getMainGoal
    let mut es := #[← instantiateMVars (← getMainTarget)]
    for d in ← getLCtx do
      unless d.isImplementationDetail do es := es.push (← instantiateMVars d.type)
    let mut seen : Array Expr := #[]
    for e in es do
      let rec go (x : Expr) (acc : Array Expr) : Array Expr :=
        let acc :=
          let fn := x.getAppFn
          let n := x.getAppNumArgs
          if (fn.isConstOf ``m1 && n == 4) || (fn.isConstOf ``m2 && n == 4) ||
             ((fn.isConstOf ``rdU || fn.isConstOf ``rdI) && n == 3) then
            if acc.contains x then acc else acc.push x
          else acc
        match x with
        | .app f a => go a (go f acc)
        | .lam _ d b _ | .forallE _ d b _ => go b (go d acc)
        | .letE _ t v b _ => go b (go v (go t acc))
        | .mdata _ s | .proj _ _ s => go s acc
        | _ => acc
      seen := go e seen
    for x in seen do
      let fn := x.getAppFn
      let args := x.getAppArgs
      let lem := if fn.isConstOf ``m1 then ``m1_range else if fn.isConstOf ``m2 then ``m2_range
        else if fn.isConstOf ``rdU then ``rdU_range else ``rdI_range
      let pf ← try some <$> mkAppM lem (args.extract 1 args.size) catch _ => pure none
      if let some pf := pf then
        let (_, g') ← (← g.assert `hrange (← inferType pf) pf).intro1P
        g := g'
    replaceMainGoal [g]
  if names.isEmpty then return
  let locs := names.map mkIdent
  evalTactic (← `(tactic| (
    simp (config := { failIfUnchanged := false, decide := true }) only
        [CloseS.diverges_cons, CloseS.diverges_nil_left, CloseS.diverges_nil_right,
         Semantics.Selector.root.injEq, Semantics.Selector.key.injEq, CloseS.sigma_key_eq,
         Subtype.ext_iff, LeafExport.uint_eq_iff, LeafExport.uint_mk_val, LeafExport.uint_inRange_iff, String.reduceEq, and_imp, true_implies, forall_const,
         reduceCtorEq, not_false_eq_true, not_true_eq_false, true_or, or_true, false_or, or_false,
         or_self, ne_eq] at $locs*)))

/-- Ranges of the transaction's and the locals' typed values read as `Int`s. -/
def valueRanges : TacticM Unit := withMainContext do
  let xs ← stateLocals
  let mut es := #[← instantiateMVars (← getMainTarget)]
  for d in ← getLCtx do
    unless d.isImplementationDetail do es := es.push (← instantiateMVars d.type)
  let mut seen : Array Expr := #[]
  for e in es do
    let rec go (x : Expr) (acc : Array Expr) : Array Expr :=
      let acc :=
        if x.isAppOfArity ``Subtype.val 3 && !x.hasLooseBVars &&
            (x.find? fun y => y.isFVar && xs.contains y.fvarId!).isSome then
          if acc.contains x.appArg! then acc else acc.push x.appArg!
        -- a value built in the leaf: its range proof is a premise (a checked
        -- operation that did not revert) the dropped write would take along
        else if x.isAppOfArity ``Subtype.mk 4 && !x.hasLooseBVars then
          if acc.contains x then acc else acc.push x
        else acc
      match x with
      | .app f a => go a (go f acc)
      | .lam _ d b _ | .forallE _ d b _ => go b (go d acc)
      | .letE _ t v b _ => go b (go v (go t acc))
      | .mdata _ s | .proj _ _ s => go s acc
      | _ => acc
    seen := go e seen
  let mut g ← getMainGoal
  for v in seen do
    for lem in [``uint_range, ``int_range] do
      try
        let pf ← mkAppM lem #[v]
        -- `⟨v, h⟩.val` read as `v`
        let ty := (← instantiateMVars (← inferType pf)).replace fun x =>
          if x.isAppOfArity ``Subtype.val 3 && x.appArg!.isAppOfArity ``Subtype.mk 4 then
            some (x.appArg!.getArg! 2)
          else none
        let (_, g') ← (← g.assert `hrange ty pf).intro1P
        g := g'
      catch _ => pure ()
  replaceMainGoal [g]

/-- Defaults and in-range conversions read as integers (`dflt_uint_val`,
`dflt_int_val`, `uintOf_val_ite`): equations, so nothing is lost. -/
def constants : TacticM Unit := do
  evalTactic (← `(tactic| try simp only [LeafExport.dflt_uint_val, LeafExport.dflt_int_val,
    LeafExport.uintOf_val_ite] at *))

/-- The exported goal tidied, by `clear` only: a hypothesis stated twice
once, and a variable the goal does not mention, with the facts about it
alone, dropped. -/
def tidy : TacticM Unit := withMainContext do
  let mut g ← getMainGoal
  -- duplicates
  let mut seen : Array Expr := #[]
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ← isProp ty do continue
    if seen.contains ty then g ← (try g.clear d.fvarId catch _ => pure g)
    else seen := seen.push ty
  replaceMainGoal [g]
  -- unused variables
  withMainContext do
    let mut g ← getMainGoal
    let target ← instantiateMVars (← getMainTarget)
    let decls := (← getLCtx).decls.toArray.filterMap id |>.filter (!·.isImplementationDetail)
    let data ← decls.filterM fun d => return !(← isProp d.type)
    for x in data do
      if (target.find? (· == x.toExpr)).isSome then continue
      let uses := decls.filter fun d => d.fvarId != x.fvarId && (d.type.find? (· == x.toExpr)).isSome
      let alone := uses.all fun d =>
        !(data.any fun y => y.fvarId != x.fvarId && (d.type.find? (· == y.toExpr)).isSome)
      unless alone do continue
      let s ← saveState
      try
        for d in uses.reverse do g ← g.clear d.fvarId
        g ← g.clear x.fvarId
      catch _ =>
        s.restore; g ← getMainGoal
    replaceMainGoal [g]

/-- The export; the number of hypotheses that read the state and were
dropped (each one a fact the exported goal no longer has). -/
def run (strict : Bool) : TacticM Nat := do
  let saved ← saveState
  let mut out := #[]
  let mut dropped := 0
  for g in ← getGoals do
    setGoals [g]
    evaluate
    for g in ← getGoals do
      setGoals [g]
      nameReads
      instantiateFrames
      valueRanges
      constants
      unless ← getBoolOption `sol_export.debug do
        dropped := dropped + (← generalizeState)
      if (← residual).isNone then tidy
      if strict then
        if let some msg ← residual then
          saved.restore
          throwError "sol_export: {msg}"
      out := out ++ (← getGoals)
  setGoals out.toList
  return dropped

/-- Every hypothesis reverted, in order, each first given a name that
parses (`n`, `n_1`, …; `h`, `h_1`, … for a fact). -/
def revertAll (keep : Array FVarId := #[]) : TacticM Unit := withMainContext do
  let mut g ← getMainGoal
  let mut used : Array Lean.Name := #[]
  let mut fvars := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail || keep.contains d.fvarId then continue
    let base := if ← isProp d.type then `h else d.userName.eraseMacroScopes
    let base := if base.isAnonymous then `x else base
    let mut n := base
    let mut i := 1
    while used.contains n do
      n := base.appendAfter s!"_{i}"; i := i + 1
    used := used.push n
    g ← g.rename d.fvarId n
    fvars := fvars.push d.fvarId
  let (_, g') ← g.revert fvars (preserveOrder := true)
  replaceMainGoal [g']

/-- A closed statement as a theorem header: one binder per line. -/
def showStatement (t : Expr) : MetaM MessageData :=
  forallTelescope t fun xs body => do
    let mut bs := #[]
    for x in xs do
      let d ← x.fvarId!.getDecl
      bs := bs.push s!"    ({d.userName} : {(← ppExpr d.type).pretty 100 6})"
    return m!"theorem _\n{"\n".intercalate bs.toList} :\n    {(← ppExpr body).pretty 100 4} := by\n  grind"


@[tactic solExport] def evalSolExport : Tactic := fun _ => discard <| run true
@[tactic solExportRevert] def evalSolExportRevert : Tactic := fun _ => do
  discard <| run true
  for g in ← getGoals do
    setGoals [g]; revertAll
@[tactic solExportShow] def evalSolExportShow : Tactic := fun stx => do
  discard <| run true
  let mut out := #[]
  let mut gs := #[]
  for g in ← getGoals do
    setGoals [g]; revertAll
    let g ← getMainGoal
    out := out.push (← g.withContext do showStatement (← instantiateMVars (← g.getType)))
    gs := gs.push g
  setGoals gs.toList
  logInfoAt stx (MessageData.joinSep out.toList "\n\n")
@[tactic solExportInto] def evalSolExportInto : Tactic := fun stx => do
  let h ← withMainContext do getFVarId stx[1]
  -- the main goal only: `?P` itself may be among the goals
  let main :: rest ← getGoals | throwError "sol_export_into: no goal"
  setGoals [main]
  discard <| run true
  let mut gs := #[]
  for g in ← getGoals do
    setGoals [g]; revertAll #[h]; gs := gs.push (← getMainGoal)
  if gs.isEmpty then throwError "sol_export_into: the evaluation closed the leaf"
  -- `?P` is the conjunction of the closed statements, each goal one projection
  let tys ← gs.mapM fun g => do instantiateMVars (← g.getType)
  let conj := tys.pop.foldr (fun t acc => mkAnd t acc) tys.back!
  let hE := mkFVar h
  gs[0]!.withContext do
    unless ← isDefEq (← inferType hE) conj do
      throwError "sol_export_into: {hE} is not a statement to choose"
    let mut pf := hE
    for i in [0:gs.size] do
      let g := gs[i]!
      if i + 1 == gs.size then g.assign pf
      else
        g.assign (← mkAppM ``And.left #[pf])
        pf ← mkAppM ``And.right #[pf]
  setGoals (← rest.filterM fun g => return !(← g.isAssigned))
@[tactic solExportPartial] def evalSolExportPartial : Tactic := fun _ => discard <| run false

end LeafExport
end Solidity

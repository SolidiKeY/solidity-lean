import Solidity.Calculus.LeafExport.Reads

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
namespace Solidity.LeafExport

open Lean Meta Elab Tactic

register_option sol_export.debug : Bool := {
  defValue := false
  descr := "debugging: report each frame hypothesis `sol_export` could not instantiate, and stop before the state is generalized and cleared"
}

/-- A type the exported goal may mention: `Int`, `Nat`, `Bool`, and
functions between them. -/
partial def plainType (e : Expr) : Bool :=
  match e.consumeMData with
  | .const n _ => n == ``Int || n == ``Nat || n == ``Bool
  | .forallE _ d b _ => !b.hasLooseBVars && plainType d && plainType b
  | _ => false

/-- A local of a type the exported goal may not mention (a state, a
storage, a typed value): what the export removes. -/
def stateLocal (d : LocalDecl) : MetaM Bool := do
  if d.isImplementationDetail then return false
  let ty ← instantiateMVars d.type
  if ← isProp ty then return false
  if plainType ty then return false
  -- a sort or a type former (`Ty`, `Contract`) is not state
  if (← whnfR ty).isSort then return false
  return true

/-- The state locals of the current goal. -/
def stateLocals : TacticM (Array FVarId) := withMainContext do
  let mut out := #[]
  for d in ← getLCtx do
    if ← stateLocal d then out := out.push d.fvarId
  return out

/-- A closed term of plain type that mentions one of `xs`. -/
def plainState (xs : Array FVarId) (e : Expr) : MetaM Bool := do
  if e.hasLooseBVars || e.isFVar then return false
  unless (e.find? fun x => x.isFVar && xs.contains x.fvarId!).isSome do return false
  let ty ← try some <$> (instantiateMVars (← inferType e)) catch _ => pure none
  return ty.any plainType

/-- The smallest closed subterms of `e` of plain type that read one of
`xs` (a slot `rdU st r`, a mapping `m1 st r h`, a field `x.val`): the
atoms the export generalizes.  Arithmetic over them stays. -/
partial def atoms (xs : Array FVarId) (e : Expr) (acc : Array Expr) : MetaM (Array Expr) := do
  let e := e.consumeMData
  let mentions := (e.find? fun x => x.isFVar && xs.contains x.fvarId!).isSome
  if !mentions then return acc
  let fn := e.getAppFn
  if (fn.isConstOf ``m1 || fn.isConstOf ``m2) && e.getAppNumArgs > 4 then
    -- the read function, then its keys
    let args := e.getAppArgs
    let mut acc ← atoms xs (mkAppN fn (args.extract 0 4)) acc
    for a in args.extract 4 args.size do acc ← atoms xs a acc
    return acc
  -- a branch is never an atom, not even partly applied (`ite c` is a plain
  -- function of its arms): its condition is read instead
  let branch := fn.isConstOf ``ite || fn.isConstOf ``dite || fn.isConstOf ``cond
  if !e.hasLooseBVars && !e.isFVar && !branch then
    if ← plainState xs e then
      -- the smallest such term: an argument that is one itself is the atom
      let inner ← e.getAppArgs.anyM fun a => plainState xs a
      if !inner then
        return if acc.contains e then acc else acc.push e
  match e with
  | .app f a => do atoms xs a (← atoms xs f acc)
  | .lam _ d b _ | .forallE _ d b _ => do atoms xs b (← atoms xs d acc)
  | .letE _ t v b _ => do atoms xs b (← atoms xs v (← atoms xs t acc))
  | .proj _ _ s => atoms xs s acc
  | .mdata _ s => atoms xs s acc
  | _ => return acc

/-- A string literal. -/
def strLit? (e : Expr) : Option String :=
  match e.consumeMData with
  | .lit (.strVal s) => some s
  | _ => none

/-- The last component of a name, as a name. -/
def lastName (n : Lean.Name) : Lean.Name :=
  match n with
  | .str _ s => Lean.Name.mkSimple s
  | _ => `x

/-- A readable name for an atom: its root (`allowance`), its last field
(`msgSender`), or `x`. -/
partial def atomName (e : Expr) : MetaM Lean.Name := do
  let e ← instantiateMVars e.consumeMData
  let fn := e.getAppFn
  let args := e.getAppArgs
  if fn.isConstOf ``m1 || fn.isConstOf ``m2 then
    if let some s := args[2]?.bind strLit? then return Lean.Name.mkSimple s
  if fn.isConstOf ``rdU || fn.isConstOf ``rdI then
    if let some ref := args[2]? then
      if ref.getAppFn.isConstOf ``SRef.ofRoot then
        if let some s := ref.getAppArgs[1]?.bind strLit? then return Lean.Name.mkSimple s
  if fn.isConstOf ``Subtype.val then
    if let some s := args[2]? then
      let f := s.consumeMData.getAppFn
      if let .const n _ := f then return lastName n
      if let .proj _ i _ := s.consumeMData then return Lean.Name.mkSimple s!"f{i}"
  if let .const n _ := fn then return lastName n
  return `x

/-- Generalize every atom in the goal and the hypotheses, then clear the
state and what still mentions it. -/
def generalizeAtoms : TacticM Nat := withMainContext do
  let xs ← stateLocals
  if xs.isEmpty then return 0
  let mut found : Array Expr := #[]
  found ← atoms xs (← instantiateMVars (← getMainTarget)) found
  for d in ← getLCtx do
    if d.isImplementationDetail || xs.contains d.fvarId then continue
    found ← atoms xs (← instantiateMVars d.type) found
  -- a hypothesis that reads the state outside every atom cannot become
  -- plain: it is dropped first, so that no dependent proof in it (a range
  -- proof in a written value) blocks generalizing an atom it mentions
  let mut dropped := 0
  let doomed (ty : Expr) : Bool :=
    let r := ty.replace fun x => if found.contains x then some (mkConst ``True) else none
    (r.find? fun x => x.isFVar && xs.contains x.fvarId!).isSome
  let mut g ← getMainGoal
  for d in (← getLCtx).decls.toArray.filterMap id |>.reverse do
    if d.isImplementationDetail || xs.contains d.fvarId then continue
    let ty ← instantiateMVars d.type
    if doomed ty then
      let g' ← (try g.clear d.fvarId catch _ => pure g)
      if g' != g && (← isProp ty) then dropped := dropped + 1
      g := g'
  replaceMainGoal [g]
  -- one atom at a time: an atom a dependent type mentions (an identity a
  -- local's type indexes) stays, and the clearing below drops what reads it
  let mut used : Array Lean.Name := #[]
  for e in found do
    let base ← atomName e
    let mut n := base
    let mut i := 1
    while used.contains n do
      n := base.appendAfter s!"_{i}"; i := i + 1
    let s ← saveState
    try
      withMainContext do
        let hyps ← (← getLCtx).foldlM (init := #[]) fun acc d => do
          if d.isImplementationDetail || xs.contains d.fvarId then return acc
          let ty ← instantiateMVars d.type
          if (ty.find? fun x => x.isFVar && xs.contains x.fvarId!).isSome then return acc.push d.fvarId
          return acc
        -- an atom already generalized under another spelling is no longer there
        let t ← instantiateMVars (← getMainTarget)
        let present ← (pure ((t.find? (· == e)).isSome)) <||> hyps.anyM fun h => do
          return ((← instantiateMVars (← h.getType)).find? (· == e)).isSome
        unless present do throwError "absent"
        let (_, _, g) ← (← getMainGoal).generalizeHyp #[{ expr := e, xName? := n }] hyps
        replaceMainGoal [g]
      used := used.push n
    catch _ => s.restore
  -- clear what still mentions the state, latest first, then the state
  withMainContext do
    let xs ← stateLocals
    let mut g ← getMainGoal
    let mut dropped := dropped
    let decls := (← getLCtx).decls.toArray.filterMap id |>.reverse
    for d in decls do
      if d.isImplementationDetail then continue
      let ty ← instantiateMVars d.type
      if xs.contains d.fvarId || (ty.find? fun x => x.isFVar && xs.contains x.fvarId!).isSome then
        let g' ← (try g.clear d.fvarId catch _ => pure g)
        if g' != g && !xs.contains d.fvarId && (← isProp ty) then dropped := dropped + 1
        g := g'
    replaceMainGoal [g]
    return dropped

/-- `generalizeAtoms` after every premise is introduced: a premise that
reads the state becomes a hypothesis the clearing can drop. -/
def generalizeState : TacticM Nat := do
  evalTactic (← `(tactic| intros))
  generalizeAtoms

/-- The constants an exported goal may not mention. -/
def stateConsts : List Lean.Name :=
  [``Solidity.State, ``Solidity.Storage, ``Solidity.Fml, ``Solidity.holds, ``Solidity.Fml.Valid,
   ``Solidity.SRef, ``Solidity.CloseS.Landed, ``Solidity.CloseS.LandedAll]

/-- The operations through which `e` still reads the state `xs`: the head
of each application that takes a state local, or a projection of one, as
an argument (`Storage.len`, `HRef…`, `rdU` at an array slot). -/
partial def readers (xs : Array FVarId) (e : Expr) (acc : Array Lean.Name) : Array Lean.Name :=
  let isState (a : Expr) : Bool :=
    let rec base (a : Expr) : Expr :=
      match a.consumeMData with
      | .proj _ _ s => base s
      | .app f x => if f.getAppFn.isConst && f.getAppNumArgs ≤ 3 && x.isFVar then x else a
      | a => a
    let b := base a
    b.isFVar && xs.contains b.fvarId!
  let acc :=
    match e.getAppFn with
    | .const c _ =>
      if e.getAppArgs.any isState && !acc.contains c then acc.push c else acc
    | _ => acc
  match e with
  | .app f a => readers xs a (readers xs f acc)
  | .lam _ d b _ | .forallE _ d b _ => readers xs b (readers xs d acc)
  | .letE _ t v b _ => readers xs b (readers xs v (readers xs t acc))
  | .mdata _ s | .proj _ _ s => readers xs s acc
  | _ => acc

/-- The readers, at most four, by their last component. -/
def readersMsg (rs : Array Lean.Name) : String :=
  let names := rs.toList.map (fun n => match n with | .str p s => s!"{p.components.getLast?.getD .anonymous}.{s}" | n => toString n)
  ", ".intercalate (names.take 4)

/-- What of the state the goal still mentions, `none` when it is plain. -/
def residual : TacticM (Option MessageData) := withMainContext do
  let xs ← stateLocals
  let hit (e : Expr) : Bool :=
    (e.find? fun x => (x.isFVar && xs.contains x.fvarId!) ||
      (x.isConst && stateConsts.contains x.constName!)).isSome
  let t ← instantiateMVars (← getMainTarget)
  if hit t then
    let consts := stateConsts.filter fun c => (t.find? (·.isConstOf c)).isSome
    let rs := readers xs t #[]
    return some m!"the goal still reads the state through {readersMsg rs}{if consts.isEmpty then "" else s!" ({consts})"}"
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if xs.contains d.fvarId then return some m!"a state local is left: {d.userName}"
    if hit (← instantiateMVars d.type) then
      return some m!"a hypothesis still reads the state: {d.userName}"
  return none

/-- The read functions the goal and its hypotheses apply: `(head, root,
proof)` for `m1`, `m2`, and `rdU` at a root. -/
def readHeads : TacticM (Array (Lean.Name × Expr × Expr)) := withMainContext do
  let mut out : Array (Lean.Name × Expr × Expr) := #[]
  let mut es := #[← instantiateMVars (← getMainTarget)]
  for d in ← getLCtx do
    unless d.isImplementationDetail do es := es.push (← instantiateMVars d.type)
  for e in es do
    let rec go (x : Expr) (acc : Array (Lean.Name × Expr × Expr)) : Array (Lean.Name × Expr × Expr) :=
      let acc :=
        let fn := x.getAppFn
        let args := x.getAppArgs
        if (fn.isConstOf ``m1 || fn.isConstOf ``m2) && args.size ≥ 4 then
          let k := (fn.constName!, args[2]!, args[3]!)
          if acc.any (fun y => y.1 == k.1 && y.2.1 == k.2.1) then acc else acc.push k
        else if fn.isConstOf ``rdU && args.size ≥ 3 &&
            args[2]!.getAppFn.isConstOf ``SRef.ofRoot && args[2]!.getAppArgs.size ≥ 4 then
          let ra := args[2]!.getAppArgs
          let k := (``frame_root, ra[1]!, ra[3]!)
          if acc.any (fun y => y.1 == k.1 && y.2.1 == k.2.1) then acc else acc.push k
        else acc
      match x with
      | .app f a => go a (go f acc)
      | .lam _ d b _ | .forallE _ d b _ => go b (go d acc)
      | .letE _ t v b _ => go b (go v (go t acc))
      | .mdata _ s | .proj _ _ s => go s acc
      | _ => acc
    out := go e out
  return out

end Solidity.LeafExport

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

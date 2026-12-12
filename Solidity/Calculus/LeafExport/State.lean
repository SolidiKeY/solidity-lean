import Solidity.Calculus.LeafExport.Reads

/-!
# The state of an exported leaf, and what still reads it

The helpers `sol_export` (module `Solidity.Calculus.LeafExport.Tactic`) uses to drop
the state from a leaf: which locals are state (`stateLocals`), the smallest
plain-typed subterms that read it (`atoms`), their generalization to fresh
variables named after their roots (`generalizeAtoms`), what still reads the
state afterwards (`residual`, with the heads named), and the read functions
a leaf applies (`readHeads`).  Everything here only generalizes and clears,
which strengthens a goal.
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


import Solidity.Goals.VerifierPackageIndependent

/-! The plan goal `verifierPackageIndependent`: the snapshot reports no crossing, so the
boundary theorem `closed` and `compiler_outside_or_reported` give the goal. -/

namespace Solidity.Controls.VerifierPackage

/-- The snapshot reports no crossing (kernel-checked). -/
theorem crossings_nil : crossings = [] := by decide

theorem independent : Solidity.Goals.verifierPackageIndependent :=
  ⟨closed, fun name classified isMember => by
    obtain ⟨_, _, listed⟩ := compiler_outside_or_reported name classified isMember
    rw [crossings_nil] at listed
    exact List.not_mem_nil listed⟩

/-! ### Recorded axioms for `#roadmap_goal`

The dependency closure of `independent` holds every generated import table, so
`collectAxioms independent` costs about 600 heartbeat units. `#record_axioms` walks it once,
here, and stores the result as a declaration; the `#roadmap_goal` elaborator below reads that
record instead of walking the closure again in the module that pins the goal.

The record's name ends in a numeric component, which no source declaration can spell, and
`#record_axioms` reads its own record back and compares it with `collectAxioms`. The
elaborator applies `Solidity.Goal.status`'s checks in the same order, to the recorded axioms or,
for a proof without a record, to `collectAxioms` as `status` does, so it rejects the same
axioms, `sorryAx` and `native_decide` (`Lean.ofReduceBool`) uses. Nothing here is precompiled:
`Solidity.Tools.Goal` stays unchanged, so `GoalPinsDeps`' native library is not involved. -/

namespace AxiomRecord

open Lean Meta Elab Command Solidity.Goal

/-- Where `#record_axioms` stores the axioms of `c`. -/
def recordName (c : Name) : Name := .num (c ++ `axiomRecord) 0

/-- The string components of `n`; `none` when it has a numeric one. -/
def components : Name → Option (List String)
  | .anonymous => some []
  | .str p s => (components p).map (· ++ [s])
  | .num .. => none

/-- The strings of a `List String` literal; `none` for any other term. -/
def strings? (e : Expr) : Option (List String) := do
  let (_, es) ← e.listLit?
  es.mapM fun
    | .lit (.strVal s) => some s
    | _ => none

/-- The axioms `#record_axioms` recorded for `c`, read back from its record. -/
def recorded (env : Environment) (c : Name) : Option (Array Name) := do
  let .defnInfo d ← env.find? (recordName c) | none
  let (_, outer) ← d.value.listLit?
  let names ← outer.mapM strings?
  return (names.map fun cs => cs.foldl Name.mkStr .anonymous).toArray

/-- `#record_axioms c`: record `collectAxioms c` for the `#roadmap_goal` checks of `c`. -/
elab "#record_axioms " id:ident : command => do
  let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let axioms ← liftCoreM <| collectAxioms c
  let some cs := axioms.toList.mapM components
    | throwError "#record_axioms: {c} depends on a name with a numeric component"
  liftCoreM <| addDecl <| .defnDecl <| mkDefinitionValEx (recordName c) []
    (toTypeExpr (List (List String))) (toExpr cs) .opaque .safe [recordName c]
  unless recorded (← getEnv) c == some axioms do
    throwError "#record_axioms: the record of {c} does not read back as {axioms}"

/-- `Solidity.Goal.status`, step for step, with a recorded proof's axioms read from its record
and every other proof's from `collectAxioms`, as in `status`. It does not call `status`: that
function is precompiled into `GoalPinsDeps`, and interpreted code here cannot run it. -/
def recordedStatus (e : Entry) : MetaM Status := do
  let env ← getEnv
  if let some (.defnInfo d) := env.find? e.decl then
    if d.value.isConstOf ``Unstated then return .unstated
  let some pi := env.find? e.proof | return .open
  let us := pi.levelParams.map Level.param
  let ty := pi.instantiateTypeLevelParams us
  unless ← withoutModifyingState (isDefEq ty (mkConst e.decl)) do return .mismatch
  let axioms ← match recorded env e.proof with
    | some axioms => pure axioms
    | none => liftM (collectAxioms (m := CoreM) e.proof)
  -- `collectAxioms` in `CoreM` and loops, not `Array.any`: the compiler would otherwise
  -- reuse `status`'s specialisations, which exist only in `GoalPinsDeps`' native code.
  for a in axioms do
    if (mkConst a).isSorry then return .sorried
  if pi matches .axiomInfo _ then return .assumed
  for a in axioms do
    unless a == ``propext || a == ``Classical.choice || a == ``Quot.sound do return .assumed
  return .proved

/-- `#roadmap_goal` as in `Solidity.Tools.Goal`, classifying with `recordedStatus`. It carries
no attribute: a module opts in with a `local command_elab` attribute (the goal's example does),
so other importers keep `Solidity.Tools.Goal`'s elaborator. -/
def roadmapGoal : CommandElab := fun stx => do
  let names ← stx[1].getArgs.mapM fun i => liftCoreM <| realizeGlobalConstNoOverloadWithInfo i
  let es := goalExt.getState (← getEnv)
  for n in names do
    if (es.find? (·.decl == n)).isNone then throwError "#roadmap_goal: {n} carries no @[goal]"
  let needed := (es.filter (names.contains ·.decl)).foldl (fun ns e => ns ++ e.deps) names
  let rs ← liftTermElabM <| (es.filter (needed.contains ·.decl)).mapM fun e =>
    return (e, ← recordedStatus e)
  logInfo (report rs names.contains)

end AxiomRecord

#record_axioms independent

end Solidity.Controls.VerifierPackage

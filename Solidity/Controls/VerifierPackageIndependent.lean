import Solidity.Goals.VerifierPackageIndependent


namespace Solidity.Controls.VerifierPackage

theorem crossings_nil : crossings = [] := by decide

theorem independent : Solidity.Goals.verifierPackageIndependent :=
  ⟨closed, fun name classified isMember => by
    obtain ⟨_, _, listed⟩ := compiler_outside_or_reported name classified isMember
    rw [crossings_nil] at listed
    exact List.not_mem_nil listed⟩


namespace AxiomRecord

open Lean Meta Elab Command Solidity.Goal

def recordName (c : Name) : Name := .num (c ++ `axiomRecord) 0

def components : Name → Option (List String)
  | .anonymous => some []
  | .str p s => (components p).map (· ++ [s])
  | .num .. => none

def strings? (e : Expr) : Option (List String) := do
  let (_, es) ← e.listLit?
  es.mapM fun
    | .lit (.strVal s) => some s
    | _ => none

def recorded (env : Environment) (c : Name) : Option (Array Name) := do
  let .defnInfo d ← env.find? (recordName c) | none
  let (_, outer) ← d.value.listLit?
  let names ← outer.mapM strings?
  return (names.map fun cs => cs.foldl Name.mkStr .anonymous).toArray

elab "#record_axioms " id:ident : command => do
  let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let axioms ← liftCoreM <| collectAxioms c
  let some cs := axioms.toList.mapM components
    | throwError "#record_axioms: {c} depends on a name with a numeric component"
  liftCoreM <| addDecl <| .defnDecl <| mkDefinitionValEx (recordName c) []
    (toTypeExpr (List (List String))) (toExpr cs) .opaque .safe [recordName c]
  unless recorded (← getEnv) c == some axioms do
    throwError "#record_axioms: the record of {c} does not read back as {axioms}"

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
  for a in axioms do
    if (mkConst a).isSorry then return .sorried
  if pi matches .axiomInfo _ then return .assumed
  for a in axioms do
    unless a == ``propext || a == ``Classical.choice || a == ``Quot.sound do return .assumed
  return .proved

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

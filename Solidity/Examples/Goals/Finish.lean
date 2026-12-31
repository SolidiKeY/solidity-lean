import Solidity.Examples.Goals.Finish.Axioms

/-! Check the exact seven-component statement and its proof. -/

namespace Solidity.Goals

open Solidity.Controls.VerifierPackage

-- Classify with the recorded axioms (`Finish/Axioms.lean`).
attribute [local command_elab Solidity.Goal.«command#roadmap_goal_»] AxiomRecord.roadmapGoal

/--
info: proved Solidity.Goals.projectFinished ← Solidity.Finish.project_finished plan fl-finish-line
-/
#guard_msgs in
#roadmap_goal projectFinished

open Lean Elab Command Meta in
#guard_msgs in
run_cmd liftTermElabM do
  let components := #[``headlineIsNoPaymentRevert, ``compilerEndpointCorrect,
    ``lowerLoopsCorrect, ``compilerCorrectCollisionFree, ``runCarriesPanicCodes,
    ``tacletsPartitioned, ``compilerTotal]
  let es := Solidity.Goal.goalExt.getState (← getEnv)
  let some e := es.find? (·.decl == ``projectFinished) | throwError "projectFinished carries no @[goal]"
  unless e.deps == components do throwError "finish-line dependencies changed: {e.deps}"
  unless e.proof == `Solidity.Finish.project_finished do throwError "finish-line theorem renamed"
  for c in components do
    unless es.any (·.decl == c) do throwError "component {c} carries no @[goal]"
  let conj := components.pop.foldr (fun c acc => mkAnd (mkConst c) acc) (mkConst components.back!)
  unless (← getConstInfo ``projectFinished).value! == conj do
    throwError "projectFinished is not the conjunction of its seven components"
  let st ← AxiomRecord.recordedStatus e
  unless st == .proved do throwError "finish line theorem is {st.label}"
  for c in components do
    let some ce := es.find? (·.decl == c) | throwError "component {c} lost"
    let cs ← AxiomRecord.recordedStatus ce
    unless cs == .proved do throwError "finish line claimed with component {c} {cs.label}"

end Solidity.Goals

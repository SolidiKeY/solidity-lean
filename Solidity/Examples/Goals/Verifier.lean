import Solidity.Goals.Verifier
import Solidity.Finish.Calculus
import Solidity.Finish.Verifier

/-! The verifier finish line's pinned checks. `calculusSound` is proved; the
finish line itself is checked for what does not move as components land: its
five registered dependencies, the statement as their conjunction, and status
`proved` now that `Solidity.Finish.verifier_finished` exists, with its axioms pinned. -/

namespace Solidity.Goals

/--
info: proved Solidity.Goals.calculusSound ← Solidity.Finish.calculus_sound plan vf0-verifier-statement
-/
#guard_msgs in
#roadmap_goal calculusSound

/-- The storage and memory taclet list has the twelve taclets the goal names. -/
example : storageMemoryTaclets.length = 12 := rfl

open Lean Elab Command Meta in
#guard_msgs in
run_cmd liftTermElabM do
  let components := #[``calculusSound, ``tacletsPartitioned, ``storageMemoryTacletsClaimed,
    ``intrinsicStorageAccounting, ``intrinsicSessionSemantics]
  let es := Solidity.Goal.goalExt.getState (← getEnv)
  let some e := es.find? (·.decl == ``verifierFinished) | throwError "verifierFinished carries no @[goal]"
  unless e.deps == components do throwError "verifier finish-line dependencies changed: {e.deps}"
  unless e.proof == `Solidity.Finish.verifier_finished do throwError "finish-line theorem renamed"
  for c in components do
    unless es.any (·.decl == c) do throwError "component {c} carries no @[goal]"
  let conj := components.pop.foldr (fun c acc => mkAnd (mkConst c) acc) (mkConst components.back!)
  unless (← getConstInfo ``verifierFinished).value! == conj do
    throwError "verifierFinished is not the conjunction of its five components"
  let st ← Solidity.Goal.status e
  if (← getEnv).contains `Solidity.Finish.verifier_finished then
    unless st == .proved do throwError "verifier finish line theorem is {st.label}"
    for c in components do
      let some ce := es.find? (·.decl == c) | throwError "component {c} lost"
      let cs ← Solidity.Goal.status ce
      unless cs == .proved do throwError "verifier finish line claimed with component {c} {cs.label}"
  else unless st == .open do throwError "verifier finish line reported {st.label} without its theorem"

/--
info: 'Solidity.Finish.verifier_finished' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Solidity.Finish.verifier_finished

end Solidity.Goals

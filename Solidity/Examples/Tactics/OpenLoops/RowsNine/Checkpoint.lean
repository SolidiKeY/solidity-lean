import Solidity.Automation.Certificate.TrackedWalk
import Solidity.Examples.Tactics.OpenLoops

/-!
# Module boundaries for the nine-row walk

The walk of `binomialRowsNine` is about two thousand rule applications.  Each
stage certifies four segments of 128 of them (`#certify_walk`,
`Automation/Certificate/TrackedWalk.lean`): the kernel checks the selected
rules and the local leaf witnesses against the state the walk has reached,
not the search or the context before it, so a stage late in the walk costs
about what the first one does.  A stage exports the sequent it leaves and the
theorem that its goal suffices; a walk that branches is refused.
-/
namespace Solidity.Examples.Tactics.OpenLoops.RowsNine.Checkpoint

/-- One stage of the nine-row walk: four segments of 128 rule applications. -/
macro "#rows_nine_checkpoint " name:ident " : " goal:term : command =>
  `(#certify_walk $name (steps := 128) (segments := 4) : $goal)

end Solidity.Examples.Tactics.OpenLoops.RowsNine.Checkpoint

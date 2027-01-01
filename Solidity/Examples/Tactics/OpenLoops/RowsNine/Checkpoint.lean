import Solidity.Automation.Certificate.TrackedWalk
import Solidity.Examples.Tactics.OpenLoops

/-!
# Module boundaries for the nine-row walk

The walk of `binomialRowsNine` is about two thousand rule applications.  Each
stage certifies up to four segments, each with a 128-step search bound (`#certify_walk`,
`Automation/Certificate/TrackedWalk.lean`): the kernel checks the selected
rules and the local leaf witnesses against the state the walk has reached,
not the search.  That state holds the memory written so far, so it still
grows with the walk; a leaf closer can still inspect the context behind it.
A stage exports the sequent it leaves and the theorem that its goal suffices; one that
leaves more than one sequent is refused.
-/
namespace Solidity.Examples.Tactics.OpenLoops.RowsNine.Checkpoint

/-- One stage: up to four segments, each with a 128-step search bound. -/
macro "#rows_nine_checkpoint " name:ident " : " goal:term : command =>
  `(#certify_walk $name (steps := 128) (segments := 4) : $goal)

end Solidity.Examples.Tactics.OpenLoops.RowsNine.Checkpoint

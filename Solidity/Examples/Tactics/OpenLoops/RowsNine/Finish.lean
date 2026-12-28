import Solidity.Examples.Tactics.OpenLoops.RowsNine.Stage3

/-! # The rest of the nine-row walk, after the third checkpoint.

At most four more segments end the walk with its final leaf closed, so the
theorem has no hypothesis. A change to the walk's shape
leaves a goal there, and `finish` then does not have the type `RowsNine.lean`
composes. -/
namespace Solidity.Examples.Tactics.OpenLoops.RowsNine.Finish

#rows_nine_checkpoint finish : Stage3.stage3Goal

end Solidity.Examples.Tactics.OpenLoops.RowsNine.Finish

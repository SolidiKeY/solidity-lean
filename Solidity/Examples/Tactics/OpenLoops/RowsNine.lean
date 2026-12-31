import Solidity.Examples.Tactics.OpenLoops.RowsNine.Finish

/-!
# `binomialRowsNine`, the nested-loop binomial over nine memory rows

The walk is certified in 128-step segments (`RowsNine/Checkpoint.lean`), four to
a module, so no module checks the entire walk. Each stage's theorem reduces the
goal it starts from to the sequent it leaves; the final theorem composes them
without changing the problem.
-/

namespace Solidity.Examples.Tactics.OpenLoops
open scoped Solidity.Scoped

/-- `binomial(9, 5) == 70` over nine rows of memory arrays. -/
theorem binomialRowsNine : ⊢ Solc.SolcLoopsOpen.binomialRowsNine.problem := by
  exact RowsNine.Stage1.stage1 (RowsNine.Stage2.stage2 (RowsNine.Stage3.stage3 RowsNine.Finish.finish))

/-- info: 'Solidity.Examples.Tactics.OpenLoops.binomialRowsNine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms binomialRowsNine

end Solidity.Examples.Tactics.OpenLoops

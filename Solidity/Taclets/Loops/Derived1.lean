import Solidity.Solkey.Taclets.Loops

/-! `taclets/Loops.sol` derived by `⊢`: the unwound loops and the box invariants whose
walk leaves closer-sized leaves.  A function of the same name in `TestSuite.sol` keeps
its proof (`Solidity/TestSuite/Derived15.lean`, `Derived17.lean`, `Derived19.lean`). -/

open Solidity
open scoped Scoped

theorem Solkey.Taclets.Loops.whileCountsUp.proved : ⊢ Solkey.Taclets.Loops.whileCountsUp.problem := by
  sol_prove (steps := 512)

theorem Solkey.Taclets.Loops.whileBodyDeclaresLocal.proved : ⊢ Solkey.Taclets.Loops.whileBodyDeclaresLocal.problem := by
  sol_prove (steps := 512)

theorem Solkey.Taclets.Loops.whileBreakLeavesLoop.proved : ⊢ Solkey.Taclets.Loops.whileBreakLeavesLoop.problem := by
  sol_prove (steps := 512)

theorem Solkey.Taclets.Loops.whileContinueSkipsRest.proved : ⊢ Solkey.Taclets.Loops.whileContinueSkipsRest.problem := by
  sol_prove (steps := 512)

theorem Solkey.Taclets.Loops.forContinueStillUpdates.proved : ⊢ Solkey.Taclets.Loops.forContinueStillUpdates.problem := by
  sol_prove (steps := 512)

theorem Solkey.Taclets.Loops.forBreakKeepsCounter.proved : ⊢ Solkey.Taclets.Loops.forBreakKeepsCounter.problem := by
  sol_prove (steps := 512)

theorem Solkey.Taclets.Loops.doWhileRunsBodyFirst.proved : ⊢ Solkey.Taclets.Loops.doWhileRunsBodyFirst.problem := by
  sol_prove (steps := 512)

theorem Solkey.Taclets.Loops.forWritesStorageArray.proved : ⊢ Solkey.Taclets.Loops.forWritesStorageArray.problem := by
  sol_prove (steps := 512)

theorem Solkey.Taclets.Loops.invariantCountsToBound.proved : ⊢ Solkey.Taclets.Loops.invariantCountsToBound.problem := by
  sol_prove (steps := 512)
  all_goals sol_leaf
  all_goals sol_close

theorem Solkey.Taclets.Loops.invariantForCountsArrayLength.proved : ⊢ Solkey.Taclets.Loops.invariantForCountsArrayLength.problem := by
  sol_prove (steps := 512)
  all_goals sol_leaf
  all_goals sol_close

theorem Solkey.Taclets.Loops.invariantBreakLeavesInvariantRange.proved : ⊢ Solkey.Taclets.Loops.invariantBreakLeavesInvariantRange.problem := by
  sol_prove (steps := 512)
  all_goals sol_leaf
  all_goals sol_close

theorem Solkey.Taclets.Loops.invariantForContinueRunsUpdate.proved : ⊢ Solkey.Taclets.Loops.invariantForContinueRunsUpdate.problem := by
  sol_prove (steps := 512)
  all_goals sol_leaf
  all_goals sol_close

theorem Solkey.Taclets.Loops.invariantVariantSkipsBreakIteration.proved : ⊢ Solkey.Taclets.Loops.invariantVariantSkipsBreakIteration.problem := by
  sol_prove (steps := 512)
  all_goals sol_leaf
  all_goals sol_close

theorem Solkey.Taclets.Loops.invariantOverStorageWrites.proved : ⊢ Solkey.Taclets.Loops.invariantOverStorageWrites.problem := by
  sol_prove (steps := 512)
  all_goals sol_leaf
  all_goals sol_close

theorem Solkey.Taclets.Loops.invariantInInternalHelper.proved : ⊢ Solkey.Taclets.Loops.invariantInInternalHelper.problem := by
  sol_prove (steps := 512)
  all_goals sol_leaf
  all_goals sol_close

theorem Solkey.Taclets.Loops.invariantPureCallKeepsStorage.proved : ⊢ Solkey.Taclets.Loops.invariantPureCallKeepsStorage.problem := by
  sol_prove (steps := 512)
  all_goals sol_leaf
  all_goals sol_close

theorem Solkey.Taclets.Loops.invariantViewCallKeepsStorage.proved : ⊢ Solkey.Taclets.Loops.invariantViewCallKeepsStorage.problem := by
  sol_prove (steps := 512)
  all_goals sol_leaf
  all_goals sol_close


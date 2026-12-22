import Solidity.Solkey.Taclets.Expressions
import Solidity.Tools.Counterexample

/-! `taclets/Expressions.sol` refuted: each obligation is false in the model, shown by a
certified counterexample (`sol_refute`).  `unprovableStorageShortCircuitMutation` keeps the
`TestSuite.sol` refutation (`Solidity/TestSuite/Refuted.lean`);
`unprovableShiftLeftKeepsWideValue` is new in the split: a `uint8` is never `256`. -/

open Solidity
open scoped Scoped

theorem Solkey.Taclets.Expressions.unprovableStorageShortCircuitMutation.refuted : ¬ (⊢ Solkey.Taclets.Expressions.unprovableStorageShortCircuitMutation.problem) := by
  sol_refute

theorem Solkey.Taclets.Expressions.unprovableShiftLeftKeepsWideValue.refuted : ¬ (⊢ Solkey.Taclets.Expressions.unprovableShiftLeftKeepsWideValue.problem) := by
  sol_refute

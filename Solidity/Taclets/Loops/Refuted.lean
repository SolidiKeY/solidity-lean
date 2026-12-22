import Solidity.Solkey.Taclets.Loops
import Solidity.Tools.Counterexample

/-! `taclets/Loops.sol` refuted: each a certified counterexample (`sol_refute`).  The first
three are the `TestSuite.sol` refutations of the same name (`Solidity/TestSuite/Refuted.lean`);
`unprovableInvariantDiamondBreakPostcondition` fails at `n = 1` (`i` leaves the loop at `2`). -/

open Solidity
open scoped Scoped

theorem Solkey.Taclets.Loops.invariantClosedFormSum.refuted : ¬ (⊢ Solkey.Taclets.Loops.invariantClosedFormSum.problem) := by
  sol_refute

theorem Solkey.Taclets.Loops.unprovableInvariantBreakPostcondition.refuted : ¬ (⊢ Solkey.Taclets.Loops.unprovableInvariantBreakPostcondition.problem) := by
  sol_refute

theorem Solkey.Taclets.Loops.unprovableInvariantForContinueUpdate.refuted : ¬ (⊢ Solkey.Taclets.Loops.unprovableInvariantForContinueUpdate.problem) := by
  sol_refute

theorem Solkey.Taclets.Loops.unprovableInvariantDiamondBreakPostcondition.refuted : ¬ (⊢ Solkey.Taclets.Loops.unprovableInvariantDiamondBreakPostcondition.problem) := by
  sol_refute


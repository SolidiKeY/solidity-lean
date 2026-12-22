import Solidity.Solkey.Taclets.Memory
import Solidity.Tools.Counterexample

/-! `taclets/Memory.sol` functions SolKey proves that are false in the model, each refuted
by a certified counterexample (`sol_refute`).  Both take `n = 2^256 - 1`: the
array length `n + 1` (`n * 2 + 1`) overflows under 0.8's checked arithmetic, the
call reverts, and the diamond's normal termination fails, as in solc. -/

open Solidity
open scoped Scoped

theorem Solkey.Taclets.Memory.newArrayLengthUnfold.refuted : ¬ (⊢ Solkey.Taclets.Memory.newArrayLengthUnfold.problem) := by
  sol_refute

theorem Solkey.Taclets.Memory.newArrayLengthUnfoldField.refuted : ¬ (⊢ Solkey.Taclets.Memory.newArrayLengthUnfoldField.problem) := by
  sol_refute

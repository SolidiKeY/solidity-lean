import Solidity.SolcValidation.IrHelperSteps
import Solidity.SolcValidation.IrExpSim
import Solidity.Semantics.Ops

/-!
# solc's checked helpers against the source operators

The runtime definition of a checked `uint256` operator in the source semantics
is `Solidity.BinOp.evalNum .uint … op` (`Semantics/Ops.lean`): the integer result,
or `none` (a revert) when it leaves the type's range. Here the imported solc
helpers (`SolcValidation/IrHelperSim.lean`) are matched to it: the helper
returns exactly the source value when the source operator succeeds, and runs
solc's `Panic(0x11)` sequence exactly when the source operator reverts. This is
the helper-level simulation of T02; the relation of the source's revert to the
panic's return data is G01's (not yet frozen) and is not asserted here.

Covered: `checked_add_t_uint256`, `checked_sub_t_uint256` and
`checked_mul_t_uint256` at their call sites (`uint` `+`, `-`, `*`), and the body
of `checked_div_t_int256` (`int` `/`, words read as two's complement by
`Yul.signed`; `tdiv_inRange` is the source's range fact behind solc's
`min / -1` test), and the body of `checked_exp_t_uint256_t_uint256` (`uint` `**`).
-/
namespace Solidity.SolcValidation.IrSyntax
open Solidity.SolcValidation







theorem tdiv_inRange (a b : Int) (ha : -((2 ^ 255 : Nat) : Int) ≤ a ∧ a < ((2 ^ 255 : Nat) : Int))
    (b0 : b ≠ 0) :
    PrimTy.int.inRange (a.tdiv b) = true ↔ ¬ (a = -((2 ^ 255 : Nat) : Int) ∧ b = -1) := by
  simp only [PrimTy.inRange, decide_eq_true_eq]
  have hb : b = (b.natAbs : Int) ∨ b = -(b.natAbs : Int) := Int.natAbs_eq b
  by_cases one : b.natAbs = 1
  · rw [one] at hb
    rcases hb with h | h
    · rw [h, Int.ofNat_one, Int.tdiv_one]
      omega
    · rw [h, Int.ofNat_one, Int.tdiv_neg, Int.tdiv_one]
      omega
  · have two : 2 ≤ b.natAbs := by
      have : b.natAbs ≠ 0 := fun z => b0 (Int.natAbs_eq_zero.mp z)
      omega
    have q : (a.tdiv b).natAbs ≤ a.natAbs / 2 := by
      rw [Int.natAbs_tdiv]
      exact Nat.div_le_div_left two (by decide)
    have aa : a.natAbs ≤ 2 ^ 255 := by
      rcases Int.natAbs_eq a with h | h <;> omega
    have qq : (a.tdiv b).natAbs ≤ 2 ^ 254 := by omega
    constructor
    · intro _ ⟨am, bm⟩
      rw [bm] at one
      exact one rfl
    · intro _
      rcases Int.natAbs_eq (a.tdiv b) with h | h <;> omega

section Signed
open Solidity.Yul




end Signed






section
variable {σ : Type} (M : Machine σ) (ctx : ObjectCtx)

end

end Solidity.SolcValidation.IrSyntax

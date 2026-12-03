import Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags
import Solidity.Examples.Lowering.Total.BoundaryV2

namespace Solidity.Examples.Lowering.Total.Pipeline.Allocation.FlagAliases

open Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags
open Solidity.Examples.Lowering.Total.BoundaryV2 (caller scope input)

private def lowered : List RawStmt :=
  [.block [RawStmt.declBool "first1" true,
    .loop {} (.binop .or (.name "first1") (.bool false)) [RawStmt.setBool "first1" false]]]

/-- The actual raw producer skips the incoming caller alias for `first0`. -/
theorem reserved_alias_run :
    (((lowerWithReservedFlags [] none input).run scope).run (caller, 0)).run {} =
      .ok ((lowered, (caller, 2)), {}) := by
  rw [lowerWithReservedFlags_run]
  change (((lowerLoops none input).run scope).run (caller, 1)).run {} = _
  have nil : lowerList none [] = pure ([], []) := by rw [lowerList.eq_def]
  unfold lowerLoops input
  rw [lowerList.eq_def]
  dsimp only
  rw [lowerStmt.eq_def]
  dsimp only
  rw [lowerLoop.eq_def]
  dsimp only
  simp only [nil]
  rfl

/-- The noncanonical incoming spelling cannot parse to the new flag. -/
theorem callerAliasProtected : FreshNames.parse "first00" ≠ some ("first", 1) := by
  obtain ⟨_, _, safe⟩ := atOrAbove_safe (protectedNames [] scope caller) 0 1 "first"
    (by decide +kernel) (by decide)
  exact safe _ (by decide +kernel)

/-- With the caller alias already protected, the old counter and lowering are unchanged. -/
theorem alreadySafeUsesLegacyCounter :
    (((lowerWithReservedFlags [] none input).run scope).run (caller, 2)).run {} =
      (((lowerLoops none input).run scope).run (caller, 2)).run {} := rfl

end Solidity.Examples.Lowering.Total.Pipeline.Allocation.FlagAliases

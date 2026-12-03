import Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags
import Solidity.Examples.Lowering.Total.BoundaryV2

namespace Solidity.Examples.Lowering.Total.Pipeline.Allocation.FlagAliases

open Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags
open Solidity.Examples.Lowering.Total.BoundaryV2 (caller scope input)

private abbrev lowered := Solidity.Examples.Lowering.Total.BoundaryV2.Reserved.lowered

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

/-- The reserved raw producer feeds the successful intrinsic receipt at its
actual outgoing state. The caller binding survives placement. -/
theorem reserved_placed (hk : Solidity.Goals.elabKernelTotal) :
    (do
      let ((raw, st), memo) ← lowerWithReservedFlags [] none input scope (caller, 0) {}
      let ((parts, st'), memo') ← elabStmtsP
        Solidity.Examples.Lowering.Total.BoundaryV2.contract raw scope st memo
      let block ← SProg.chain (ECtx.toNCtx caller).names (ECtx.toNCtx caller).ctx parts
      pure (block, st', memo')) =
    .ok (Solidity.Examples.Lowering.Total.BoundaryV2.Reserved.program, (caller, 2), {}) := by
  have rawRun := reserved_alias_run
  simp only [ReaderT.run, StateT.run] at rawRun
  rw [rawRun]
  simp only [bind, Except.bind]
  rw [Solidity.Examples.Lowering.Total.BoundaryV2.Reserved.elaborated hk]
  dsimp only
  rw [Solidity.Examples.Lowering.Total.BoundaryV2.Reserved.program_placed]
  rfl

/-- Independent control: the input condition is constant; the produced loop
still tests the first-iteration flag, and retains the caller's parsed identity. -/
theorem reserved_identity_control :
    FreshNames.parse "first1" = some ("first", 1) ∧
    FreshNames.parse "first00" = some ("first", 0) ∧
    ("first00", .val .bool) ∈ caller ∧
    input = [.doWhile {} [] (.bool false)] := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, rfl⟩

/-- A collision-free caller needs no reservation and still allocates first0. -/
theorem no_collision_control :
    lowerWithReservedFlags [] none input scope ([], 0) {} =
      .ok ((Solidity.Examples.Lowering.Total.BoundaryV2.lowered, ([], 1)), {}) := by
  change lowerLoops none input scope ([], 0) {} = _
  exact doWhile_empty_run none (.bool false) scope [] 0 {}

/-- An ordinary constant-false while loop has no first-iteration allocation.
The reserved counter and the complete caller context are retained. -/
theorem constant_while_control :
    lowerWithReservedFlags [] none [.whileLoop {} (.bool false) []] scope (caller, 0) {} =
      .ok (([.loop {} (.bool false) []], (caller, 1)), {}) := by
  change lowerLoops none [.whileLoop {} (.bool false) []] scope (caller, 1) {} = _
  have nil : lowerList none [] = pure ([], []) := by rw [lowerList.eq_def]
  unfold lowerLoops
  rw [lowerList.eq_def]
  dsimp only
  rw [lowerStmt.eq_def]
  dsimp only
  rw [lowerLoop.eq_def]
  dsimp only
  have hc : (RawExpr.bool false).hasIncDec = false := by
    simp only [RawExpr.hasIncDec, RawExpr.any]
    rfl
  simp only [nil, hc]
  rfl

end Solidity.Examples.Lowering.Total.Pipeline.Allocation.FlagAliases

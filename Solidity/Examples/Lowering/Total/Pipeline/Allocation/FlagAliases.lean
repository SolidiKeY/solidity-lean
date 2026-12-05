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
  unfold lowerLoops
  rw [lowerList_from_derive]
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

/-- Counter reservation alone is not an induction invariant for arbitrary
cached flags. The standalone pass initializes an empty cache; its recursive
proof must preserve provenance of the flags placed there by the real sites. -/
theorem cached_alias_obstruction :
    Solidity.LoopFlags.flag .ret { ret := some "first00", inLoop := true }
      ({ funs := [] } : ElabScope) ([], 1) {} =
      .ok ((("first00", { ret := some "first00", inLoop := true }), ([], 1)), {}) ∧
    FreshNames.parse "first00" = some ("first", 0) := by
  constructor
  · rfl
  · decide +kernel

/-- Each abrupt allocation site skips its noncanonical zero-index alias. -/
example (k : Abrupt) :
    let base := match k with | .brk => "brk" | .cnt => "cnt" | .ret => "ret"
    (∃ fl', Solidity.LoopFlags.flag k {} scope (caller, 1) {} =
      .ok (((toString (Var.fresh base 1), fl'), (caller, 2)), {})) ∧
    FreshNames.parse (FreshNames.name base 1) = some (base, 1) ∧
    FreshNames.name base 1 ∉ ["brk00", "cnt00", "ret00"] ∧
    ∀ spelling ∈ ["brk00", "cnt00", "ret00"], FreshNames.parse spelling ≠ some (base, 1) := by
  cases k <;> dsimp only
  all_goals
    exact abrupt_allocation_safe ["brk00", "cnt00", "ret00"] 0 1 _ {} scope caller {}
      (by decide +kernel) rfl

/-- Computation equality alone cannot identify the syntactic allocation site:
a different capture followed by a pure renaming has the same result and both
state layers. A complete provenance trace must retain syntax/site identity. -/
theorem capture_site_erasure :
    (liftM (freshCapture "first") : LowerM Var) =
      (do
        let v ← liftM (freshCapture "brk")
        pure (match v with | .fresh _ i => .fresh "first" i | other => other)) := rfl

/-- Cached return reuse retains the bounded spelling and does not advance the counter. -/
theorem cached_return_control :
    Solidity.LoopFlags.flag .ret { ret := some "ret1" } scope (caller, 2) {} =
      .ok ((("ret1", { ret := some "ret1" }), (caller, 2)), {}) ∧
    CacheBetween 1 2 { ret := some "ret1" } ∧
      ∃ i, 1 ≤ i ∧ i < 2 ∧ "ret1" = FreshNames.name "ret" i := by
  refine ⟨rfl, ?_⟩
  exact flag_cache_between 1 2 .ret { ret := some "ret1" } { ret := some "ret1" }
    scope caller caller {} {} "ret1" 2
    (CacheBetween.loopEntry (fl := { ret := some "ret1", inLoop := true })
      ⟨by decide, trivial, trivial, ⟨1, by decide, by decide, rfl⟩⟩) rfl

end Solidity.Examples.Lowering.Total.Pipeline.Allocation.FlagAliases

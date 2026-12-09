import Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals

/-!
# The ternary arm preserves an entry counter floor

This leaf uses the public floor interface from checkpoint
`63de95c529d816c2382fd896b265d562fc6da510`. The allocation lane supplies
`HoistFloors` by induction; these are callback obligations, not restrictions
on a whole-run request. No monotonicity of speculative intermediate counters
is required: `above_get` retains the saved floor for `above_set`.
-/
namespace Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals

open Semantics

-- Only public floor laws are used. In particular, get must precede bind:
-- its continuation receives the floor of the snapshot being restored.
set_option hygiene false in
local macro "ternary_floor_step" : tactic => `(tactic| (first
  | with_reducible exact above_pure _ _
  | with_reducible exact above_throw _ _
  | with_reducible exact above_of_keeps (keeps_freshCapture _) _
  | with_reducible exact above_of_keeps (keeps_lift _) _
  | with_reducible exact above_liftM _ _
  | with_reducible exact above_modifyMemo _
  | with_reducible exact ctx_above _
  | with_reducible exact nctx_above _
  | with_reducible exact above_set (by assumption)
  | with_reducible apply hr.hoist
  | with_reducible apply hr.elabStmtsP
  | with_reducible apply synthM_above
  | with_reducible apply checkIn_above
  | with_reducible apply captureRef_above
  | with_reducible apply afterCapture_above
  | with_reducible apply declareShape_above
  | with_reducible refine above_get fun saved saved_floor => ?_
  | with_reducible refine above_getMemo fun memo => ?_
  | with_reducible refine above_read fun scope => ?_
  | with_reducible apply above_bind
  | (with_reducible intro _; try dsimp only)
  | split
  | dsimp only))

/-- Every successful output of the actual ternary arm retains the entry floor,
including strings, speculative scalar/reference probes, reference joins and
pure fallback. The `hoist` and `elabStmtsP` fields of `hr` are the local
induction obligations used here; the remaining fields match the shared arm
interface. Saved contexts, counters and memo states are unrestricted. -/
theorem hoistWith_ternary_above [FreshNames] (C : Contract) (n : Nat)
    (rc : ElabRec C) (hr : HoistFloors C n rc)
    (e c a b : RawExpr) (he : e.foldConst = .ok (.ternary c a b)) :
    Above n (hoistWith C rc e) := by
  unfold hoistWith
  refine above_liftM_bind fun folded hfolded => ?_
  rw [he] at hfolded
  cases hfolded
  dsimp only
  repeat (any_goals ternary_floor_step)

end Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals

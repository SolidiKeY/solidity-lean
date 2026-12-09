import Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals
import Solidity.Syntax.Elab.CallMeasure

/-! Counter floors for the seven selected byte, slice and array arms.
The callback floors are local induction obligations, not whole-run results.
This downstream module consumes the immutable ElabIntervals helper laws. -/
namespace Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals
open Semantics

-- Only the pure/fresh/throw implementation of SliceCopy is used here.
private theorem sliceElementCopy_above [FreshNames] (n : Nat) (E : Ty)
    (ws : List (String × Nat)) (source target : RawExpr) :
    Above n (sliceElementCopy E ws source target) := by
  unfold sliceElementCopy
  split
  · exact above_pure _ _
  · apply above_bind (above_of_keeps (keeps_freshCapture _) n)
    intro row
    apply above_bind (above_of_keeps (keeps_freshCapture _) n)
    intro i
    exact above_pure _ _
  · exact above_throw _ _

set_option hygiene false in
local macro "slice_floor_step" : tactic => `(tactic| first
  | contradiction
  | with_reducible exact above_pure _ _
  | with_reducible exact above_throw _ _
  | with_reducible exact above_of_keeps (keeps_freshCapture _) _
  | with_reducible exact above_of_keeps (keeps_lift _) _
  | with_reducible exact above_liftM _ _
  | with_reducible exact ctx_above _
  | with_reducible exact nctx_above _
  | with_reducible apply k1
  | with_reducible apply k2
  | with_reducible apply k3
  | with_reducible apply k4
  | with_reducible apply k5
  | with_reducible refine above_read fun sc => ?_
  | with_reducible apply above_bind
  | (with_reducible intro _; try dsimp only)
  | (split <;> try (exfalso; simp_all only [RawExpr.call.injEq, String.reduceEq, false_and, and_false]; done)))

set_option hygiene false in
local macro "slice_floor_start" folded:term : tactic => `(tactic| (
  have k1 := hr.hoist
  have k2 := hr.elabStmtsP
  have k3 := captureExpr_above C n
  have k4 := checkIn_above C n
  have k5 := sliceElementCopy_above n
  have hlift : (liftM e.foldConst : ElabM RawExpr) = pure $folded := by rw [he]; rfl
  unfold hoistWith
  extract_lets
  rw [hlift]))

local macro "slice_floor_arm" folded:term : tactic => `(tactic| (
  slice_floor_start $folded
  simp -zeta only [pure_bind]
  repeat (any_goals slice_floor_step)))

variable (C : Contract)

/-- Byte indexing: captures, bounds check and transformed recursive expression. -/
theorem hoistWith_bytesIndex_above [FreshNames] (n : Nat) (rc : ElabRec C)
    (hr : HoistFloors C n rc) (e : RawExpr) (b i : RawExpr) (width : Nat)
    (he : e.foldConst = .ok (.call "#bytesIndex" [b, i, .num width])) :
    Above n (hoistWith C rc e) := by
  slice_floor_arm (.call "#bytesIndex" [b, i, .num width])

/-- Slice indexing: both direct and captured indices, bounds check and addition. -/
theorem hoistWith_sliceIndex_above [FreshNames] (n : Nat) (rc : ElabRec C)
    (hr : HoistFloors C n rc) (e : RawExpr) (off len k past : RawExpr)
    (he : e.foldConst = .ok (.call "#sliceIndex" [off, len, k, past])) :
    Above n (hoistWith C rc e) := by
  slice_floor_arm (.call "#sliceIndex" [off, len, k, past])

/-- Slice access: fresh view, generated prelude and transformed recursive index. -/
theorem hoistWith_sliceAt_above [FreshNames] (n : Nat) (rc : ElabRec C)
    (hr : HoistFloors C n rc) (e : RawExpr) (view k : RawExpr)
    (he : e.foldConst = .ok (.call "#sliceAt" [view, k])) :
    Above n (hoistWith C rc e) := by
  slice_floor_arm (.call "#sliceAt" [view, k])

/-- Slice length: fresh view, generated prelude and recursive length. -/
theorem hoistWith_sliceLength_above [FreshNames] (n : Nat) (rc : ElabRec C)
    (hr : HoistFloors C n rc) (e : RawExpr) (view : RawExpr)
    (he : e.foldConst = .ok (.call "#sliceLength" [view])) :
    Above n (hoistWith C rc e) := by
  slice_floor_arm (.call "#sliceLength" [view])

/-- Slice decoding: fresh view, generated prelude and transformed decode request. -/
theorem hoistWith_sliceDecode_above [FreshNames] (n : Nat) (rc : ElabRec C)
    (hr : HoistFloors C n rc) (e : RawExpr) (view : RawExpr) (rest : List RawExpr)
    (he : e.foldConst = .ok (.call "#sliceDecode" (view :: rest))) :
    Above n (hoistWith C rc e) := by
  slice_floor_start (.call "#sliceDecode" (view :: rest))
  change Above n (do
    let t := toString (← freshCapture "mv")
    let (v, pre) ← ElabM.lift (inlineSliceOpen t view)
    let P ← rc.elabStmtsP pre
    let (Q, out) ← rc.hoist (.call "abi.decode"
      (.call sliceViewName [.name v.base, v.off, v.len] :: rest))
    pure (P ++ Q, out))
  repeat (any_goals slice_floor_step)

private theorem sliceCopy_selected_above [FreshNames] (n : Nat) (rc : ElabRec C)
    (hr : HoistFloors C n rc) (view : RawExpr) :
    Above n (hoistWith C rc (.call "#sliceCopy" [view])) := by
  have k1 := hr.hoist
  have k2 := hr.elabStmtsP
  have k3 := captureExpr_above C n
  have k4 := checkIn_above C n
  have k5 := sliceElementCopy_above n
  have hlift : (liftM (RawExpr.call "#sliceCopy" [view]).foldConst : ElabM RawExpr) =
      pure (.call "#sliceCopy" [view]) := rfl
  unfold hoistWith
  extract_lets
  rw [hlift]
  simp -zeta only [pure_bind]
  split
  all_goals first
    | contradiction
    | exact (‹∀ v : RawExpr, RawExpr.call "#sliceCopy" [view] =
        RawExpr.call "#sliceCopy" [v] → False› view rfl).elim
    | (injections; done)
    | (injections; subst_vars
       exact (‹∀ v : RawExpr, "#sliceCopy" = "#sliceCopy" → [view] = [v] → False› view rfl rfl).elim)
    | (exfalso; simp_all only [RawExpr.call.injEq, String.reduceEq, false_and, and_false]; done)
    | (injections; subst_vars; try dsimp only; repeat (any_goals slice_floor_step))

/-- Slice copying: shape/type refusals, local row allocations and generated copy loop. -/
theorem hoistWith_sliceCopy_above [FreshNames] (n : Nat) (rc : ElabRec C)
    (hr : HoistFloors C n rc) (e : RawExpr) (view : RawExpr)
    (he : e.foldConst = .ok (.call "#sliceCopy" [view])) :
    Above n (hoistWith C rc e) := by
  rcases ElabHoist.foldConst_same_or_lit e (.call "#sliceCopy" [view]) he with same | lit
  · rw [← same]
    exact sliceCopy_selected_above C n rc hr view
  · cases lit

/-- Inline arrays: type refusal, fresh result and generated allocation/write block. -/
theorem hoistWith_array_above [FreshNames] (n : Nat) (rc : ElabRec C)
    (hr : HoistFloors C n rc) (e : RawExpr) (args : List RawExpr)
    (he : e.foldConst = .ok (.call "#array" args)) :
    Above n (hoistWith C rc e) := by
  slice_floor_arm (.call "#array" args)

end Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals

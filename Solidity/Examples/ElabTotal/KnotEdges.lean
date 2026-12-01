import Solidity.Correctness.Elab.KnotEdges
import Solidity.Examples.ElabTotal.MeasureV2

/-!
# Actual boundaries of the two frozen apparent cycles

The original substituted-record ascents and both negative rank witnesses in
`MeasureV2` remain unchanged. Actual assembly does not substitute a `for` for
a block or a revert for `x = 0;`: the block observes only its two real children,
whose actual bodies are callback-independent, and the assignment is itself
callback-independent. The lowering and expression-to-statement directions
remain real. These equations do not establish knot stability or every-call
rank decrease; the global measure obligation remains with `w1t-rank-v3`.
-/
namespace Solidity.Examples.ElabTotal.KnotEdges

open Solidity Semantics ElabV2 ElabAgree
open Solidity.Examples.ElabTotalMeasure Solidity.Examples.ElabTotalGuard

private abbrev K := ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C0)

variable [FreshNames]

/-- `for (e; ; ) { }` really calls its lowered block, over all local/memo states. -/
theorem forT_forward (k : K) :
    Agree sc0 (knotF C0 k (.stmt forT))
      (elabStmtsPWith C0 (fun s => k (.stmt s)) [blk]) :=
  knotF_for_init_eval C0 k sc0

/-- Evaluating `x = 0` really invokes the statement `x = 0;`. -/
theorem assignment_forward (k : K) :
    knotF C0 k (.hoist aE) = (do let Q ← k (.stmt aS); pure (Q, .num 0)) :=
  knotF_hoist_assign_zero C0 k

omit [FreshNames] in
/-- The source `for` is not one of its lowered block's actual children. -/
theorem forT_not_child : forT ∉ [eS, .loop {} (.bool true) []] := by
  simp [forT, eS]

/-- The actual block needs agreement only at its real children, never at `forT`. -/
theorem blk_children_agree (k k' : K)
    (he : Agree sc0 (k (.stmt eS)) (k' (.stmt eS)))
    (hl : Agree sc0 (k (.stmt (.loop {} (.bool true) [])))
      (k' (.stmt (.loop {} (.bool true) [])))) :
    Agree sc0 (knotF C0 k (.stmt blk)) (knotF C0 k' (.stmt blk)) := by
  change Agree sc0
    (knotF C0 k (.stmt (.block [eS, .loop {} (.bool true) []])))
    (knotF C0 k' (.stmt (.block [eS, .loop {} (.bool true) []])))
  intro st m
  rw [knotF_block C0 k _ sc0 st m, knotF_block C0 k' _ sc0 st m]
  refine elabBranchWith_agree C0 _ _ sc0 _ ?_ st m
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact he
  · exact hl

/-- Even through both children, actual arm expansion cannot observe a callback
at `forT` (or any other entry). This is two arm expansions, not a fixed-point claim. -/
theorem blk_actual_children_independent (k k' : K) :
    Agree sc0 (knotF C0 (knotF C0 k) (.stmt blk))
      (knotF C0 (knotF C0 k') (.stmt blk)) := by
  apply blk_children_agree
  · intro st m
    exact (knotF_eval_nil C0 k sc0 st m).trans (knotF_eval_nil C0 k' sc0 st m).symm
  · exact knotF_loop_nil C0 k k' sc0

/-- At the frozen assignment, arbitrary callback changes, including `.stmt sS`,
leave successful results, errors and both state layers unchanged. -/
theorem assignment_callbacks_independent (k k' : K) :
    Agree sc0 (knotF C0 k (.stmt aS)) (knotF C0 k' (.stmt aS)) :=
  knotF_assign_zero C0 k k' sc0

/-- info: 'Solidity.Examples.ElabTotal.KnotEdges.blk_actual_children_independent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms blk_actual_children_independent
/-- info: 'Solidity.Examples.ElabTotal.KnotEdges.assignment_callbacks_independent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms assignment_callbacks_independent
/-- info: 'Solidity.Examples.ElabTotal.KnotEdges.forT_forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms forT_forward
/-- info: 'Solidity.Examples.ElabTotal.KnotEdges.assignment_forward' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms assignment_forward

end Solidity.Examples.ElabTotal.KnotEdges

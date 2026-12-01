import Solidity.Syntax.Elab.MeasureV3

namespace Solidity.Examples.ElabTotal.StatementPreprocessingControl

open Semantics ElabLoopMeasure

private def widths : Contract := {
  vars := [("wide", .prim .uint), ("small", .prim .uint)]
  widths := [("wide#bytes", 2), ("small#bytes", 1)]
}

private def assignment : RawStmt := .assign (.name "wide") (.name "small")

private def widened : RawStmt := .assign (.name "wide") (widenBytes 1 2 (.name "small"))

private theorem assignment_run : bytesStmt widths [] assignment = .ok widened := by
  simp only [assignment, bytesStmt, RawStmt.mapExprsM, (bytesPure_other widths []).2.1,
    pure, Except.pure, bind, Except.bind] <;> rfl

/-- The extra assignment conversion pads the operand without changing statement control. -/
example : widened.control = assignment.control :=
  bytesStmt_control widths [] assignment widened assignment_run

private def loopStmt : RawStmt := .forLoop {} [assignment] (some (.bool true)) [] [.eval []]

private theorem loop_run : bytesStmt widths [] loopStmt = .ok loopStmt := by
  simp only [loopStmt, bytesStmt, RawStmt.mapExprsM, RawLoopSpec.mapM,
    (bytesPure_other widths []).2.2.1, Option.mapM, pure, Except.pure, bind, Except.bind] <;> rfl

/-- Byte preprocessing leaves nested statements alone, including the initializer
that the callee-side measure counts twice. -/
example : stmtCount loopStmt = 1 ∧ CalleeKernel.stmtWeight loopStmt = 4 := by
  have count := bytesStmt_count widths [] loopStmt loopStmt loop_run
  have weight := bytesStmt_weight widths [] loopStmt loopStmt loop_run
  refine ⟨count.trans ?_, weight.trans ?_⟩ <;> rfl

/-- The extra conversion stays within the node budget on a real bytes1-to-bytes2 assignment. -/
example : (widenBytes 1 2 (.name "small")).nodes ≤ 4 * 1 + 3 := by
  refine RawStmt.bytesStmt_own_nodes widths [] assignment widened assignment_run _ ?_ 1 ?_
    (ElabV3.bytesPure_nodes widths []) (ElabV3.toBytesAt?_nodes widths [])
  · simp [widened, RawStmt.exprs]
  · intro x hx
    simp only [assignment, RawStmt.exprs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide

private def quantifiedGuard : RawExpr := .binop .eqB (.name "i") (.name "i")

private def annotatedLoop : RawStmt :=
  .whileLoop {qinv := [.all .uint "i" (.expr quantifiedGuard)]} (.bool true) []

private theorem quantifiedGuard_mem : quantifiedGuard ∈ annotatedLoop.exprs := by
  simp [annotatedLoop, RawStmt.exprs, RawLoopSpec.exprs, RawInv.exprs]

/-- The traversal visits the loop condition and retains the quantified invariant verbatim. -/
example : ElabCallHeight.height quantifiedGuard ≤ 11 * ElabV2.stmtHeight annotatedLoop := by
  apply RawStmt.narrowPure_own_height widths true [] annotatedLoop annotatedLoop
    ?_ quantifiedGuard quantifiedGuard_mem
  simp only [annotatedLoop, RawStmt.mapExprsM, RawLoopSpec.mapM,
    (narrowPure_other widths true []).2.2.1, Option.mapM, pure, Except.pure, bind, Except.bind] <;> rfl

end Solidity.Examples.ElabTotal.StatementPreprocessingControl

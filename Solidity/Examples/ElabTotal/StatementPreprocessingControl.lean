import Solidity.Syntax.Elab.CallOutput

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

end Solidity.Examples.ElabTotal.StatementPreprocessingControl

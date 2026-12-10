import Solidity.Correctness.Elab.KnotStable.HoistBranchConditional
import Solidity.Syntax.Elab.MeasureV3.Foundation

/-!
Local syntax budgets for the production short-circuit body. These do not
select weights, establish captured-output invariants, or discharge reached-site
callbacks. Those obligations belong to the global rank continuation.
-/
namespace Solidity.ElabV3.ShortCircuitPotential

open Semantics
open ElabAgree.HoistBranchConditional (shortCircuitBody)

/-- Maximum over every expression in every nested statement block. -/
abbrev potential (w : ExprWeights) (ss : List RawStmt) : Nat :=
  exprPotentials w (ss.flatMap (RawStmt.flatMapDeep RawStmt.exprs))

/-- Expression-node count over the same complete traversal. -/
abbrev nodes (ss : List RawStmt) : Nat :=
  RawExpr.nodesList (ss.flatMap (RawStmt.flatMapDeep RawStmt.exprs))

/-- The selected test includes the negation on the disjunction route. -/
def testPotential (w : ExprWeights) (op : BinOp) : Nat :=
  if op == .and then w.atom else w.unary + w.atom

/-- Exact weighted maximum, including the assignment inside the conditional.
No positivity of weights or relationship between the operands is required. -/
theorem potential_exact (w : ExprWeights) (op : BinOp) (captured b : RawExpr) (x : String) :
    potential w (shortCircuitBody op captured b x) =
      max (exprPotential w captured) (max (exprPotential w b) (testPotential w op)) := by
  by_cases h : op == .and <;>
    simp [potential, shortCircuitBody, testPotential, h, RawStmt.flatMapDeep,
      RawStmt.exprs, RawStmt.blocks, exprPotentials, exprPotential] <;> omega

/-- Structural size counts all three statements, and both expression operands.
The V2 height and loop-count result is reused, not reproved. -/
theorem structure_exact (op : BinOp) (captured b : RawExpr) (x : String) :
    CalleeKernel.listWeight (shortCircuitBody op captured b x) = 3 ∧
    nodes (shortCircuitBody op captured b x) =
      captured.nodes + b.nodes + (if op == .and then 2 else 3) ∧
    ElabLoopMeasure.listCount (shortCircuitBody op captured b x) = 0 ∧
    ElabV2.listHeight (shortCircuitBody op captured b x) =
      max (ElabCallHeight.height captured)
        (max (ElabCallHeight.height b) (if op == .and then 1 else 2)) := by
  have hm := ElabAgree.shortCircuitBody_measure op captured b x
  refine ⟨?_, ?_, hm⟩
  · simp [shortCircuitBody, CalleeKernel.listWeight, CalleeKernel.stmtWeight]
  · by_cases h : op == .and <;>
      simp [nodes, shortCircuitBody, h, RawStmt.flatMapDeep, RawStmt.exprs,
        RawStmt.blocks, RawExpr.nodesList, RawExpr.nodes] <;> omega

/-- Extra enclosing blocks preserve the full expression traversal. -/
theorem block_potential (w : ExprWeights) (ss : List RawStmt) :
    potential w [.block ss] = potential w ss := by
  simp [potential, RawStmt.flatMapDeep_eq, RawStmt.exprs, RawStmt.blocks]

/-- A structural unit costs `r`; a capture may grow by `captureReserve`.
The two explicit algebraic inequalities pay for capture growth and the test.
Neither premise assumes a strict decrease of the generated body. -/
theorem local_budget (w : ExprWeights) (op : BinOp) (a captured b : RawExpr)
    (x : String) (r captureReserve : Nat)
    (hc : exprPotential w captured ≤ exprPotential w a + captureReserve)
    (hCapture : 3 * r + captureReserve < w.binary op)
    (hTest : 3 * r + testPotential w op < w.binary op) :
    r * CalleeKernel.listWeight (shortCircuitBody op captured b x) +
      potential w (shortCircuitBody op captured b x) <
      exprPotential w (.binop op a b) := by
  rw [potential_exact, (structure_exact op captured b x).1]
  simp only [exprPotential]
  omega

end Solidity.ElabV3.ShortCircuitPotential

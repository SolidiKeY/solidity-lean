import Solidity.Correctness.Elab.CallBodyCut
import Solidity.Correctness.Elab.HoistCongruence

namespace Solidity.Examples.ElabTotal.ShortCircuitPotential

open Semantics ElabV3 ElabV3.ShortCircuitPotential
open ElabAgree.HoistBranchConditional (shortCircuitBody)

private def weights : ExprWeights where
  atom := 2
  unary := 3
  binary := fun _ => 20
  ternary := 4
  assignment := 5
  compound := fun _ => 6
  call := fun _ => 7
  named := 8
  tuple := 9

private def captured : RawExpr := .unop .not (.name "left")
private def right : RawExpr := .binop .add (.name "r") (.num 7)

/-- The nonzero right operand is taller than the initializer and both tests.
It is visible only if the conditional's assignment block is traversed. -/
example : potential weights (shortCircuitBody .and captured right "fresh") = 22 ∧
    potential weights (shortCircuitBody .or captured right "fresh") = 22 := by
  simp [potential, shortCircuitBody, RawStmt.flatMapDeep, RawStmt.exprs,
    exprPotentials, exprPotential, weights, captured, right]

/-- The initializer can independently dominate the full body's maximum. -/
example : potential weights (shortCircuitBody .and right captured "fresh") = 22 ∧
    potential weights (shortCircuitBody .or right captured "fresh") = 22 := by
  simp [potential, shortCircuitBody, RawStmt.flatMapDeep, RawStmt.exprs,
    exprPotentials, exprPotential, weights, captured, right]

/-- Isolate the different tests using nonzero operands of smaller potential. -/
example : potential weights (shortCircuitBody .and (.bool true) (.bool false) "f") = 2 ∧
    potential weights (shortCircuitBody .or (.bool true) (.bool false) "f") = 5 := by
  simp [potential, shortCircuitBody, RawStmt.flatMapDeep, RawStmt.exprs,
    exprPotentials, exprPotential, weights]

/-- Enclosing blocks must not hide the generated nested assignment. -/
example : potential weights [.block [.block (shortCircuitBody .and captured right "f")]] = 22 ∧
    potential weights [.block [.block (shortCircuitBody .or captured right "f")]] = 22 := by
  simp only [block_potential]
  simp [potential, shortCircuitBody, RawStmt.flatMapDeep, RawStmt.exprs,
    exprPotentials, exprPotential, weights, captured, right]

example : nodes (shortCircuitBody .and captured right "f") = 7 ∧
    nodes (shortCircuitBody .or captured right "f") = 8 ∧
    CalleeKernel.listWeight (shortCircuitBody .or captured right "f") = 3 := by
  simp [nodes, shortCircuitBody, RawStmt.flatMapDeep, RawStmt.exprs,
    RawExpr.nodesList, RawExpr.nodes, CalleeKernel.listWeight, CalleeKernel.stmtWeight,
    captured, right]

/-- Both production operators instantiate the algebraic corollary; the
captured-output bound is supplied here for an unchanged synthetic operand. -/
theorem budget_controls (op : BinOp) (h : op = .and ∨ op = .or) :
    2 * CalleeKernel.listWeight (shortCircuitBody op captured right "f") +
      potential weights (shortCircuitBody op captured right "f") <
      exprPotential weights (.binop op captured right) := by
  apply local_budget weights op captured captured right "f" 2 0
  · omega
  · change 6 < 20; decide
  · rcases h with rfl | rfl <;> decide

example (op : BinOp) (c b : RawExpr) (x : String) :
    ElabLoopMeasure.listCount (shortCircuitBody op c b x) = 0 :=
  (structure_exact op c b x).2.2.1

end Solidity.Examples.ElabTotal.ShortCircuitPotential

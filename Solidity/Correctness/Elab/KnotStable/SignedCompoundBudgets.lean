import Solidity.Syntax.Elab.MeasureV3.Foundation
import Solidity.Correctness.Elab.StmtCongruence

/-!
# Signed compound-assignment reserves

A rank-independent interface for the signed-wrap output bounds. The parent
supplies those bounds and compatible reserves; no knot rank, stability or
kernel-totality claim is established here.
-/
namespace Solidity.ElabV3.SignedCompoundBudgets

open Semantics ElabAgree

/-- Paying for the output wrapper suffices even when the target is retained
on the left of the generated assignment. No operand has to be an atom. -/
theorem assignment_lt_compound (w : ExprWeights) (op : BinOp) (l r e : RawExpr)
    (B : Nat)
    (output_bound : exprPotential w e ≤ B + max (exprPotential w l) (exprPotential w r))
    (reserve : w.assignment + B < w.compound op) :
    exprPotential w (.assign l e) < exprPotential w (.opAssign op l r) := by
  simp only [exprPotential]
  omega

/-- Full signed add/sub wrapper credit. A negative literal may exchange the
binary operator, so both binary credits are retained, independently of `op`. -/
def signedBudget (w : ExprWeights) (n : Nat) : Nat :=
  w.call (tyName .int n) + max (w.binary .addW) (w.binary .subW) +
    w.call "uint" + w.atom

/-- Consume exactly the signed-wrap exports' output-bound conclusion. This
helper deliberately does not assume any rank decrease or concrete weights. -/
theorem signed_assignment_lt_compound (w : ExprWeights) (op : BinOp)
    (n : Nat) (l r e : RawExpr)
    (output_bound : exprPotential w e ≤
      w.call (tyName .int n) + max (w.binary .addW) (w.binary .subW) +
        w.call "uint" + w.atom + max (exprPotential w l) (exprPotential w r))
    (reserve : w.assignment + signedBudget w n < w.compound op) :
    exprPotential w (.assign l e) < exprPotential w (.opAssign op l r) :=
  assignment_lt_compound w op l r e (signedBudget w n) output_bound reserve

/-- `+=%` consumes the complete add/sub bound, including operator exchange. -/
theorem addW_assignment_lt (w : ExprWeights) (n : Nat) (l r e : RawExpr)
    (output_bound : exprPotential w e ≤ signedBudget w n +
      max (exprPotential w l) (exprPotential w r))
    (reserve : w.assignment + signedBudget w n < w.compound .addW) :
    exprPotential w (.assign l e) < exprPotential w (.opAssign .addW l r) :=
  signed_assignment_lt_compound w .addW n l r e output_bound reserve

/-- `-=%` consumes the same bound, including operator exchange. -/
theorem subW_assignment_lt (w : ExprWeights) (n : Nat) (l r e : RawExpr)
    (output_bound : exprPotential w e ≤ signedBudget w n +
      max (exprPotential w l) (exprPotential w r))
    (reserve : w.assignment + signedBudget w n < w.compound .subW) :
    exprPotential w (.assign l e) < exprPotential w (.opAssign .subW l r) :=
  signed_assignment_lt_compound w .subW n l r e output_bound reserve

/-- The actual call-output route in `elabStmt1With`: retain the exact context,
output, arithmetic dispatch guard and call guard from `Stmt1Site.opAssignP`.
The width/type premise records which signed-wrap bound the parent supplies.
`unchecked` and fresh names remain arbitrary. -/
theorem selected_opAssignP [FreshNames] (C : Contract) (w : ExprWeights)
    (sc : ElabScope) (Γ : ECtx) (op : BinOp) (n : Nat) (l r e : RawExpr)
    (signed_op : op = .addW ∨ op = .subW)
    (_typed : intTyOf C Γ (.binop op l r) = some (.int, n))
    (guard : (op.isArith && !op.hasCompoundAssign && op != .pow) = true)
    (context : Out sc ctx Γ)
    (output : Out sc (ElabM.lift (narrowWrapNode C sc.unchecked Γ (.binop op l r))) e)
    (call : (e matches .call ..) = true)
    (output_bound : exprPotential w e ≤ signedBudget w n +
      max (exprPotential w l) (exprPotential w r))
    (reserve : w.assignment + signedBudget w n < w.compound op) :
    Stmt1Site C sc (.opAssign op l r) (.stmtP (.assign l e)) ∧
      exprPotential w (.assign l e) < exprPotential w (.opAssign op l r) := by
  refine ⟨.opAssignP rfl (by simp only [wrapsOpAssign, guard, Bool.true_or]) context context
    output (by cases e <;> exact call), ?_⟩
  rcases signed_op with rfl | rfl
  · exact addW_assignment_lt w n l r e output_bound reserve
  · exact subW_assignment_lt w n l r e output_bound reserve

end Solidity.ElabV3.SignedCompoundBudgets

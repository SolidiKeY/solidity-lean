import Solidity.Syntax.Elab.MeasureV3.Foundation
import Solidity.Correctness.Elab.StmtCongruence

/-! Controls for signed compound reserves; these are potential laws, not a
proof of kernel totality or a replacement for the parent's signed-wrap exports. -/
namespace Solidity.Examples.ElabTotal.SignedCompoundBudgets
open Semantics ElabAgree ElabV3 ElabV3.SignedCompoundBudgets

private def weights : ExprWeights where
  atom := 2
  unary := 3
  binary := fun op => if op == .subW then 11 else 5
  ternary := 3
  assignment := 4
  compound := fun _ => 50
  call := fun f => if f == "uint" then 7 else 13
  named := 2
  tuple := 2

private def C0 : Contract := { vars := [] }
private def Γ : ECtx := [("a", .val .int 8 []), ("b", .val .int 8 [])]
private def a : RawExpr := .name "a"
private def b : RawExpr := .name "b"
private def negative : RawExpr := .unop .neg (.num 1)
private def wrapped (op : BinOp) (r : RawExpr) : RawExpr :=
  .call "int8" [.binop op (.call "uint" [a]) r]

/-- `a +=% b`: both nonliteral operands pay their unsigned-cast credit. -/
example : exprPotential weights (.assign a (wrapped .addW (.call "uint" [b]))) <
    exprPotential weights (.opAssign .addW a b) := by
  apply addW_assignment_lt weights 8
  · decide
  · decide

/-- `a -=% b`: the larger subW credit is required by these unequal weights. -/
example : exprPotential weights (.assign a (wrapped .subW (.call "uint" [b]))) <
    exprPotential weights (.opAssign .subW a b) := by
  apply subW_assignment_lt weights 8
  · decide
  · decide

/-- `a +=% -1` actually emits subtraction at the word level. -/
example : narrowWrapNode C0 false Γ (.binop .addW a negative) =
    .ok (wrapped .subW (.num 1)) := by rfl

/-- `a -=% -1` actually emits addition at the word level. -/
example : narrowWrapNode C0 true Γ (.binop .subW a negative) =
    .ok (wrapped .addW (.num 1)) := by rfl

/-- A nonzero target and a taller negative literal are not zero-potential controls. -/
example : exprPotential weights a = 2 ∧ exprPotential weights negative = 5 := by decide

private theorem context_out (sc : ElabScope) : Out sc ctx Γ :=
  ⟨(Γ, 0), {}, (Γ, 0), {}, rfl⟩

private theorem lift_out (sc : ElabScope) (op : BinOp) (unc : Bool) (out : RawExpr)
    (h : narrowWrapNode C0 unc Γ (.binop op a negative) = .ok out) :
    Out sc (ElabM.lift (narrowWrapNode C0 unc Γ (.binop op a negative))) out := by
  refine ⟨(Γ, 0), {}, (Γ, 0), {}, ?_⟩
  rw [h]
  rfl

/-- `a +=% -1` selects the exact call-shaped output at `stmtP`, and the
exported selected-site helper consumes the full bound for that output. -/
example : let sc : ElabScope := { funs := [], unchecked := false }
    Stmt1Site C0 sc (.opAssign .addW a negative)
      (.stmtP (.assign a (wrapped .subW (.num 1)))) ∧
    exprPotential weights (.assign a (wrapped .subW (.num 1))) <
      exprPotential weights (.opAssign .addW a negative) := by
  dsimp only
  exact selected_opAssignP C0 weights _ Γ .addW 8 a negative
    (wrapped .subW (.num 1)) (Or.inl rfl) rfl (by decide) (context_out _)
    (lift_out _ .addW false _ (by rfl)) rfl (by decide) (by decide)

/-- `a -=% -1` selects the other exchanged operator inside unchecked mode. -/
example : let sc : ElabScope := { funs := [], unchecked := true }
    Stmt1Site C0 sc (.opAssign .subW a negative)
      (.stmtP (.assign a (wrapped .addW (.num 1)))) ∧
    exprPotential weights (.assign a (wrapped .addW (.num 1))) <
      exprPotential weights (.opAssign .subW a negative) := by
  dsimp only
  exact selected_opAssignP C0 weights _ Γ .subW 8 a negative
    (wrapped .addW (.num 1)) (Or.inr rfl) rfl (by decide) (context_out _)
    (lift_out _ .subW true _ (by rfl)) rfl (by decide) (by decide)

/-- The generic algebra also pays for arbitrary tall operands, without any
signed typing or successful elaboration hypothesis. -/
example (w : ExprWeights) (l r e : RawExpr) (B : Nat)
    (bound : exprPotential w e ≤ B + max (exprPotential w l) (exprPotential w r))
    (reserve : w.assignment + B < w.compound .addW) :
    exprPotential w (.assign l e) < exprPotential w (.opAssign .addW l r) :=
  assignment_lt_compound w .addW l r e B bound reserve

end Solidity.Examples.ElabTotal.SignedCompoundBudgets

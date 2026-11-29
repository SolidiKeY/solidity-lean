import Solidity.Correctness.Lowering.Sim.Coverage.BooleanDomain

/-! Boolean control syntax including inequality and conditional expressions.
This additive grammar advances `Solidity.Goals.loweringBySimulation`; it
contains no typing, decoding, production or acceptance assumption. -/
namespace Solidity.Correctness.Lowering.Sim.Coverage.BooleanOperators

/-- Boolean expressions over the caller's bound Boolean names. -/
inductive Expr (names : List String) : RawExpr → Prop where
  | name {x} : x ∈ names → Expr names (.name x)
  | bool (b) : Expr names (.bool b)
  | assign {x e} : x ∈ names → Expr names e → Expr names (.assign (.name x) e)
  | not {e} : Expr names e → Expr names (.unop .not e)
  | and {a b} : Expr names a → Expr names b → Expr names (.binop .and a b)
  | or {a b} : Expr names a → Expr names b → Expr names (.binop .or a b)
  | eq {a b} : Expr names a → Expr names b → Expr names (.binop .eqB a b)
  | ne {a b} : Expr names a → Expr names b → Expr names (.binop .neB a b)
  | cond {c a b} : Expr names c → Expr names a → Expr names b → Expr names (.ternary c a b)

mutual
  /-- Boolean control statements; `inside` permits abrupt exits only in loops. -/
  inductive Stmt (names : List String) : Bool → RawStmt → Prop where
    | assign {inside x e} : x ∈ names → Expr names e →
        Stmt names inside (.assign (.name x) e)
    | block {inside ss} : Stmts names inside ss → Stmt names inside (.block ss)
    | ite {inside c a b} : Expr names c → Stmts names inside a →
        Stmts names inside b → Stmt names inside (.ite c a b)
    | whileLoop {inside spec c ss} : Expr names c → Stmts names true ss →
        Stmt names inside (.whileLoop spec c ss)
    | brk : Stmt names true .brk
    | cont : Stmt names true .cont

  /-- Finite statement sequences, with no bound on their length or nesting. -/
  inductive Stmts (names : List String) : Bool → List RawStmt → Prop where
    | nil {inside} : Stmts names inside []
    | cons {inside s ss} : Stmt names inside s → Stmts names inside ss →
        Stmts names inside (s :: ss)
end

/-- Structural inclusion of the established expression grammar. -/
theorem of_expr {names raw} (h : BooleanDomain.Expr names raw) : Expr names raw := by
  induction h with
  | name h => exact .name h
  | bool b => exact .bool b
  | assign h _ ih => exact .assign h ih
  | not _ ih => exact .not ih
  | and _ _ a b => exact .and a b
  | or _ _ a b => exact .or a b
  | eq _ _ a b => exact .eq a b

mutual
  /-- Structural inclusion preserves every control constructor. -/
  theorem of_stmt {names inside raw} : BooleanDomain.Stmt names inside raw → Stmt names inside raw
    | .assign hx he => .assign hx (of_expr he)
    | .block hs => .block (of_stmts hs)
    | .ite hc ha hb => .ite (of_expr hc) (of_stmts ha) (of_stmts hb)
    | .whileLoop hc hs => .whileLoop (of_expr hc) (of_stmts hs)
    | .brk => .brk
    | .cont => .cont
  theorem of_stmts {names inside raw} : BooleanDomain.Stmts names inside raw → Stmts names inside raw
    | .nil => .nil
    | .cons h hs => .cons (of_stmt h) (of_stmts hs)
end

end Solidity.Correctness.Lowering.Sim.Coverage.BooleanOperators

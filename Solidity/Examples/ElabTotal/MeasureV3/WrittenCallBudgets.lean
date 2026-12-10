import Solidity.Syntax.Elab.MeasureV3.WrittenCallBudgets

/-! Controls use members of the generated lists, including empty allocations,
noninitial writes and mismatched field/value lengths. They do not prove the
captured-output invariant or any recognition/reader correspondence. -/
namespace Solidity.Examples.ElabTotal.MeasureV3.WrittenCallBudgets

open Solidity Semantics ElabV3

/-- `T[2] x; x[1] = b`: select the second actual indexed write. -/
example (k : Nat) (w : ExprWeights) (h : w.unary + w.atom < w.call "#array")
    (C : Contract) (sc : ElabScope) (T : RawTy) (a b : RawExpr) (x : String) :
    (statementCallBudgetRank k w C sc (.assign (.index (.name x) (.num 1)) b)).2.1 <
      exprPotential w (.call "#array" [a, b]) := by
  apply arrayWritten_callBudget_lt k w h C sc T [a, b] x
  simp

/-- An empty recognized bytes literal still requests its allocation. -/
example (k : Nat) (w : ExprWeights) (f : String) (h : w.unary + w.atom < w.call f)
    (C : Contract) (sc : ElabScope) (args : List RawExpr) (x : String) :
    (statementCallBudgetRank k w C sc
      (.declMemory (.named "bytes") x (some (.newArr (.named "bytes") (.num 0))))).2.1 <
      exprPotential w (.call f args) := by
  apply bytesWritten_callBudget_lt k w f h C sc args [] x
  simp

/-- `x[1] = 255`: the byte writer includes a noninitial zipped member. -/
example (k : Nat) (w : ExprWeights) (f : String) (h : w.unary + w.atom < w.call f)
    (C : Contract) (sc : ElabScope) (args : List RawExpr) (x : String) :
    (statementCallBudgetRank k w C sc
      (.assign (.index (.name x) (.num 1)) (.num 255))).2.1 <
      exprPotential w (.call f args) := by
  apply bytesWritten_callBudget_lt k w f h C sc args [0, 255] x
  simp

/-- `a && b` and `a || b`: the actual selected test, with bounded capture. -/
example (k : Nat) (w : ExprWeights) (op : BinOp) (h : w.unary + w.atom < w.binary op)
    (C : Contract) (sc : ElabScope) (a captured b : RawExpr) (x : String)
    (hc : exprPotential w captured ≤ exprPotential w a) :
    (statementCallBudgetRank k w C sc
      (.ite (if op == .and then .name x else .unop .not (.name x))
        [.assign (.name x) b] [])).2.1 < exprPotential w (.binop op a b) := by
  apply shortCircuitWritten_callBudget_lt k w op h C sc a captured b x hc
  simp

/-- Struct prepass: both primitive and reference captures of an actual argument. -/
example (k : Nat) (w : ExprWeights) (f : String) (h : 0 < w.call f)
    (C : Contract) (sc : ElabScope) (a b : RawExpr) (T : RawTy) (x : String) :
    (statementCallBudgetRank k w C sc (.decl T x (some b))).2.1 <
      exprPotential w (.call f [a, b]) ∧
    (statementCallBudgetRank k w C sc (.declMemory T x (some b))).2.1 <
      exprPotential w (.call f [a, b]) := by
  constructor
  · exact structInput_callBudget_lt k w f h C sc [a, b] b (by simp) T x _ (.inl rfl)
  · exact structInput_callBudget_lt k w f h C sc [a, b] b (by simp) T x _ (.inr rfl)

/-- `x.g = a`: arbitrary metadata, with more values than fields. -/
example {α : Type} (k : Nat) (w : ExprWeights) (f : String)
    (h : w.unary + w.atom < w.call f) (C : Contract) (sc : ElabScope)
    (g : String) (metadata : α) (a b : RawExpr) (x : String) :
    (statementCallBudgetRank k w C sc (.assign (.field (.name x) g) a)).2.1 <
      exprPotential w (.call f [a, b]) := by
  apply structWritten_callBudget_lt k w f h C sc [(g, metadata)] [a, b] x
  simp

private def tight : ExprWeights :=
  ⟨0, 2, fun _ => 2, 0, 0, fun _ => 0, fun _ => 2, 0, 0⟩

/-- Equality in the reserve inequality does not suffice for an actual array write. -/
example (k : Nat) (C : Contract) (sc : ElabScope) :
    ¬ (statementCallBudgetRank k tight C sc
      (.assign (.index (.name "x") (.num 0)) (.num 7))).2.1 <
      exprPotential tight (.call "#array" [.num 7]) := by
  simp [statementCallBudgetRank, ElabLoopMeasure.stmtCount, RawStmt.flatMapDeep,
    statementCallExprs, RawStmt.exprs, exprPotentials, exprPotential, tight]

/-- Equality in the bytes reserve already fails on the empty allocation. -/
example (k : Nat) (C : Contract) (sc : ElabScope) :
    ¬ (statementCallBudgetRank k tight C sc
      (.declMemory (.named "bytes") "x" (some (.newArr (.named "bytes") (.num 0))))).2.1 <
      exprPotential tight (.call "bytes" []) := by
  simp [statementCallBudgetRank, ElabLoopMeasure.stmtCount, RawStmt.flatMapDeep,
    statementCallExprs, RawStmt.exprs, exprPotentials, exprPotential, tight]

/-- The negated OR test needs a strict reserve, even with an unchanged capture. -/
example (k : Nat) (C : Contract) (sc : ElabScope) :
    ¬ (statementCallBudgetRank k tight C sc
      (.ite (.unop .not (.name "x")) [.assign (.name "x") (.bool false)] [])).2.1 <
      exprPotential tight (.binop .or (.bool true) (.bool false)) := by
  simp [statementCallBudgetRank, ElabLoopMeasure.stmtCount, ElabLoopMeasure.listCount,
    RawStmt.flatMapDeep, statementCallExprs, RawStmt.exprs, exprPotentials, exprPotential, tight]

/-- A zero constructor reserve cannot strictly dominate its input declaration. -/
example (k : Nat) (C : Contract) (sc : ElabScope) :
    let w := { tight with call := fun _ => 0 }
    ¬ (statementCallBudgetRank k w C sc (.decl (.named "uint") "x" (some (.num 7)))).2.1 <
      exprPotential w (.call "S" [.num 7]) := by
  simp [statementCallBudgetRank, ElabLoopMeasure.stmtCount, RawStmt.flatMapDeep,
    statementCallExprs, RawStmt.exprs, exprPotentials, exprPotential, tight]

/-- Equality in the struct reserve fails on an actual field write. -/
example (k : Nat) (C : Contract) (sc : ElabScope) :
    ¬ (statementCallBudgetRank k tight C sc
      (.assign (.field (.name "x") "g") (.num 7))).2.1 <
      exprPotential tight (.call "S" [.num 7]) := by
  simp [statementCallBudgetRank, ElabLoopMeasure.stmtCount, RawStmt.flatMapDeep,
    statementCallExprs, RawStmt.exprs, exprPotentials, exprPotential, tight]

end Solidity.Examples.ElabTotal.MeasureV3.WrittenCallBudgets

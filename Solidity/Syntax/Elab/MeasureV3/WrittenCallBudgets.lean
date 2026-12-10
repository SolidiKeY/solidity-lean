import Solidity.Syntax.Elab.MeasureV3

/-!
# Written-program call-budget bounds

Strict bounds for generated statements, retaining the actual membership and
reserve premises. This leaf does not assemble the knot rank or prove totality.
-/
namespace Solidity.ElabV3

open Semantics

/-- Every actual array-literal allocation or indexed write fits below the
source call's potential when its reserve pays for the introduced index target.
No positivity is imposed on the other weights or on the loop cost. -/
theorem arrayWritten_callBudget_lt (loopCost : Nat) (w : ExprWeights)
    (reserve : w.unary + w.atom < w.call "#array") (C : Contract)
    (sc : ElabScope) (T : RawTy) (args : List RawExpr) (x : String)
    (s : RawStmt)
    (hs : s ∈ .declMemory (.fixed T args.length) x none ::
      args.zipIdx.map (fun (a, i) => RawStmt.assign (.index (.name x) (.num i)) a)) :
    (statementCallBudgetRank loopCost w C sc s).2.1 <
      exprPotential w (.call "#array" args) := by
  simp only [List.mem_cons, List.mem_map] at hs
  rcases hs with rfl | ⟨⟨a, i⟩, hi, rfl⟩
  · simp [statementCallBudgetRank, ElabLoopMeasure.stmtCount,
      RawStmt.flatMapDeep, statementCallExprs, RawStmt.exprs, exprPotentials,
      exprPotential] <;> omega
  · have ha := argument_le w (List.fst_mem_of_mem_zipIdx hi)
    change exprPotential w a ≤ exprPotentials w args at ha
    simp [statementCallBudgetRank, ElabLoopMeasure.stmtCount,
      RawStmt.flatMapDeep, statementCallExprs, RawStmt.exprs, exprPotentials,
      exprPotential] <;> omega

/-- The dynamic bytes allocation and every literal write have the same fixed
unary budget, including the first callback for an empty recognized literal.
Recognition is supplied by the actual-arm consumer, not assumed for other calls. -/
theorem bytesWritten_callBudget_lt (loopCost : Nat) (w : ExprWeights)
    (f : String) (reserve : w.unary + w.atom < w.call f) (C : Contract)
    (sc : ElabScope) (args : List RawExpr) (bs : List Nat) (x : String)
    (s : RawStmt)
    (hs : s ∈ .declMemory (.named "bytes") x
        (some (.newArr (.named "bytes") (.num bs.length))) ::
      bs.zipIdx.map (fun (b, i) => RawStmt.assign (.index (.name x) (.num i)) (.num b))) :
    (statementCallBudgetRank loopCost w C sc s).2.1 <
      exprPotential w (.call f args) := by
  simp only [List.mem_cons, List.mem_map] at hs
  rcases hs with rfl | ⟨⟨b, i⟩, _, rfl⟩ <;>
    simp [statementCallBudgetRank, ElabLoopMeasure.stmtCount,
      RawStmt.flatMapDeep, statementCallExprs, RawStmt.exprs, exprPotentials,
      exprPotential] <;> omega

/-- Each selected short-circuit statement fits below its source operator once
the operator reserve pays the generated test and the left output is bounded.
The output invariant is explicit; it is not inferred from callback success. -/
theorem shortCircuitWritten_callBudget_lt (loopCost : Nat) (w : ExprWeights)
    (op : BinOp) (reserve : w.unary + w.atom < w.binary op)
    (C : Contract) (sc : ElabScope) (a captured b : RawExpr) (x : String)
    (hcaptured : exprPotential w captured ≤ exprPotential w a) (s : RawStmt)
    (hs : s ∈ [RawStmt.decl (.named "bool") x (some captured),
      .ite (if op == .and then .name x else .unop .not (.name x))
        [.assign (.name x) b] []]) :
    (statementCallBudgetRank loopCost w C sc s).2.1 <
      exprPotential w (.binop op a b) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · simp [statementCallBudgetRank, ElabLoopMeasure.stmtCount,
      RawStmt.flatMapDeep, statementCallExprs, RawStmt.exprs,
      exprPotentials, exprPotential] <;> omega
  · by_cases hop : op == .and <;>
      simp [hop, statementCallBudgetRank, ElabLoopMeasure.stmtCount,
        ElabLoopMeasure.listCount, RawStmt.flatMapDeep, statementCallExprs,
        RawStmt.exprs, exprPotentials, exprPotential] <;> omega


/-- The IR struct prepass requests one declaration for each original argument.
Both primitive and reference declarations fit below the source constructor. -/
theorem structInput_callBudget_lt (loopCost : Nat) (w : ExprWeights)
    (f : String) (reserve : 0 < w.call f) (C : Contract) (sc : ElabScope)
    (args : List RawExpr) (a : RawExpr) (ha : a ∈ args) (T : RawTy) (x : String)
    (s : RawStmt) (hs : s = .decl T x (some a) ∨ s = .declMemory T x (some a)) :
    (statementCallBudgetRank loopCost w C sc s).2.1 <
      exprPotential w (.call f args) := by
  have harg := argument_le w ha
  rcases hs with rfl | rfl <;>
    simp [statementCallBudgetRank, ElabLoopMeasure.stmtCount,
      RawStmt.flatMapDeep, statementCallExprs, RawStmt.exprs,
      exprPotentials, exprPotential] <;> omega

/-- The final struct allocation and field writes fit below their constructor.
This covers any field metadata and does not assume the field/value lengths agree. -/
theorem structWritten_callBudget_lt {α : Type} (loopCost : Nat) (w : ExprWeights)
    (f : String) (reserve : w.unary + w.atom < w.call f) (C : Contract)
    (sc : ElabScope) (flds : List (String × α)) (args : List RawExpr) (x : String)
    (s : RawStmt)
    (hs : s ∈ .declMemory (.named f) x none ::
      (flds.zip args).map (fun ((g, _), a) => RawStmt.assign (.field (.name x) g) a)) :
    (statementCallBudgetRank loopCost w C sc s).2.1 <
      exprPotential w (.call f args) := by
  simp only [List.mem_cons, List.mem_map] at hs
  rcases hs with rfl | ⟨⟨⟨g, ty⟩, a⟩, hi, rfl⟩
  · simp [statementCallBudgetRank, ElabLoopMeasure.stmtCount,
      RawStmt.flatMapDeep, statementCallExprs, RawStmt.exprs,
      exprPotentials, exprPotential] <;> omega
  · have ha := argument_le w (List.of_mem_zip hi).2
    simp [statementCallBudgetRank, ElabLoopMeasure.stmtCount,
      RawStmt.flatMapDeep, statementCallExprs, RawStmt.exprs,
      exprPotentials, exprPotential] <;> omega

end Solidity.ElabV3

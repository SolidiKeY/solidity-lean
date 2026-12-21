import Solidity.Yul.ClosedRun

/-! Exact local-word update laws for the closed evaluator. These are calculus
preparation, not a Source statement/dirty-bit embedding or full Y09 rule table.
The distinct-target premise is genuine; independent source paths alone do not
prove distinct intrinsic slots for an arbitrary supplied symbol table. -/
namespace Solidity.Yul.Closed

theorem writeTarget_same {n} (index : Fin n) (value : Word) (vars : Values n) :
    writeTarget (.local index) value vars index = value := by
  change (if index = index then value else vars index) = value
  rw [if_pos rfl]

theorem writeTarget_other {n} (target index : Fin n) (value : Word) (vars : Values n)
    (different : index ≠ target) :
    writeTarget (.local target) value vars index = vars index := by
  change (if index = target then value else vars index) = vars index
  rw [if_neg different]



theorem evalStmt_assign (fuel : Nat) {F c n r} (environment : FunctionEnv F)
    (he : EnvWordP environment) (targets : Fin r → Target [] n) (e : Expr F [] n r)
    (h : StmtWordP (Stmt.assign (c := c) targets e)) (vars : Values n) :
    evalStmt (fuel+1) environment he (Stmt.assign (c := c) targets e) h vars =
      (do let values ← evalExpr fuel environment he e h.2 vars
          pure ⟨writeValues r targets values vars, .normal⟩) := rfl

theorem collectValues_allSome (arity : Nat) (values : Values arity) :
    collectValues arity (fun i => some (values i)) = some values := by
  induction arity with
  | zero =>
    change some Fin.elim0 = some values
    congr 1
    funext i
    exact Fin.elim0 i
  | succ arity ih =>
    change (collectValues arity (fun i => some (values i.castSucc))).bind
      (fun rest => some (Fin.lastCases (values (Fin.last arity)) rest)) = some values
    rw [ih]
    change some (Fin.lastCases (values (Fin.last arity)) (fun i => values i.castSucc)) = some values
    congr 1
    funext i
    apply Fin.lastCases (motive := fun i =>
      Fin.lastCases (values (Fin.last arity)) (fun i => values i.castSucc) i = values i) ?_ ?_ i
    · exact Fin.lastCases_last
    · intro i
      exact Fin.lastCases_castSucc i

theorem evalExpr_pure_literals (fuel : Nat) {F n a} (environment : FunctionEnv F)
    (he : EnvWordP environment) (op : Pure a) (inputs : Values a)
    (h : ExprWordP (Expr.builtin (F := F) (X := []) (n := n)
      (.pure op) (fun i => .literal (inputs i)))) (vars : Values n) :
    evalExpr (fuel+2) environment he (.builtin (.pure op) (fun i => .literal (inputs i))) h vars =
      some (fun _ => op.eval inputs) := by
  rw [evalExpr_builtin (fuel+1) environment he _ (.pure op)]
  change (collectValues a (fun i => some (inputs i))).bind
    (fun inputs => some (fun _ => op.eval inputs)) = _
  rw [collectValues_allSome]
  rfl

/-- Actual whole-statement landing for a literal assignment. The raw input
word survives exactly; this is a Yul-local law, not a Solidity pipeline theorem. -/
theorem evalStmt_assign_literal (fuel : Nat) {F c n} (environment : FunctionEnv F)
    (he : EnvWordP environment) (target : Fin n) (value : Word)
    (h : StmtWordP (Stmt.assign (F := F) (c := c)
      (fun _ : Fin 1 => .local target) (.literal value))) (vars : Values n) :
    evalStmt (fuel+2) environment he
      (Stmt.assign (c := c) (fun _ : Fin 1 => .local target) (.literal value)) h vars =
      some ⟨writeTarget (.local target) value vars, .normal⟩ := rfl

/-- A pure-builtin assignment lands with its exact EVM word result for all26
operations, including zero divisors. It has no Solidity Panic branch. -/
theorem evalStmt_assign_pure_literals (fuel : Nat) {F c n a} (environment : FunctionEnv F)
    (he : EnvWordP environment) (target : Fin n) (op : Pure a) (inputs : Values a)
    (h : StmtWordP (Stmt.assign (F := F) (c := c)
      (fun _ : Fin 1 => .local target)
      (.builtin (.pure op) (fun i => .literal (inputs i))))) (vars : Values n) :
    evalStmt (fuel+3) environment he
      (Stmt.assign (c := c) (fun _ : Fin 1 => .local target)
        (.builtin (.pure op) (fun i => .literal (inputs i)))) h vars =
      some ⟨writeTarget (.local target) (op.eval inputs) vars, .normal⟩ := by
  rw [evalStmt_assign, evalExpr_pure_literals]
  rfl

end Solidity.Yul.Closed

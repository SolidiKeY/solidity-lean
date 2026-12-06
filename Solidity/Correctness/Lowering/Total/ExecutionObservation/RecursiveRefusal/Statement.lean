import Solidity.Source.AssumptionV2.StatementTraversal

/-! Statement-edge propagation for `Solidity.Goals.lowerLoopsCorrect`.
The receipt is retained verbatim; these exports do not assert root reachability. -/
namespace Solidity.Source.AssumptionV2.Traversal

private theorem statement_bind_refused {E Γ α β} (action : AM E Γ α)
    (next : α → AM E Γ β) (before : State E Γ) (receipt : Refusal E)
    (refused : (action.run before).1 = .error (.refused receipt)) :
    ((action >>= next).run before).1 = .error (.refused receipt) := by
  rw [AM.run_bind]
  rcases step : action.run before with ⟨result, after⟩
  rw [step] at refused
  cases refused
  rfl

private theorem statement_match_refused {E Γ α β} (action : AM E Γ α)
    (next : α → AM E Γ β) (before : State E Γ) (receipt : Refusal E)
    (refused : (action.run before).1 = .error (.refused receipt)) :
    (match action.run before with
      | (.ok value, after) => (next value).run after
      | (.error why, after) => (.error why, after)).1 = .error (.refused receipt) := by
  rcases step : action.run before with ⟨result, after⟩
  rw [step] at refused
  cases refused
  rfl

private theorem statement_sub_refused {E Γ Δ α} (locals : Locals E.layout Δ)
    (action : AM E Δ α) (before : State E Γ) (receipt : Refusal E)
    (refused : (action.run (locals, before.2)).1 = .error (.refused receipt)) :
    ((AM.sub locals action).run before).1 = .error (.refused receipt) := by
  rcases step : action.run (locals, before.2) with ⟨result, after⟩
  simp only [AM.sub, ExceptT.run, ExceptT.mk] at step refused ⊢
  rw [step] at refused ⊢
  cases refused
  rfl

/-- A refusing guard expression interrupts its enclosing statement before
checking its Boolean value or entering the continuation. -/
theorem statement_guard_refusal_propagates {E R M k Γ Δ}
    (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan)
    (n F known path calls nps ph) (guard : Guard E Γ) (next : Stmt E R M k Γ Δ)
    (locals : Locals E.layout Γ) (before : State E []) (receipt : Refusal E)
    (refused : (Config.of n (.expression F known (path ++ [0]) calls guard.expression)
      (locals, before.2)).Refused G program plan receipt) :
    (Config.of (n+1) (.statement F known path calls nps ph (.assume guard next) locals)
      before).Refused G program plan receipt := by
  change ((StatementStep.run G F n nps ph plan known
    ((family G program plan n).statementCalls known) path calls (.assume guard next) locals).run before).1 = _
  unfold StatementStep.run
  apply statement_bind_refused
  apply statement_sub_refused
  have boolean : ((((family G program plan n).blockCalls known).boolean F
      (path ++ [0]) calls guard.expression).run (locals, before.2)).1 =
        .error (.refused receipt) := by
    unfold BlockCalls.boolean
    exact statement_bind_refused _ _ _ receipt refused
  rcases step : (((family G program plan n).blockCalls known).boolean F
    (path ++ [0]) calls guard.expression).run (locals, before.2) with ⟨result, after⟩
  rw [step] at boolean
  cases boolean
  change (match (((family G program plan n).blockCalls known).boolean F
    (path ++ [0]) calls guard.expression).run (locals, before.2) with
    | (.error why, after) => (Except.error (α := Unit) why, after)
    | (.ok true, after) => (Except.ok (ε := Halt E) (), after)
    | (.ok false, after) => (Except.error (α := Unit) (.refused ⟨Γ,
        point G plan F known nps ph path calls (.statement guard next),
        (locals, before.2), after⟩), after)).1 = _
  rw [step]

/-- Successful checking selects exactly the retained next statement and state. -/
theorem statement_next_refusal_propagates {E R M k Γ Δ}
    (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan)
    (n F known path calls nps ph) (guard : Guard E Γ) (next : Stmt E R M k Γ Δ)
    (locals afterLocals : Locals E.layout Γ) (before after : State E [])
    (prior : (AM.sub locals (AM.check (((family G program plan n).blockCalls known).boolean F (path ++ [0]) calls)
      (point G plan F known nps ph path calls (.statement guard next)))).run before =
        (.ok ((), afterLocals), after)) (receipt : Refusal E)
    (refused : (Config.of n (.statement F known (path ++ [1]) calls nps ph next afterLocals)
      after).Refused G program plan receipt) :
    (Config.of (n+1) (.statement F known path calls nps ph (.assume guard next) locals)
      before).Refused G program plan receipt := by
  change ((StatementStep.run G F n nps ph plan known
    ((family G program plan n).statementCalls known) path calls (.assume guard next) locals).run before).1 = _
  simp only [StatementStep.run, Family.statementCalls, Family.itemsCalls, point,
    AM.run_bind] at prior ⊢
  rw [prior]
  exact refused

/-- Both decorated and legacy blocks return a child refusal before closing locals. -/
theorem statement_block_refusal_propagates {E R M k Γ Δ}
    (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan)
    (n F known path calls nps ph) (parent : Stmt E R M k Γ Γ) (body : Items E R M k Γ Δ)
    (shape : StatementBlock parent body) (locals : Locals E.layout Γ)
    (before : State E []) (receipt : Refusal E)
    (refused : (Config.of n (.items F known (path ++ [0]) calls nps ph body locals)
      before).Refused G program plan receipt) :
    (Config.of (n+1) (.statement F known path calls nps ph parent locals)
      before).Refused G program plan receipt := by
  cases shape <;>
    change ((StatementStep.block ((family G program plan n).statementCalls known)
      F nps ph path calls _ locals).run before).1 = _
  all_goals
    unfold StatementStep.block
    exact statement_bind_refused _ _ before receipt refused

/-- Branch conditions run before either selected arm, with the caller's locals. -/
theorem statement_condition_refusal_propagates {E R M k Γ Δ Θ}
    (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan)
    (n F known path calls nps ph) (parent : Stmt E R M k Γ Γ) (cond : RExpr E Γ .bool)
    (yes : Stmt E R M k Γ Δ) (no : Option (Stmt E R M k Γ Θ))
    (shape : StatementBranch parent cond yes no) (locals : Locals E.layout Γ)
    (before : State E []) (receipt : Refusal E)
    (refused : (Config.of n (.expression F known (path ++ [0]) calls cond)
      (locals, before.2)).Refused G program plan receipt) :
    (Config.of (n+1) (.statement F known path calls nps ph parent locals)
      before).Refused G program plan receipt := by
  cases shape <;>
    change ((StatementStep.branch ((family G program plan n).statementCalls known)
      F nps ph path calls cond _ _ locals).run before).1 = _
  all_goals
    unfold StatementStep.branch
    apply statement_bind_refused
    exact statement_sub_refused locals _ before receipt refused

private theorem statement_branch_shape {E R M k Γ Δ Θ}
    (G : Glob E) (F : Fr) (n nps : Nat) (ph : Option (Continuation E))
    (plan : FailureExecution.RuntimePlan) (known : Bool) (ops : StatementCalls E)
    (path : List Nat) (calls : List Decl) (parent : Stmt E R M k Γ Γ)
    (cond : RExpr E Γ .bool) (yes : Stmt E R M k Γ Δ)
    (no : Option (Stmt E R M k Γ Θ)) (shape : StatementBranch parent cond yes no)
    (locals : Locals E.layout Γ) :
    StatementStep.run G F n nps ph plan known ops path calls parent locals =
      StatementStep.branch ops F nps ph path calls cond yes no locals := by
  cases shape <;> rfl

private theorem statement_branch_selected {E R M k Γ Δ Θ}
    (ops : StatementCalls E) (F : Fr) (nps : Nat) (ph : Option (Continuation E))
    (path : List Nat) (calls : List Decl) (cond : RExpr E Γ .bool)
    (yes : Stmt E R M k Γ Δ) (no : Option (Stmt E R M k Γ Θ))
    (locals next : Locals E.layout Γ) (value : RVal E.layout .bool)
    (before middle after : State E []) (readValue : Val E.layout .bool)
    (prior : (AM.sub locals (ops.expression F (path ++ [0]) calls cond)).run before =
      (.ok (value, next), middle))
    (read : (AM.lift (Solidity.Source.getV value)).run middle = (.ok readValue, after)) :
    (StatementStep.branch ops F nps ph path calls cond yes no locals).run before =
      (match readValue with
      | .bool true => do
          AM.lift (Solidity.Source.EM.lift (← ops.statement F (path ++ [1]) calls nps ph yes next).close)
      | _ => match no with
        | none => pure (.normal next)
        | some no => do
          AM.lift (Solidity.Source.EM.lift (← ops.statement F (path ++ [2]) calls nps ph no next).close)).run after := by
  unfold StatementStep.branch
  rw [AM.run_bind, prior]
  simp only
  rw [AM.run_bind, read]
  rfl

/-- The true arm propagates only after the actual expression and true read. -/
theorem statement_yes_refusal_propagates {E R M k Γ Δ Θ}
    (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan)
    (n F known path calls nps ph) (parent : Stmt E R M k Γ Γ) (cond : RExpr E Γ .bool)
    (yes : Stmt E R M k Γ Δ) (no : Option (Stmt E R M k Γ Θ))
    (shape : StatementBranch parent cond yes no) (locals next : Locals E.layout Γ)
    (value : RVal E.layout .bool) (before middle after : State E [])
    (prior : (AM.sub locals ((family G program plan n).expression F known (path ++ [0]) calls cond)).run before =
      (.ok (value, next), middle))
    (read : (AM.lift (Solidity.Source.getV value)).run middle = (.ok (.bool true), after))
    (receipt : Refusal E)
    (refused : (Config.of n (.statement F known (path ++ [1]) calls nps ph yes next)
      after).Refused G program plan receipt) :
    (Config.of (n+1) (.statement F known path calls nps ph parent locals)
      before).Refused G program plan receipt := by
  change ((StatementStep.run G F n nps ph plan known
    ((family G program plan n).statementCalls known) path calls parent locals).run before).1 = _
  rw [statement_branch_shape (shape := shape)]
  rw [statement_branch_selected _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ prior read]
  exact statement_bind_refused _ _ after receipt refused

/-- The false arm uses the exact non-true decoded value and selected state. -/
theorem statement_no_refusal_propagates {E R M k Γ Δ Θ}
    (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan)
    (n F known path calls nps ph) (parent : Stmt E R M k Γ Γ) (cond : RExpr E Γ .bool)
    (yes : Stmt E R M k Γ Δ) (no : Stmt E R M k Γ Θ)
    (shape : StatementBranch parent cond yes (some no)) (locals next : Locals E.layout Γ)
    (value : RVal E.layout .bool) (readValue : Val E.layout .bool) (notTrue : readValue ≠ .bool true)
    (before middle after : State E [])
    (prior : (AM.sub locals ((family G program plan n).expression F known (path ++ [0]) calls cond)).run before =
      (.ok (value, next), middle))
    (read : (AM.lift (Solidity.Source.getV value)).run middle = (.ok readValue, after))
    (receipt : Refusal E)
    (refused : (Config.of n (.statement F known (path ++ [2]) calls nps ph no next)
      after).Refused G program plan receipt) :
    (Config.of (n+1) (.statement F known path calls nps ph parent locals)
      before).Refused G program plan receipt := by
  change ((StatementStep.run G F n nps ph plan known
    ((family G program plan n).statementCalls known) path calls parent locals).run before).1 = _
  rw [statement_branch_shape (shape := shape)]
  rw [statement_branch_selected _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ prior read]
  split
  · contradiction
  · exact statement_bind_refused _ _ after receipt refused

/-- Initializer refusal precedes loop entry, including under legacy exposure. -/
theorem statement_for_init_refusal_propagates {E R M l u Γ Δ Θ}
    (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan)
    (n F known path calls nps ph) (parent : Stmt E R M ⟨l,u⟩ Γ Γ)
    (init : Stmt E R M ⟨true,u⟩ Γ Δ) cond post (body : Stmt E R M ⟨true,u⟩ Δ Θ)
    (shape : StatementFor parent init cond post body) (locals : Locals E.layout Γ)
    (before : State E []) (receipt : Refusal E)
    (refused : (Config.of n (.statement F known (path ++ [0]) calls nps ph init locals)
      before).Refused G program plan receipt) :
    (Config.of (n+1) (.statement F known path calls nps ph parent locals)
      before).Refused G program plan receipt := by
  cases shape <;>
    change ((StatementStep.forLoop ((family G program plan n).statementCalls known)
      F nps ph path calls _ cond post _ locals).run before).1 = _
  all_goals
    unfold StatementStep.forLoop
    exact statement_bind_refused _ _ before receipt refused

/-- Loop entry retains the successful normal initializer and its resulting state. -/
theorem statement_for_loop_refusal_propagates {E R M l u Γ Δ Θ}
    (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan)
    (n F known path calls nps ph) (parent : Stmt E R M ⟨l,u⟩ Γ Γ)
    (init : Stmt E R M ⟨true,u⟩ Γ Δ) cond post (body : Stmt E R M ⟨true,u⟩ Δ Θ)
    (shape : StatementFor parent init cond post body) (locals : Locals E.layout Γ)
    (next : Locals E.layout Δ) (before after : State E [])
    (prior : ((family G program plan n).statement F known (path ++ [0]) calls nps ph init locals).run before =
      (.ok (.normal next), after)) (receipt : Refusal E)
    (refused : (Config.of n (.loop F known (path ++ [1]) calls nps ph cond post body next)
      after).Refused G program plan receipt) :
    (Config.of (n+1) (.statement F known path calls nps ph parent locals)
      before).Refused G program plan receipt := by
  cases shape <;>
    change ((StatementStep.forLoop ((family G program plan n).statementCalls known)
      F nps ph path calls _ cond post _ locals).run before).1 = _
  all_goals
    simp only [StatementStep.forLoop, Family.statementCalls, Family.itemsCalls,
      Family.blockCalls, AM.run_bind, prior]
    apply statement_match_refused
    exact refused

/-- A while condition propagates before selecting a body or an ordinary exit. -/
theorem statement_while_condition_refusal_propagates {E R M l u Γ Δ}
    (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan)
    (n F known path calls nps ph) (parent : Stmt E R M ⟨l,u⟩ Γ Γ)
    (cond : RExpr E Γ .bool) (body : Stmt E R M ⟨true,u⟩ Γ Δ)
    (shape : StatementWhile parent cond body) (locals : Locals E.layout Γ)
    (before : State E []) (receipt : Refusal E)
    (refused : (Config.of n (.expression F known (path ++ [0]) calls cond)
      (locals, before.2)).Refused G program plan receipt) :
    (Config.of (n+1) (.statement F known path calls nps ph parent locals)
      before).Refused G program plan receipt := by
  suffices actual : ((StatementStep.whileLoop ((family G program plan n).statementCalls known)
      F nps ph path calls (lp := l) cond body locals).run before).1 = .error (.refused receipt) by
    cases shape <;> exact actual
  unfold StatementStep.whileLoop
  apply statement_bind_refused
  exact statement_sub_refused locals _ before receipt refused

/-- The selected while body retains the actual condition evaluation and true read. -/
theorem statement_while_body_refusal_propagates {E R M l u Γ Δ}
    (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan)
    (n F known path calls nps ph) (parent : Stmt E R M ⟨l,u⟩ Γ Γ)
    (cond : RExpr E Γ .bool) (body : Stmt E R M ⟨true,u⟩ Γ Δ)
    (shape : StatementWhile parent cond body) (locals next : Locals E.layout Γ)
    (value : RVal E.layout .bool) (before middle after : State E [])
    (prior : (AM.sub locals ((family G program plan n).expression F known (path ++ [0]) calls cond)).run before =
      (.ok (value, next), middle))
    (read : (AM.lift (Solidity.Source.getV value)).run middle = (.ok (.bool true), after))
    (receipt : Refusal E)
    (refused : (Config.of n (.statement F known (path ++ [1]) calls nps ph body next)
      after).Refused G program plan receipt) :
    (Config.of (n+1) (.statement F known path calls nps ph parent locals)
      before).Refused G program plan receipt := by
  suffices actual : ((StatementStep.whileLoop ((family G program plan n).statementCalls known)
      F nps ph path calls (lp := l) cond body locals).run before).1 = .error (.refused receipt) by
    cases shape <;> exact actual
  simp only [StatementStep.whileLoop, Family.statementCalls, Family.itemsCalls,
    Family.blockCalls, AM.run_bind, prior, read]
  exact statement_match_refused _ _ after receipt refused

/-- Normal restoration and continue resume the same decorated while child,
with the successful body state and the original identical refusal receipt. -/
theorem statement_while_again_refusal_propagates {E R M l u Γ Δ}
    (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan)
    (n F known path calls nps ph) (parent : Stmt E R M ⟨l,u⟩ Γ Γ)
    (cond : RExpr E Γ .bool) (body : Stmt E R M ⟨true,u⟩ Γ Δ)
    (shape : StatementWhile parent cond body) (locals next restored : Locals E.layout Γ)
    (value : RVal E.layout .bool) (out : Out E.layout Γ Δ)
    (before middle after afterBody : State E [])
    (prior : (AM.sub locals ((family G program plan n).expression F known (path ++ [0]) calls cond)).run before =
      (.ok (value, next), middle))
    (read : (AM.lift (Solidity.Source.getV value)).run middle = (.ok (.bool true), after))
    (bodyRun : ((family G program plan n).statement F known (path ++ [1]) calls nps ph body next).run after =
      (.ok out, afterBody)) (resumed : StatementResume out restored) (receipt : Refusal E)
    (refused : (Config.of n (.statement F known path calls nps ph
      (.whileLoop (l := l) cond body) restored) afterBody).Refused G program plan receipt) :
    (Config.of (n+1) (.statement F known path calls nps ph parent locals)
      before).Refused G program plan receipt := by
  suffices actual : ((StatementStep.whileLoop ((family G program plan n).statementCalls known)
      F nps ph path calls (lp := l) cond body locals).run before).1 = .error (.refused receipt) by
    cases shape <;> exact actual
  simp only [StatementStep.whileLoop, Family.statementCalls, Family.itemsCalls,
    Family.blockCalls, AM.run_bind, prior, read, bodyRun]
  cases resumed with
  | normal final restored restoration =>
    have restoredRun : (AM.lift (Solidity.Source.EM.lift (final.restore Γ))).run afterBody =
        (.ok restored, afterBody) := by rw [restoration]; rfl
    simp only [AM.run_bind, restoredRun]
    exact refused
  | cont final => exact refused

/-- A do/while body refuses before any restoration or condition evaluation. -/
theorem statement_do_body_refusal_propagates {E R M l u Γ Δ}
    (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan)
    (n F known path calls nps ph) (parent : Stmt E R M ⟨l,u⟩ Γ Γ)
    (body : Stmt E R M ⟨true,u⟩ Γ Δ) (cond : RExpr E Γ .bool)
    (shape : statementHead parent = .doWhile body cond) (locals : Locals E.layout Γ)
    (before : State E []) (receipt : Refusal E)
    (refused : (Config.of n (.statement F known (path ++ [0]) calls nps ph body locals)
      before).Refused G program plan receipt) :
    (Config.of (n+1) (.statement F known path calls nps ph parent locals)
      before).Refused G program plan receipt := by
  change ((StatementStep.run G F n nps ph plan known
    ((family G program plan n).statementCalls known) path calls parent locals).run before).1 = _
  rw [← statementHead_run G F n nps ph plan known _ path calls parent locals, shape]
  simp only [StatementStep.run, StatementStep.doWhile, pure_bind]
  exact statement_bind_refused _ _ before receipt refused

/-- The do/while condition uses the successful body's restored or continued locals. -/
theorem statement_do_condition_refusal_propagates {E R M l u Γ Δ}
    (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan)
    (n F known path calls nps ph) (parent : Stmt E R M ⟨l,u⟩ Γ Γ)
    (body : Stmt E R M ⟨true,u⟩ Γ Δ) (cond : RExpr E Γ .bool)
    (shape : statementHead parent = .doWhile body cond) (locals restored : Locals E.layout Γ)
    (out : Out E.layout Γ Δ) (before afterBody : State E [])
    (bodyRun : ((family G program plan n).statement F known (path ++ [0]) calls nps ph body locals).run before =
      (.ok out, afterBody)) (resumed : StatementResume out restored) (receipt : Refusal E)
    (refused : (Config.of n (.expression F known (path ++ [1]) calls cond)
      (restored, afterBody.2)).Refused G program plan receipt) :
    (Config.of (n+1) (.statement F known path calls nps ph parent locals)
      before).Refused G program plan receipt := by
  change ((StatementStep.run G F n nps ph plan known
    ((family G program plan n).statementCalls known) path calls parent locals).run before).1 = _
  rw [← statementHead_run G F n nps ph plan known _ path calls parent locals, shape]
  simp only [StatementStep.run, StatementStep.doWhile, Family.statementCalls, Family.itemsCalls,
    Family.blockCalls, pure_bind, AM.run_bind, bodyRun]
  cases resumed with
  | normal final restored restoration =>
    have restoredRun : (AM.lift (Solidity.Source.EM.lift (final.restore Γ))).run afterBody =
        (.ok restored, afterBody) := by rw [restoration]; rfl
    simp only [AM.run_bind, restoredRun]
    exact statement_match_refused _ _ afterBody receipt (statement_sub_refused restored _ afterBody receipt refused)
  | cont final =>
    simp only [AM.run_bind]
    exact statement_match_refused _ _ afterBody receipt (statement_sub_refused _ _ afterBody receipt refused)

/-- Do/while recurrence retains the actual body, restoration, condition and true read. -/
theorem statement_do_again_refusal_propagates {E R M l u Γ Δ}
    (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan)
    (n F known path calls nps ph) (parent : Stmt E R M ⟨l,u⟩ Γ Γ)
    (body : Stmt E R M ⟨true,u⟩ Γ Δ) (cond : RExpr E Γ .bool)
    (shape : statementHead parent = .doWhile body cond) (locals restored next : Locals E.layout Γ)
    (value : RVal E.layout .bool) (out : Out E.layout Γ Δ) (before afterBody middle after : State E [])
    (bodyRun : ((family G program plan n).statement F known (path ++ [0]) calls nps ph body locals).run before =
      (.ok out, afterBody)) (resumed : StatementResume out restored)
    (prior : (AM.sub restored ((family G program plan n).expression F known (path ++ [1]) calls cond)).run afterBody =
      (.ok (value, next), middle))
    (read : (AM.lift (Solidity.Source.getV value)).run middle = (.ok (.bool true), after)) (receipt : Refusal E)
    (refused : (Config.of n (.statement F known path calls nps ph
      (.doWhile (l := l) body cond) next) after).Refused G program plan receipt) :
    (Config.of (n+1) (.statement F known path calls nps ph parent locals)
      before).Refused G program plan receipt := by
  change ((StatementStep.run G F n nps ph plan known
    ((family G program plan n).statementCalls known) path calls parent locals).run before).1 = _
  rw [← statementHead_run G F n nps ph plan known _ path calls parent locals, shape]
  simp only [StatementStep.run, StatementStep.doWhile, Family.statementCalls, Family.itemsCalls,
    Family.blockCalls, pure_bind, AM.run_bind, bodyRun]
  cases resumed with
  | normal final restored restoration =>
    have restoredRun : (AM.lift (Solidity.Source.EM.lift (final.restore Γ))).run afterBody =
        (.ok restored, afterBody) := by rw [restoration]; rfl
    simp only [AM.run_bind, restoredRun, prior, read]
    exact refused
  | cont final =>
    simp only [AM.run_bind, prior, read]
    exact refused

/-- Primitive expression refusal precedes conversion, binding or return storage. -/
theorem statement_primitive_expression_refusal_propagates {E R M k Γ Δ τ}
    (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan)
    (n F known path calls nps ph) (parent : Stmt E R M k Γ Δ) (e : RExpr E Γ τ)
    (shape : StatementExpression parent e) (locals : Locals E.layout Γ)
    (before : State E []) (receipt : Refusal E)
    (refused : (Config.of n (.expression F known (path ++ [0]) calls e)
      (locals, before.2)).Refused G program plan receipt) :
    (Config.of (n+1) (.statement F known path calls nps ph parent locals)
      before).Refused G program plan receipt := by
  cases shape <;>
    change ((StatementStep.old G F n nps ph ((family G program plan n).statementCalls known)
      path calls _ locals).run before).1 = _
  all_goals
    unfold StatementStep.old
    apply statement_bind_refused
    apply statement_sub_refused
    first | exact refused | exact statement_bind_refused _ _ _ receipt refused

/-- Converted arguments refuse before return storage, event encoding or reversion. -/
theorem statement_primitive_converted_refusal_propagates {E R M k Γ Δ ps}
    (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan)
    (n F known path calls nps ph) (parent : Stmt E R M k Γ Δ) (args : RConvArgs E Γ ps)
    (shape : StatementConverted parent args) (locals : Locals E.layout Γ)
    (before : State E []) (receipt : Refusal E)
    (refused : (Config.of n (.converted F known (path ++ [0]) calls args)
      (locals, before.2)).Refused G program plan receipt) :
    (Config.of (n+1) (.statement F known path calls nps ph parent locals)
      before).Refused G program plan receipt := by
  cases shape <;>
    change ((StatementStep.old G F n nps ph ((family G program plan n).statementCalls known)
      path calls _ locals).run before).1 = _
  all_goals
    unfold StatementStep.old
    apply statement_bind_refused
    exact statement_sub_refused locals _ before receipt refused

/-- Legacy placeholder resumption retains the checked frame and continuation origin. -/
theorem statement_placeholder_legacy_refusal_propagates {E R M k Γ}
    (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan)
    (n F known path calls nps) (cont : Continuation E) (permit : M = true)
    (locals : Locals E.layout Γ) (before afterRead : State E []) (snapshot : St E)
    (current : Locals E.layout cont.body.locals)
    (read : (AM.lift Solidity.Source.EM.st).run before = (.ok snapshot, afterRead))
    (frame : snapshot.fnLocals = ⟨cont.body.locals, current⟩) (pipeline : G.pipeline = .legacy)
    (receipt : Refusal E)
    (refused : (Config.of n (.modifiers F known cont.body cont.decorated cont.rest current
      cont.bodyPath cont.modsPath cont.calls) afterRead).Refused G program plan receipt) :
    (Config.of (n+1) (.statement F known path calls nps (some cont)
      (.legacy (.placeholder permit) : Stmt E R M k Γ Γ) locals) before).Refused G program plan receipt := by
  change ((PlaceholderStep.run G.pipeline n ((family G program plan n).resume F known)
    (some cont) locals).run before).1 = _
  cases snapshot
  cases frame
  unfold PlaceholderStep.run
  rw [AM.run_bind, read]
  simp only [dite_true, pipeline, pure_bind]
  exact statement_bind_refused _ _ afterRead receipt refused

/-- Via-IR placeholder resumption uses the successfully zeroed locals and state. -/
theorem statement_placeholder_viaIR_refusal_propagates {E R M k Γ}
    (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan)
    (n F known path calls nps) (cont : Continuation E) (permit : M = true)
    (locals : Locals E.layout Γ) (before afterRead afterInit : State E []) (snapshot : St E)
    (current initialized : Locals E.layout cont.body.locals)
    (read : (AM.lift Solidity.Source.EM.st).run before = (.ok snapshot, afterRead))
    (frame : snapshot.fnLocals = ⟨cont.body.locals, current⟩) (pipeline : G.pipeline = .viaIR)
    (zeroed : (AM.lift (Solidity.Source.zeroInner n cont.body.rs.length cont.orig)).run afterRead =
      (.ok initialized, afterInit)) (receipt : Refusal E)
    (refused : (Config.of n (.modifiers F known cont.body cont.decorated cont.rest initialized
      cont.bodyPath cont.modsPath cont.calls) afterInit).Refused G program plan receipt) :
    (Config.of (n+1) (.statement F known path calls nps (some cont)
      (.legacy (.placeholder permit) : Stmt E R M k Γ Γ) locals) before).Refused G program plan receipt := by
  change ((PlaceholderStep.run G.pipeline n ((family G program plan n).resume F known)
    (some cont) locals).run before).1 = _
  unfold PlaceholderStep.run
  rw [AM.run_bind, read]
  simp only [frame, dite_true, pipeline]
  rw [AM.run_bind, zeroed]
  exact statement_bind_refused _ _ afterInit receipt refused

section LibraryRefusal
variable {E R M k Γ Δ Θ ps rs}
    (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan)
    (n F known path calls nps ph) (parent : Stmt E R M k Γ Γ)
    (decl : Decl) (sig : decl.fnSig E = some (ps,rs)) (boundary : libraryBoundary ps rs = true)
    (args : RConvArgs E Γ ps) (ok : Items E R M k (rs.reverseAux Γ) Δ)
    (cat : Items E R M k (.string .memory :: Γ) Θ) (locals : Locals E.layout Γ)
    (before : State E []) (shape : statementHead parent = .tryLibrary decl sig boundary args ok cat)
include shape

/-- A refusing library argument never reaches the library or either handler. -/
theorem statement_library_arguments_refusal_propagates (receipt : Refusal E)
    (refused : (Config.of n (.converted F known (path ++ [0]) calls args)
      (locals,before.2)).Refused G program plan receipt) :
    (Config.of (n+1) (.statement F known path calls nps ph parent locals) before).Refused
      G program plan receipt := by
  change ((StatementStep.run G F n nps ph plan known
    ((family G program plan n).statementCalls known) path calls parent locals).run before).1 = _
  rw [← statementHead_run, shape]
  simp only [StatementStep.run, StatementStep.tryLibrary]
  apply statement_bind_refused
  exact statement_sub_refused locals _ before receipt refused

variable (next : Locals E.layout Γ) (argv : Vals E.layout ps) (afterArgs : State E [])
    (prior : (AM.sub locals ((family G program plan n).converted F known (path ++ [0]) calls args)).run before =
      (.ok (argv,next), afterArgs))
include prior

/-- A refused library call is an outer halt, never an ordinary catchable error. -/
theorem statement_library_call_refusal_propagates (receipt : Refusal E)
    (refused : (Config.of n (.library F (path ++ [1]) calls decl argv rs) afterArgs).Refused
      G program plan receipt) :
    (Config.of (n+1) (.statement F known path calls nps ph parent locals) before).Refused
      G program plan receipt := by
  change ((StatementStep.run G F n nps ph plan known
    ((family G program plan n).statementCalls known) path calls parent locals).run before).1 = _
  rw [← statementHead_run, shape]
  simp only [StatementStep.run, StatementStep.tryLibrary, Family.statementCalls, Family.itemsCalls,
    Family.blockCalls, AM.run_bind, prior]
  exact statement_match_refused _ _ afterArgs receipt refused

/-- The selected successful handler retains the returned values and post-call state. -/
theorem statement_library_ok_refusal_propagates (values : Vals E.layout rs)
    (afterCall : State E [])
    (called : ((family G program plan n).library F (path ++ [1]) calls decl argv rs).run afterArgs =
      (.ok (.ok values), afterCall)) (receipt : Refusal E)
    (refused : (Config.of n (.items F known (path ++ [2]) calls nps ph ok (values.onto next))
      afterCall).Refused G program plan receipt) :
    (Config.of (n+1) (.statement F known path calls nps ph parent locals) before).Refused
      G program plan receipt := by
  change ((StatementStep.run G F n nps ph plan known
    ((family G program plan n).statementCalls known) path calls parent locals).run before).1 = _
  rw [← statementHead_run, shape]
  simp only [StatementStep.run, StatementStep.tryLibrary, Family.statementCalls, Family.itemsCalls,
    Family.blockCalls, AM.run_bind, prior, called]
  exact statement_match_refused _ _ afterCall receipt refused

/-- Only decoded ordinary failure selects this catch; its own refusal remains exact. -/
theorem statement_library_catch_refusal_propagates (data message : Roadmap.Bytes)
    (text : Val E.layout (.string .memory)) (afterCall afterAlloc : State E [])
    (called : ((family G program plan n).library F (path ++ [1]) calls decl argv rs).run afterArgs =
      (.ok (.error data), afterCall)) (decoded : errorStringBytes data = some message)
    (allocated : (AM.lift (allocRef (Data.string (D := E.layout) (l := .memory) message))).run afterCall =
      (.ok text, afterAlloc)) (receipt : Refusal E)
    (refused : (Config.of n (.items F known (path ++ [3]) calls nps ph cat (.cons text next))
      afterAlloc).Refused G program plan receipt) :
    (Config.of (n+1) (.statement F known path calls nps ph parent locals) before).Refused
      G program plan receipt := by
  change ((StatementStep.run G F n nps ph plan known
    ((family G program plan n).statementCalls known) path calls parent locals).run before).1 = _
  rw [← statementHead_run, shape]
  simp only [StatementStep.run, StatementStep.tryLibrary, Family.statementCalls, Family.itemsCalls,
    Family.blockCalls, AM.run_bind, prior, called, decoded, allocated]
  exact statement_match_refused _ _ afterAlloc receipt refused

end LibraryRefusal

private theorem statement_run_sub {E Γ Δ α} (locals : Locals E.layout Δ)
    (action : AM E Δ α) (before : State E Γ) :
    (AM.sub locals action).run before =
      match action.run (locals, before.2) with
      | (.ok value, (next, world)) => (.ok (value,next), (before.1,world))
      | (.error why, (_, world)) => (.error why, (before.1,world)) := rfl

private theorem statement_run_pure {E Γ α} (value : α) (before : State E Γ) :
    (pure value : AM E Γ α).run before = (.ok value,before) := rfl

section AddressRefusal
variable {E R M k Γ Δ Θ dn ps rs}
    (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan)
    (n F known path calls nps ph) (parent : Stmt E R M k Γ Γ)
    (target : RExpr E Γ (.contract dn)) (decl : Decl) (sig : decl.fnSig E = some (ps,rs))
    (args : RConvArgs E Γ ps) (ok : Items E R M k (rs.reverseAux Γ) Δ)
    (locals : Locals E.layout Γ) (before : State E [])

/-- Refusal in the target interrupts address conversion and both handlers. -/
theorem statement_call_target_refusal_propagates (cbind : Bool)
    (cat : Items E R M k (catchCtx cbind Γ) Θ)
    (shape : statementHead parent = .tryCall target decl sig args ok cbind cat)
    (receipt : Refusal E)
    (refused : (Config.of n (.expression F known (path ++ [0]) calls target)
      (locals,before.2)).Refused G program plan receipt) :
    (Config.of (n+1) (.statement F known path calls nps ph parent locals) before).Refused
      G program plan receipt := by
  change ((StatementStep.run G F n nps ph plan known
    ((family G program plan n).statementCalls known) path calls parent locals).run before).1 = _
  rw [← statementHead_run, shape]
  simp only [StatementStep.run, StatementStep.tryCall]
  apply statement_bind_refused
  apply statement_sub_refused
  apply statement_bind_refused
  exact refused

/-- The selected arguments retain target evaluation and the contract-address read. -/
theorem statement_call_arguments_refusal_propagates (cbind : Bool)
    (cat : Items E R M k (catchCtx cbind Γ) Θ)
    (shape : statementHead parent = .tryCall target decl sig args ok cbind cat)
    (preceding : CallTarget G program plan n F known path calls target (locals,before.2))
    (receipt : Refusal E)
    (refused : (Config.of n (.converted F known (path ++ [1]) calls args)
      preceding.readState).Refused G program plan receipt) :
    (Config.of (n+1) (.statement F known path calls nps ph parent locals) before).Refused
      G program plan receipt := by
  change ((StatementStep.run G F n nps ph plan known
    ((family G program plan n).statementCalls known) path calls parent locals).run before).1 = _
  rw [← statementHead_run, shape]
  simp only [StatementStep.run, StatementStep.tryCall]
  apply statement_bind_refused
  apply statement_sub_refused
  simp only [AM.run_bind, Family.statementCalls, Family.itemsCalls, Family.blockCalls,
    preceding.evaluation, preceding.read, statement_run_pure]
  exact statement_match_refused _ _ _ receipt refused

variable (ready : CallReady G program plan n F known path calls target args (locals,before.2))

/-- Address refusal crosses both local scopes without becoming a catchable revert. -/
theorem statement_call_address_refusal_propagates (cbind : Bool)
    (cat : Items E R M k (catchCtx cbind Γ) Θ)
    (shape : statementHead parent = .tryCall target decl sig args ok cbind cat)
    (receipt : Refusal E)
    (refused : (Config.of n (.address F (path ++ [2]) calls ready.address ⟨0, by decide⟩
      (G.selector (sigOf E.layout decl.name (match decl.fnSig E with | some (ps,_) => ps | none => [])) ++ ready.encoded)
      (decl.fnMut == some .view || decl.fnMut == some .pure))
      (L0 E,ready.readyState.2)).Refused G program plan receipt) :
    (Config.of (n+1) (.statement F known path calls nps ph parent locals) before).Refused
      G program plan receipt := by
  change ((StatementStep.run G F n nps ph plan known
    ((family G program plan n).statementCalls known) path calls parent locals).run before).1 = _
  rw [← statementHead_run, shape]
  simp only [StatementStep.run, StatementStep.tryCall]
  apply statement_bind_refused
  apply statement_sub_refused
  simp only [AM.run_bind, Family.statementCalls, Family.itemsCalls, Family.blockCalls,
    ready.evaluation, ready.read, ready.converted, ready.encoding, ready.lookup,
    ready.stateRead, ready.code, Bool.false_eq_true, ↓reduceIte, statement_run_pure]
  exact statement_match_refused _ _ _ receipt (statement_sub_refused (L0 E) _ _ receipt refused)

/-- Successful address return preserves decoding and the restored caller locals. -/
theorem statement_call_ok_refusal_propagates (cbind : Bool)
    (cat : Items E R M k (catchCtx cbind Γ) Θ)
    (shape : statementHead parent = .tryCall target decl sig args ok cbind cat)
    (data : Roadmap.Bytes) (afterAddress : State E [])
    (called : ((family G program plan n).address F (path ++ [2]) calls ready.address ⟨0, by decide⟩
      (G.selector (sigOf E.layout decl.name (match decl.fnSig E with | some (ps,_) => ps | none => [])) ++ ready.encoded)
      (decl.fnMut == some .view || decl.fnMut == some .pure)).run (L0 E,ready.readyState.2) =
        (.ok (.success data), afterAddress))
    (values : Vals E.layout rs) (afterDecode : State E []) (length : ¬ data.length < 32 * rs.length)
    (decoded : (AM.lift (Solidity.Source.EM.lift (decodeVals E.layout data rs 0))).run
      (before.1,afterAddress.2) = (.ok values,afterDecode)) (receipt : Refusal E)
    (refused : (Config.of n (.items F known (path ++ [3]) calls nps ph ok (values.onto ready.readyState.1))
      afterDecode).Refused G program plan receipt) :
    (Config.of (n+1) (.statement F known path calls nps ph parent locals) before).Refused
      G program plan receipt := by
  change ((StatementStep.run G F n nps ph plan known
    ((family G program plan n).statementCalls known) path calls parent locals).run before).1 = _
  rw [← statementHead_run, shape]
  simp only [StatementStep.run, StatementStep.tryCall, statement_run_sub, AM.run_bind,
    statement_run_pure, Family.statementCalls, Family.itemsCalls, Family.blockCalls,
    ready.evaluation, ready.read, ready.converted, ready.encoding, ready.lookup,
    ready.stateRead, ready.code, Bool.false_eq_true, ↓reduceIte]
  simp only [sig] at called ⊢
  rw [called]
  simp only [AM.run_bind, statement_run_pure, length, ↓reduceIte, decoded]
  exact statement_match_refused _ _ _ receipt refused

/-- Bound catch enters only after ordinary reversion and successful byte allocation. -/
theorem statement_call_catch_bound_refusal_propagates
    (cat : Items E R M k (catchCtx true Γ) Θ)
    (shape : statementHead parent = .tryCall target decl sig args ok true cat)
    (data : Roadmap.Bytes) (afterAddress : State E [])
    (called : ((family G program plan n).address F (path ++ [2]) calls ready.address ⟨0, by decide⟩
      (G.selector (sigOf E.layout decl.name (match decl.fnSig E with | some (ps,_) => ps | none => [])) ++ ready.encoded)
      (decl.fnMut == some .view || decl.fnMut == some .pure)).run (L0 E,ready.readyState.2) =
        (.ok (.revert data), afterAddress))
    (ref : Val E.layout (.bytes .memory)) (afterAlloc : State E [])
    (allocated : (AM.lift (allocRef (Data.bytes (D := E.layout) (l := .memory) data))).run
      (before.1,afterAddress.2) = (.ok ref,afterAlloc)) (receipt : Refusal E)
    (refused : (Config.of n (.items F known (path ++ [4]) calls nps ph cat (.cons ref ready.readyState.1))
      afterAlloc).Refused G program plan receipt) :
    (Config.of (n+1) (.statement F known path calls nps ph parent locals) before).Refused
      G program plan receipt := by
  change ((StatementStep.run G F n nps ph plan known
    ((family G program plan n).statementCalls known) path calls parent locals).run before).1 = _
  rw [← statementHead_run, shape]
  simp only [StatementStep.run, StatementStep.tryCall, statement_run_sub, AM.run_bind,
    statement_run_pure, Family.statementCalls, Family.itemsCalls, Family.blockCalls,
    ready.evaluation, ready.read, ready.converted, ready.encoding, ready.lookup,
    ready.stateRead, ready.code, Bool.false_eq_true, ↓reduceIte]
  simp only [sig] at called ⊢
  rw [called]
  simp only [AM.run_bind, allocated]
  exact statement_match_refused _ _ _ receipt refused

/-- Unbound catch retains the post-address world and the original caller scope. -/
theorem statement_call_catch_unbound_refusal_propagates
    (cat : Items E R M k (catchCtx false Γ) Θ)
    (shape : statementHead parent = .tryCall target decl sig args ok false cat)
    (data : Roadmap.Bytes) (afterAddress : State E [])
    (called : ((family G program plan n).address F (path ++ [2]) calls ready.address ⟨0, by decide⟩
      (G.selector (sigOf E.layout decl.name (match decl.fnSig E with | some (ps,_) => ps | none => [])) ++ ready.encoded)
      (decl.fnMut == some .view || decl.fnMut == some .pure)).run (L0 E,ready.readyState.2) =
        (.ok (.revert data), afterAddress))
    (receipt : Refusal E)
    (refused : (Config.of n (.items F known (path ++ [4]) calls nps ph cat ready.readyState.1)
      (before.1,afterAddress.2)).Refused G program plan receipt) :
    (Config.of (n+1) (.statement F known path calls nps ph parent locals) before).Refused
      G program plan receipt := by
  change ((StatementStep.run G F n nps ph plan known
    ((family G program plan n).statementCalls known) path calls parent locals).run before).1 = _
  rw [← statementHead_run, shape]
  simp only [StatementStep.run, StatementStep.tryCall, statement_run_sub, AM.run_bind,
    statement_run_pure, Family.statementCalls, Family.itemsCalls, Family.blockCalls,
    ready.evaluation, ready.read, ready.converted, ready.encoding, ready.lookup,
    ready.stateRead, ready.code, Bool.false_eq_true, ↓reduceIte]
  simp only [sig] at called ⊢
  rw [called]
  simp only [AM.run_bind]
  exact statement_match_refused _ _ _ receipt refused

end AddressRefusal

/-- Every retained statement edge propagates the identical child receipt through
its actual evaluator. No parent refusal or root/path reachability is assumed. -/
theorem statement_refusal_propagates {E} (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) {parent child : Config E}
    (edge : StatementEdge G program plan parent child) (receipt : Refusal E)
    (refused : child.Refused G program plan receipt) : parent.Refused G program plan receipt := by
  cases edge
  case guard => apply statement_guard_refusal_propagates <;> assumption
  case next => apply statement_next_refusal_propagates <;> assumption
  case block => apply statement_block_refusal_propagates <;> assumption
  case condition => apply statement_condition_refusal_propagates <;> assumption
  case yes => apply statement_yes_refusal_propagates <;> assumption
  case no => apply statement_no_refusal_propagates <;> assumption
  case forInit => apply statement_for_init_refusal_propagates <;> assumption
  case forLoop => apply statement_for_loop_refusal_propagates <;> assumption
  case whileCondition => apply statement_while_condition_refusal_propagates <;> assumption
  case whileBody => apply statement_while_body_refusal_propagates <;> assumption
  case whileAgain => apply statement_while_again_refusal_propagates <;> assumption
  case doBody => apply statement_do_body_refusal_propagates <;> assumption
  case doCondition => apply statement_do_condition_refusal_propagates <;> assumption
  case doAgain => apply statement_do_again_refusal_propagates <;> assumption
  case primitiveExpression => apply statement_primitive_expression_refusal_propagates <;> assumption
  case primitiveConverted => apply statement_primitive_converted_refusal_propagates <;> assumption
  case placeholderLegacy => apply statement_placeholder_legacy_refusal_propagates <;> assumption
  case placeholderViaIR => apply statement_placeholder_viaIR_refusal_propagates <;> assumption
  case libraryArguments => apply statement_library_arguments_refusal_propagates <;> assumption
  case libraryCall => apply statement_library_call_refusal_propagates <;> assumption
  case libraryOk => apply statement_library_ok_refusal_propagates <;> assumption
  case libraryCatch => apply statement_library_catch_refusal_propagates <;> assumption
  case callTarget => apply statement_call_target_refusal_propagates <;> assumption
  case callArguments => apply statement_call_arguments_refusal_propagates <;> assumption
  case callAddress => apply statement_call_address_refusal_propagates <;> assumption
  case callOk => apply statement_call_ok_refusal_propagates <;> assumption
  case callCatchBound => apply statement_call_catch_bound_refusal_propagates <;> assumption
  case callCatchUnbound => apply statement_call_catch_unbound_refusal_propagates <;> assumption

end Solidity.Source.AssumptionV2.Traversal

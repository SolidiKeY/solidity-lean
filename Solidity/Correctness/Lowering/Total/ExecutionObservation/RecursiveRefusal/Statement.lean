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

end Solidity.Source.AssumptionV2.Traversal

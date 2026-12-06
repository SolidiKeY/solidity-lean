import Solidity.Source.AssumptionV2.StatementTraversal

/-! Forward transport for the four primitive/placeholder StatementEdge cases.
This prerequisite for `Solidity.Goals.lowerLoopsCorrect` concerns actual Source
refusals; it does not assert compiler simulation or root reachability. -/
namespace Solidity.Correctness.Lowering.Total.ExecutionObservation.RecursiveRefusal
open Solidity.Source Solidity.Source.AssumptionV2 Solidity.Source.AssumptionV2.Traversal

private theorem bind_refused {E Γ α β} (action : AM E Γ α) (next : α → AM E Γ β)
    (before : State E Γ) (receipt : Refusal E)
    (refused : (action.run before).1 = .error (.refused receipt)) :
    ((action >>= next).run before).1 = .error (.refused receipt) := by
  rw [AM.run_bind]
  generalize result : action.run before = out at refused ⊢
  rcases out with ⟨result, after⟩
  simp only at refused
  rw [refused]

private theorem sub_refused {E Γ Δ α} (locals : Locals E.layout Δ) (action : AM E Δ α)
    (before : State E Γ) (receipt : Refusal E)
    (refused : (action.run (locals, before.2)).1 = .error (.refused receipt)) :
    ((AM.sub locals action).run before).1 = .error (.refused receipt) := by
  change (match action.run (locals, before.2) with
    | (.ok value, (next, after)) => (Except.ok (ε := AssumptionV2.Halt E) (value, next), (before.1, after))
    | (.error why, (_, after)) => (Except.error why, (before.1, after))).1 = _
  generalize result : action.run (locals, before.2) = out at refused ⊢
  rcases out with ⟨result, next, after⟩
  simp only at refused
  rw [refused]

/-- The selected primitive expression refuses before any conversion or return work. -/
theorem primitiveExpression {E} (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) {R M k Γ Δ τ n F known path calls nps ph}
    {parent : Stmt E R M k Γ Δ} {e : RExpr E Γ τ}
    {locals : Locals E.layout Γ} {before : State E []}
    (shape : StatementExpression parent e) (receipt : Refusal E)
    (refused : (Config.of n (.expression F known (path ++ [0]) calls e)
      (locals, before.2)).Refused G program plan receipt) :
    (Config.of (n+1) (.statement F known path calls nps ph parent locals) before).Refused
      G program plan receipt := by
  change (((family G program plan n).expression F known (path ++ [0]) calls e).run
    (locals, before.2)).1 = .error (.refused receipt) at refused
  cases shape <;> change ((StatementStep.old G F n nps ph
    ((family G program plan n).statementCalls known) path calls _ locals).run before).1 = _
  all_goals
    apply bind_refused
    apply sub_refused
    first | exact refused | exact bind_refused _ _ _ _ refused

/-- Converted arguments refuse before return storage, event encoding or reversion. -/
theorem primitiveConverted {E} (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) {R M k Γ Δ ps n F known path calls nps ph}
    {parent : Stmt E R M k Γ Δ} {args : RConvArgs E Γ ps}
    {locals : Locals E.layout Γ} {before : State E []}
    (shape : StatementConverted parent args) (receipt : Refusal E)
    (refused : (Config.of n (.converted F known (path ++ [0]) calls args)
      (locals, before.2)).Refused G program plan receipt) :
    (Config.of (n+1) (.statement F known path calls nps ph parent locals) before).Refused
      G program plan receipt := by
  cases shape <;> exact bind_refused _ _ _ _ (sub_refused _ _ _ _ refused)

/-- The Legacy placeholder resumes the retained continuation after its successful prefix. -/
theorem placeholderLegacy {E} (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) {R M k Γ n F known path calls nps}
    {cont : Continuation E} {permit : M = true} {locals : Locals E.layout Γ}
    {before afterRead : State E []} {snapshot : St E}
    {current : Locals E.layout cont.body.locals}
    (read : (AM.lift Solidity.Source.EM.st).run before = (.ok snapshot, afterRead))
    (frame : snapshot.fnLocals = ⟨cont.body.locals, current⟩) (pipeline : G.pipeline = .legacy)
    (receipt : Refusal E)
    (refused : (Config.of n (.modifiers F known cont.body cont.decorated cont.rest
      current cont.bodyPath cont.modsPath cont.calls) afterRead).Refused G program plan receipt) :
    (Config.of (n+1) (.statement F known path calls nps (some cont)
      (.legacy (.placeholder permit) : Stmt E R M k Γ Γ) locals) before).Refused G program plan receipt := by
  change ((PlaceholderStep.run G.pipeline n ((family G program plan n).resume F known)
    (some cont) locals).run before).1 = _
  rcases snapshot with ⟨ex, heap, events, logs, fnLocals, resource⟩
  cases frame
  simp only [PlaceholderStep.run, AM.run_bind, read, pipeline, pure_bind]
  exact bind_refused _ _ _ _ refused

/-- The ViaIR placeholder resumes the retained continuation after its successful prefix. -/
theorem placeholderViaIR {E} (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) {R M k Γ n F known path calls nps}
    {cont : Continuation E} {permit : M = true} {locals : Locals E.layout Γ}
    {before afterRead afterInit : State E []} {snapshot : St E}
    {current initialized : Locals E.layout cont.body.locals}
    (read : (AM.lift Solidity.Source.EM.st).run before = (.ok snapshot, afterRead))
    (frame : snapshot.fnLocals = ⟨cont.body.locals, current⟩) (pipeline : G.pipeline = .viaIR)
    (zeroed : (AM.lift (Solidity.Source.zeroInner n cont.body.rs.length cont.orig)).run afterRead =
      (.ok initialized, afterInit))
    (receipt : Refusal E)
    (refused : (Config.of n (.modifiers F known cont.body cont.decorated cont.rest
      initialized cont.bodyPath cont.modsPath cont.calls) afterInit).Refused G program plan receipt) :
    (Config.of (n+1) (.statement F known path calls nps (some cont)
      (.legacy (.placeholder permit) : Stmt E R M k Γ Γ) locals) before).Refused G program plan receipt := by
  change ((PlaceholderStep.run G.pipeline n ((family G program plan n).resume F known)
    (some cont) locals).run before).1 = _
  rcases snapshot with ⟨ex, heap, events, logs, fnLocals, resource⟩
  cases frame
  simp only [PlaceholderStep.run, AM.run_bind, read, pipeline]
  simp only [dite_true]
  rw [AM.run_bind, zeroed]
  exact bind_refused _ _ _ _ refused

end Solidity.Correctness.Lowering.Total.ExecutionObservation.RecursiveRefusal

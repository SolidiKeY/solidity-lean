import Solidity.Correctness.Lowering.Total.OperationOverflowReference.Outcomes

/-! The typed local-context boundary of a staged lexical subcomputation. -/
namespace Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

variable {E : Source.Env} {Γ Δ Ξ : Source.RCtx}

def StageState.withLocals (s : StageState E Γ) (values : SLocals E.layout Δ) :
    StageState E Δ :=
  ⟨{ s.core with active := s.core.active.withValues values }, s.length, s.history⟩

theorem StageState.withLocals_self (s : StageState E Γ) :
    s.withLocals s.core.active.values = s := rfl

theorem StageState.withLocals_twice (s : StageState E Γ)
    (inner : SLocals E.layout Δ) (outer : SLocals E.layout Ξ) :
    (s.withLocals inner).withLocals outer = s.withLocals outer := rfl

/-- This lexical boundary installs only ordinary locals. Explicit capture
scope exit and invocation transitions belong to their execution rules. -/
def SM.subLocals (locals : SLocals E.layout Δ) (action : SM E Δ α) :
    SM E Γ (α × SLocals E.layout Δ) :=
  ExceptT.mk fun start =>
    let outcome := action.run (start.withLocals locals)
    let reached := outcome.2
    (outcome.1.map fun value => (value, reached.core.active.values),
      reached.withLocals start.core.active.values)

theorem SM.subLocals_run (locals : SLocals E.layout Δ) (action : SM E Δ α)
    (start : StageState E Γ) :
    (SM.subLocals locals action).run start =
      match action.run (start.withLocals locals) with
      | (.ok value, reached) =>
        (.ok (value, reached.core.active.values), reached.withLocals start.core.active.values)
      | (.error halt, reached) =>
        (.error halt, reached.withLocals start.core.active.values) := by
  change (let outcome := action.run (start.withLocals locals)
    (outcome.1.map fun value => (value, outcome.2.core.active.values),
      outcome.2.withLocals start.core.active.values)) = _
  rcases action.run (start.withLocals locals) with ⟨result, reached⟩
  cases result <;> rfl

theorem SM.subLocals_success (locals : SLocals E.layout Δ) (action : SM E Δ α)
    (start : StageState E Γ) (reached : StageState E Δ) (value : α)
    (success : action.run (start.withLocals locals) = (.ok value, reached)) :
    (SM.subLocals locals action).run start =
      (.ok (value, reached.core.active.values), reached.withLocals start.core.active.values) := by
  rw [SM.subLocals_run, success]

theorem SM.subLocals_failure (locals : SLocals E.layout Δ) (action : SM E Δ α)
    (start : StageState E Γ) (reached : StageState E Δ) (halt : StageHalt E)
    (failure : action.run (start.withLocals locals) = (.error halt, reached)) :
    (SM.subLocals locals action).run start =
      (.error halt, reached.withLocals start.core.active.values) := by
  rw [SM.subLocals_run, failure]

theorem SM.subLocals_state (locals : SLocals E.layout Δ) (action : SM E Δ α)
    (start : StageState E Γ) :
    let reached := (action.run (start.withLocals locals)).2
    let restored := ((SM.subLocals locals action).run start).2
    restored = ⟨{ reached.core with active :=
      { invocation := reached.core.active.invocation
        values := start.core.active.values
        captures := reached.core.active.captures } }, reached.length, reached.history⟩ := rfl

/-- Ordinary halts already computed at the inner context retain the exact
Source payload and never supply a successful inner-local result. -/
theorem SM.subLocals_liftSource (locals : SLocals E.layout Δ)
    (result : Source.R α) (start : StageState E Γ) :
    (SM.subLocals locals (SM.liftSource result)).run start =
      ((result.map fun value => (value, locals)).mapError StageHalt.source, start) := by
  rw [SM.subLocals_run, sm_liftSource_run]
  cases result <;> rfl

end Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

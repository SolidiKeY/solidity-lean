import Solidity.Semantics.ExecutionObservation

/-! Exact exhaustion propagation for the intrinsic executor. These lemmas use
actual results and states; a finite loop horizon witnesses termination here,
not a Source timeout. Producer coverage and pipeline provenance are separate
obligations, not consequences of these propagation lemmas. -/
namespace Solidity.Correctness.Lowering.Total.IntrinsicExhaustionSites

/-- Mapping a result preserves exhaustion. -/
theorem map_exhausted_iff {α β : Type} (f : α → β) (r : TRes α) :
    r.map f = .error .exhausted ↔ r = .error .exhausted := by
  cases r <;> simp only [Except.map, Except.error.injEq, reduceCtorEq]

/-- Sequence exhaustion retains the exact intermediate state and heap extension. -/
theorem seq_exhausted_iff {C Γ Δ Ω} (first : TStep C Γ Δ) (rest : TStep C Δ Ω)
    (s : State C Γ) :
    TRun.seq first rest s = .error .exhausted ↔
      first s = .error .exhausted ∨
      ∃ o, first s = .ok o ∧ rest o.st = .error .exhausted := by
  unfold TRun.seq
  cases h : first s with
  | error e => simp only [Except.error.injEq, reduceCtorEq, false_and, exists_false,
      or_false]
  | ok o =>
    simp only [map_exhausted_iff, reduceCtorEq, Except.ok.injEq, false_or]
    constructor
    · intro hr; exact ⟨o, rfl, hr⟩
    · rintro ⟨_, rfl, hr⟩; exact hr

/-- Assumption refusal is intrinsic exhaustion, independently of any loop bound. -/
theorem assumeFalse_exhausted {C Γ} (s : State C Γ) :
    Stmt.run s (.assumeFalse : Stmt C Γ Γ) = .error .exhausted := rfl

/-- An exhausted full loop has a finite terminal horizon; the nonterminating
case of the existing executor is divergence, never exhaustion. -/
theorem loop_exhausted_iff {α : Type} (body : α → TRes α) (cond : α → TRes Bool)
    (s : α) :
    TLoop.run body cond s = .error .exhausted ↔
      ∃ n, TLoop.iterN body cond n s = .inr (.error .exhausted) := by
  constructor
  · intro h
    unfold TLoop.run at h
    split at h
    · rename_i done
      obtain ⟨n, hn⟩ := Classical.choose_spec done
      exact ⟨n, h ▸ hn⟩
    · cases h
  · rintro ⟨n, hn⟩
    exact TLoop.run_of_iterN hn

/-- A terminal loop step records whether its guard or its selected body refused. -/
theorem loop_step_exhausted_iff {α : Type} (body : α → TRes α)
    (cond : α → TRes Bool) (s : α) :
    TLoop.step body cond s = .inr (.error .exhausted) ↔
      cond s = .error .exhausted ∨
      cond s = .ok true ∧ body s = .error .exhausted := by
  unfold TLoop.step
  cases hc : cond s with
  | error e => simp only [Sum.inr.injEq, Except.error.injEq, reduceCtorEq,
      false_and, or_false]
  | ok b =>
    cases b with
    | false => simp only [Sum.inr.injEq, Except.ok.injEq, reduceCtorEq, Bool.false_eq_true,
        false_and, or_self]
    | true =>
      cases hb : body s <;>
        simp only [Sum.inr.injEq, Except.error.injEq, reduceCtorEq, true_and,
          false_or]

end Solidity.Correctness.Lowering.Total.IntrinsicExhaustionSites

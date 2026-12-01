import Solidity.Semantics.ExecutionObservation
import Solidity.Semantics.Ends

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

/-- A finite path of successful loop steps, preserving every intermediate state. -/
inductive LoopPrefix {α : Type} (body : α → TRes α) (cond : α → TRes Bool) :
    α → α → Prop where
  | refl (s) : LoopPrefix body cond s s
  | next {s t u} : TLoop.step body cond s = .inl t →
      LoopPrefix body cond t u → LoopPrefix body cond s u

private theorem terminal_prefix {α : Type} {body : α → TRes α}
    {cond : α → TRes Bool} {s : α} {n : Nat}
    (h : TLoop.iterN body cond n s = .inr (.error .exhausted)) :
    ∃ t, LoopPrefix body cond s t ∧ TLoop.step body cond t = .inr (.error .exhausted) := by
  induction n generalizing s with
  | zero => cases h
  | succ n ih =>
    simp only [TLoop.iterN] at h
    cases hs : TLoop.step body cond s with
    | inl t =>
      rw [hs] at h
      obtain ⟨u, hp, hu⟩ := ih h
      exact ⟨u, .next hs hp, hu⟩
    | inr r =>
      rw [hs] at h
      cases h
      exact ⟨s, .refl s, hs⟩

private theorem prefix_terminal {α : Type} {body : α → TRes α}
    {cond : α → TRes Bool} {s t : α} (hp : LoopPrefix body cond s t)
    (ht : TLoop.step body cond t = .inr (.error .exhausted)) :
    ∃ n, TLoop.iterN body cond n s = .inr (.error .exhausted) := by
  induction hp with
  | refl s => exact ⟨1, by simp only [TLoop.iterN, ht]⟩
  | next hs hp ih =>
    obtain ⟨n, hn⟩ := ih ht
    exact ⟨n + 1, by simp only [TLoop.iterN, hs, hn]⟩

/-- Exact origin at a reachable terminal head, rather than a horizon alone.
The generic guard alternative is eliminated for intrinsic values by their Ends law. -/
theorem loop_origin_iff {α : Type} (body : α → TRes α) (cond : α → TRes Bool)
    (s : α) :
    TLoop.run body cond s = .error .exhausted ↔
      ∃ t, LoopPrefix body cond s t ∧
        (cond t = .error .exhausted ∨ cond t = .ok true ∧ body t = .error .exhausted) := by
  rw [loop_exhausted_iff]
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨t, hp, ht⟩ := terminal_prefix hn
    exact ⟨t, hp, (loop_step_exhausted_iff body cond t).mp ht⟩
  · rintro ⟨t, hp, ht⟩
    exact prefix_terminal hp ((loop_step_exhausted_iff body cond t).mpr ht)

/-- For the actual intrinsic loop, exhaustion originates in a reached body;
the guard cannot manufacture it. The path preserves the exact local drops and heap growth. -/
theorem intrinsic_loop_origin_iff {C Γ Δ} (c : Val C Γ .bool) (h : Ext Γ Δ)
    (body : TStep C Γ Δ) (s : State C Γ) :
    TRun.loop c h body s = .error .exhausted ↔
      ∃ t : Out C s.H Γ,
        LoopPrefix
          (fun o : Out C s.H Γ => (body o.st).map fun u => ⟨u.st.drop h, o.ext.trans u.ext⟩)
          (fun o => c.evalT o.st) ⟨s, List.prefix_refl _⟩ t ∧
        c.evalT t.st = .ok true ∧ body t.st = .error .exhausted := by
  simp only [TRun.loop, loop_origin_iff, map_exhausted_iff]
  apply exists_congr
  intro t
  have hn := (Val.evalT_ends t.st c).2
  simp only [hn, false_or]

end Solidity.Correctness.Lowering.Total.IntrinsicExhaustionSites

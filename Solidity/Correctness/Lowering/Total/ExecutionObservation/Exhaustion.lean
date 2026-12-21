import Solidity.Correctness.Lowering.Total.ExecutionObservation

/-! Ordinary and exhaustion correspondence for the lossless observations (part
of e2b-execution-observation-rest), against the unchanged Source executor
(`AnnotationInputProposal.execute`) and intrinsic run, with no input premise.
`ExhaustedAt` is the Source timeout of one horizon (`source_exhausted_iff`),
`RefusedAt` assumption refusal, `OrdinaryAt` a complete non-timeout result
(success, revert, panic-encoded revert, stuck). `Unresolved` (every horizon
exhausted) is never called divergence and follows from no single horizon.
`actual` is master's fuel-independent `snapshot`, `none` iff unresolved; a
refusal keeps origin, guard and states, not the receipt's fuel and proof.
Intrinsic `Exhausted` is another notion (`THalt.exhausted`: `assumeFalse` and
resource limits, no horizon), unrelated to `ExhaustedAt` here: no Source-to-
target correspondence is claimed, and `lowerLoopsCorrect` stays Unstated. -/
namespace Solidity.Correctness.Lowering.Total.ExecutionObservation.Exhaustion

open AnnotationInputProposal (Input Env execute snapshot_timeout_iff)
open LoopExhaustionReference (Result forget inject liftResult snapshot)

/-- The partial projection is exact: only the injection of `x` projects to `x`. -/
theorem forget_eq_some_iff {E Γ Δ} (r : Result E Γ Δ) (x : Source.ExecutionObservation.Result E Γ Δ) :

    forget r = some x ↔ r = inject x := by
  refine ⟨fun h => ?_, fun h => h ▸ LoopExhaustionReference.forget_inject x⟩
  rcases r with ⟨(halt | receipt) | value, state⟩ <;> cases h <;> rfl

/-- The snapshot of an ordinary result determines the whole result. -/
theorem eq_inject_of_snapshot {E Γ Δ} {r : Result E Γ Δ} {x : Source.ExecutionObservation.Result E Γ Δ}
    (h : snapshot r = snapshot (inject x)) : r = inject x := by
  rcases r with ⟨result, state⟩
  rcases x with ⟨xr, xs⟩
  cases result with
  | ok value => cases xr <;> simp_all [snapshot, inject, liftResult]
  | error why => cases why <;> cases xr <;> simp_all [snapshot, inject, liftResult]

/-- An injected result times out exactly when the Source result does. -/
theorem timedOut_inject_iff {E Γ Δ} (x : Source.ExecutionObservation.Result E Γ Δ) :

    LoopExhaustionReference.TimedOut (inject x) ↔ x.1 = .error .timeout := by
  rcases x with ⟨xr, xs⟩
  cases xr <;> simp [LoopExhaustionReference.TimedOut, inject, liftResult]

/-- Exhaustion of horizon `n`: the result is the Source timeout. -/
def ExhaustedAt (a : Input) (e : Env a) (n : Nat) : Prop :=
  LoopExhaustionReference.TimedOut (execute a e n)

/-- Assumption refusal at horizon `n`. -/
def RefusedAt (a : Input) (e : Env a) (n : Nat) : Prop :=
  LoopExhaustionReference.Exhausted (execute a e n)

/-- The ordinary terminal observation at `n`: the complete result and state, not timeout. -/
def OrdinaryAt (a : Input) (e : Env a) (n : Nat) (r : SourceResult a.erase) : Prop :=
  forget (execute a e n) = some r ∧ r.1 ≠ .error .timeout

/-- Every horizon is exhausted. A statement about the evaluator family only. -/
def Unresolved (a : Input) (e : Env a) : Prop := ∀ n, ExhaustedAt a e n

variable {a : Input} {e : Env a} {n m : Nat} {r r' : SourceResult a.erase}

theorem ordinaryAt_iff :
    OrdinaryAt a e n r ↔ execute a e n = inject r ∧ r.1 ≠ .error .timeout :=
  and_congr_left fun _ => forget_eq_some_iff _ _

/-- Every horizon observes one of the three (exclusive by the `not_exhausted` lemmas). -/
theorem classify (a : Input) (e : Env a) (n : Nat) :
    (∃ r, OrdinaryAt a e n r) ∨ ExhaustedAt a e n ∨ RefusedAt a e n := by
  cases h : forget (execute a e n) with
  | none => exact .inr (.inr ((LoopExhaustionReference.forget_none_iff_exhausted _).mp h))
  | some r =>
    rcases Classical.em (r.1 = .error .timeout) with timeout | done
    · refine .inr (.inl ?_)
      unfold ExhaustedAt
      rw [(forget_eq_some_iff _ _).mp h]
      exact (timedOut_inject_iff r).mpr timeout
    · exact .inl ⟨r, h, done⟩

theorem OrdinaryAt.not_exhausted (h : OrdinaryAt a e n r) : ¬ ExhaustedAt a e n := by
  intro timeout
  unfold ExhaustedAt at timeout
  rw [((ordinaryAt_iff).mp h).1] at timeout
  exact h.2 ((timedOut_inject_iff r).mp timeout)

theorem RefusedAt.not_exhausted (h : RefusedAt a e n) : ¬ ExhaustedAt a e n := by
  intro timeout
  obtain ⟨receipt, refused⟩ := h
  cases (refused.symm.trans timeout : _)

/-- Exhaustion is distinct from refusal, revert, panic-encoded revert, stuck and success. -/
theorem ExhaustedAt.distinct (h : ExhaustedAt a e n) :
    ¬ RefusedAt a e n ∧ (∀ r, ¬ OrdinaryAt a e n r) ∧
    (∀ data, (execute a e n).1 ≠ .error (.source (.revert data))) ∧
    (∀ code, (execute a e n).1 ≠ liftResult (Source.panic code)) ∧
    (∀ reason, (execute a e n).1 ≠ .error (.source (.stuck reason))) ∧
    ∀ value, (execute a e n).1 ≠ .ok value := by
  have timeout : (execute a e n).1 = .error (.source .timeout) := h
  refine ⟨fun refused => refused.not_exhausted h, fun r ordinary => ordinary.not_exhausted h,
    ?_, ?_, ?_, ?_⟩ <;> intro x other <;> cases (timeout.symm.trans other : _)

/-- The unchanged stability of the executor, at this vocabulary. -/
theorem below (a : Input) (e : Env a) (le : n ≤ m) :
    ExhaustedAt a e n ∨ snapshot (execute a e n) = snapshot (execute a e m) :=
  LoopExhaustionReference.run_below e.glob e.frame n m e.nps e.placeholder
    a.items e.initial.1 (.nil, e.initial.2) e.plan e.calldataKnown [] le

/-- A completed horizon fixes the observation of every larger one. -/
theorem stable_of_done (le : n ≤ m) (done : ¬ ExhaustedAt a e n) :
    snapshot (execute a e m) = snapshot (execute a e n) :=
  ((below a e le).resolve_left done).symm

/-- Exhaustion is closed under smaller horizons. -/
theorem ExhaustedAt.downward (le : n ≤ m) (h : ExhaustedAt a e m) : ExhaustedAt a e n := by
  rcases below a e le with timeout | same
  · exact timeout
  · exact (snapshot_timeout_iff _).mp (same ▸ (snapshot_timeout_iff _).mpr h)

/-- Exhaustion at `n` says precisely that no horizon up to `n` completed. -/
theorem exhaustedAt_iff_prefix : ExhaustedAt a e n ↔ ∀ k, k ≤ n → ExhaustedAt a e k :=
  ⟨fun h _ le => h.downward le, fun h => h n (Nat.le_refl n)⟩

/-- An ordinary observation is stable at every larger horizon (reused `ordinary_stable`). -/
theorem OrdinaryAt.stable (h : OrdinaryAt a e n r) (more : n ≤ m) : OrdinaryAt a e m r :=
  ⟨AnnotationInputProposal.ordinary_stable a e h.1 h.2 more, h.2⟩

/-- An ordinary execution is refused at no horizon (the reused `ordinary_never_refused`). -/
theorem OrdinaryAt.never_refused (h : OrdinaryAt a e n r) (m : Nat) : ¬ RefusedAt a e m :=
  AnnotationInputProposal.ordinary_never_refused a e h.1 h.2 m

/-- Two ordinary observations of one execution agree, whatever their horizons. -/
theorem OrdinaryAt.unique (h : OrdinaryAt a e n r) (h' : OrdinaryAt a e m r') : r = r' :=
  Option.some.inj ((h.stable (Nat.le_max_left n m)).1.symm.trans (h'.stable (Nat.le_max_right n m)).1)

/-- The actual run: the horizon-independent observation, `none` when unresolved. -/
noncomputable def actual (a : Input) (e : Env a) :
    Option (AnnotationInputProposal.SegmentSnapshot a.env a.before a.after) :=
  open Classical in
  if h : ∃ n, ¬ ExhaustedAt a e n then some (snapshot (execute a e (Classical.choose h)))
  else none

/-- A completed horizon observes the actual run. -/
theorem actual_of_done (done : ¬ ExhaustedAt a e n) :
    actual a e = some (snapshot (execute a e n)) := by
  have h : ∃ n, ¬ ExhaustedAt a e n := ⟨n, done⟩
  unfold actual
  rw [dif_pos h]
  congr 1
  rcases Nat.le_total n (Classical.choose h) with le | le
  · exact stable_of_done le done
  · exact (stable_of_done le (Classical.choose_spec h)).symm

/-- The actual run is unresolved exactly when every horizon is exhausted. -/
theorem actual_eq_none_iff : actual a e = none ↔ Unresolved a e := by
  refine ⟨fun absent n => Classical.byContradiction fun done => ?_, fun all => ?_⟩
  · rw [actual_of_done done] at absent
    cases absent
  · unfold actual
    rw [dif_neg]
    rintro ⟨n, done⟩
    exact done (all n)

/-- A resolved actual run is the observation of some completed horizon. -/
theorem actual_eq_some {s : AnnotationInputProposal.SegmentSnapshot a.env a.before a.after} (h : actual a e = some s) :
    ∃ n, ¬ ExhaustedAt a e n ∧ snapshot (execute a e n) = s := by
  apply Classical.byContradiction
  intro absent
  have all : Unresolved a e := fun n => Classical.byContradiction fun done =>
    absent ⟨n, done, Option.some.inj ((actual_of_done done).symm.trans h)⟩
  rw [(actual_eq_none_iff).mpr all] at h
  cases h

/-- At every horizon: exhausted iff not the actual run. A later horizon may still complete. -/
theorem exhaustedAt_iff_actual :
    ExhaustedAt a e n ↔ actual a e ≠ some (snapshot (execute a e n)) := by
  refine ⟨fun timeout h => ?_, fun h => Classical.byContradiction fun done => h (actual_of_done done)⟩
  obtain ⟨k, done, same⟩ := actual_eq_some h
  exact done ((snapshot_timeout_iff _).mp (same ▸ (snapshot_timeout_iff _).mpr timeout))

/-- The actual run is exactly the observation of all sufficiently large horizons. -/
theorem actual_eq_some_iff {s : AnnotationInputProposal.SegmentSnapshot a.env a.before a.after} :
    actual a e = some s ↔
      ∃ N, ∀ n, N ≤ n → ¬ ExhaustedAt a e n ∧ snapshot (execute a e n) = s := by
  constructor
  · intro h
    obtain ⟨k, done, same⟩ := actual_eq_some h
    exact ⟨k, fun n le => ⟨fun timeout => done (timeout.downward le),
      (stable_of_done le done).trans same⟩⟩
  · rintro ⟨N, h⟩
    obtain ⟨done, same⟩ := h N (Nat.le_refl N)
    rw [actual_of_done done, same]

/-- An ordinary terminal observation equals the actual run. -/
theorem OrdinaryAt.actual_eq (h : OrdinaryAt a e n r) :
    actual a e = some (snapshot (inject r)) := by
  rw [actual_of_done h.not_exhausted, ((ordinaryAt_iff).mp h).1]

/-- At every horizon: `r` is observed iff the horizon completed and the actual run is `r`. -/
theorem ordinaryAt_iff_actual :
    OrdinaryAt a e n r ↔ ¬ ExhaustedAt a e n ∧ actual a e = some (snapshot (inject r)) := by
  refine ⟨fun h => ⟨h.not_exhausted, h.actual_eq⟩, fun ⟨done, run⟩ => ?_⟩
  have same : execute a e n = inject r :=
    eq_inject_of_snapshot (Option.some.inj ((actual_of_done done).symm.trans run))
  refine (ordinaryAt_iff).mpr ⟨same, fun timeout => done ?_⟩
  unfold ExhaustedAt
  rw [same]
  exact (timedOut_inject_iff r).mpr timeout

/-- A refusal is the actual run, with its origin and both states. -/
theorem RefusedAt.actual_refusal (h : RefusedAt a e n) :
    ∃ refusal state, actual a e = some (.error (.inr refusal), state) := by
  obtain ⟨receipt, refused⟩ := h
  refine ⟨⟨receipt.ctx, receipt.origin, receipt.guard, receipt.glob, receipt.frame,
    receipt.plan, receipt.calldataKnown, receipt.before, receipt.after⟩, (execute a e n).2, ?_⟩
  rw [actual_of_done (RefusedAt.not_exhausted ⟨receipt, refused⟩)]
  simp only [snapshot, refused]

/-- A completed horizon refutes unresolvedness, even after exhausted ones. -/
theorem not_unresolved_of_done (done : ¬ ExhaustedAt a e n) : ¬ Unresolved a e :=
  fun all => done (all n)

section Legacy

variable {s : SourceProgram} (e : SourceExecution s)

/-- On an unannotated program the lossless Source observation times out iff exhausted. -/
theorem source_exhausted_iff (n : Nat) :
    Source.ExecutionObservation.TimedOut (source e n) ↔
      ExhaustedAt (LoopExhaustionReference.Program.ofSource s) e n :=
  (timedOut_inject_iff (e.result n)).symm

/-- Unresolvedness here is that of the lossless Source family. -/
theorem source_unresolved_iff :
    Source.ExecutionObservation.Unresolved (fun n => source e n) ↔
      Unresolved (LoopExhaustionReference.Program.ofSource s) e :=
  forall_congr' fun n => source_exhausted_iff e n

/-- The lossless Source observation is ordinary iff it is the whole non-timeout result. -/
theorem source_ordinary_iff (n : Nat) (r : SourceResult s) :
    OrdinaryAt (LoopExhaustionReference.Program.ofSource s) e n r ↔
      (source e n).result = r ∧ ¬ Source.ExecutionObservation.TimedOut (source e n) := by
  constructor
  · rintro ⟨observed, done⟩
    obtain rfl : e.result n = r :=
      Option.some.inj ((LoopExhaustionReference.legacy_compatibility s e n).symm.trans observed)
    exact ⟨rfl, done⟩
  · rintro ⟨rfl, done⟩
    exact ⟨LoopExhaustionReference.legacy_compatibility s e n, done⟩

private theorem first_prefix {f : Nat → Option Roadmap.Outcome} {o : Option Roadmap.Outcome} :
    ∀ n, (∀ k, k ≤ n → f k = none ∨ f k = o) →
      (Observe.first f n = none ∨ Observe.first f n = o) ∧ (f n = o → Observe.first f n = o)
  | 0, h => ⟨h 0 (Nat.le_refl 0), id⟩
  | n + 1, h => by
    have last := h (n + 1) (Nat.le_refl _)
    rcases (first_prefix n fun k le => h k (Nat.le_succ_of_le le)).1 with absent | same
    · simp only [Observe.first, absent]
      exact ⟨last, id⟩
    · cases o with
      | none =>
        simp only [Observe.first, same]
        exact ⟨last, id⟩
      | some outcome => simp only [Observe.first, same, or_true, implies_true, and_self]

/-- Through `source_policy`: from an ordinary horizon onward the frozen policy
observes the outcome kind of that one result (the kind only). -/
theorem ordinary_policy {n m : Nat} {r : SourceResult s}
    (h : OrdinaryAt (LoopExhaustionReference.Program.ofSource s) e n r) (more : n ≤ m) :
    (Observe.source s).observe e m e.result = Observe.silent (Observe.sourceOutcome r.1) := by
  rw [← source_policy]
  refine congrArg Observe.silent ((first_prefix m fun k _ => ?_).2 ?_)
  · rcases Classical.em (ExhaustedAt (LoopExhaustionReference.Program.ofSource s) e k) with
      timeout | done
    · have result : (source e k).result.1 = .error .timeout := (source_exhausted_iff e k).mpr timeout
      exact .inl (by simp only [result, Observe.sourceOutcome])
    · exact .inr (by
        rw [((source_ordinary_iff e k r).mp ((ordinaryAt_iff_actual).mpr ⟨done, h.actual_eq⟩)).1])
  · rw [((source_ordinary_iff e m r).mp (h.stable more)).1]

/-- The frozen Source policy observes nothing at an exhausted horizon. Not
conversely: a stuck result also observes nothing under that policy. -/
theorem exhausted_policy {n : Nat}
    (h : ExhaustedAt (LoopExhaustionReference.Program.ofSource s) e n) :
    (Observe.source s).observe e n e.result = Observe.silent none := by
  rw [← source_policy]
  have timeout : ∀ k, k ≤ n → Observe.sourceOutcome (source e k).result.1 = none := by
    intro k le
    have result : (source e k).result.1 = .error .timeout :=
      (source_exhausted_iff e k).mpr (h.downward le)
    simp only [result, Observe.sourceOutcome]
  exact congrArg Observe.silent
    ((first_prefix n fun k le => .inl (timeout k le)).2 (timeout n (Nat.le_refl n)))

end Legacy

section Target

variable {C : Contract} {Γ : Ctx} (p : Blk C Γ) (t : State C Γ)

/-- Intrinsic exhaustion is distinct from divergence, revert, panic and success. -/
theorem target_exhausted_distinct (h : Solidity.ExecutionObservation.Exhausted (target p t)) :
    ¬ Solidity.ExecutionObservation.Diverges (target p t) ∧
    (target p t).result ≠ .error .revert ∧ (target p t).result ≠ .error .panic ∧
    (∀ data, (target p t).result ≠ .error (.revertWith data)) ∧
    ∀ out, (target p t).result ≠ .ok out := by
  have exhausted : (target p t).result = .error .exhausted := h
  rw [exhausted]
  exact ⟨Solidity.ExecutionObservation.exhausted_not_diverges h, nofun, nofun,
    fun _ => nofun, fun _ => nofun⟩

/-- Through `target_policy`: nothing is observed at any bound for an exhausted run. -/
theorem target_exhausted_policy (h : Solidity.ExecutionObservation.Exhausted (target p t))
    (n : Nat) : (Observe.target p).observe t n (fun _ => p.2.run t) = Observe.silent none := by
  rw [← target_policy, (h : (target p t).result = .error .exhausted)]
  rfl

/-- Nor for a diverging run: the policy conflates what the lossless observations separate. -/
theorem target_diverges_policy (h : Solidity.ExecutionObservation.Diverges (target p t))
    (n : Nat) : (Observe.target p).observe t n (fun _ => p.2.run t) = Observe.silent none := by
  rw [← target_policy, (h : (target p t).result = .error .diverge)]
  rfl

end Target

end Solidity.Correctness.Lowering.Total.ExecutionObservation.Exhaustion

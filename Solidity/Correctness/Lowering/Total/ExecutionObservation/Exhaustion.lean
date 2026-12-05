import Solidity.Correctness.Lowering.Total.ExecutionObservation

/-! Ordinary and exhaustion correspondence for the lossless observations
(part of e2b-execution-observation-rest). Everything is stated against the
unchanged Source executor, through `AnnotationInputProposal.execute`, and the
unchanged intrinsic run.

Vocabulary, fixed here because the existing names overlap:

* `ExhaustedAt a e n`: the horizon `n` ran out, the result of the annotated
  executor is the Source timeout. This is a fact about one finite horizon. On
  an unannotated program it is the timeout of the legacy Source observation
  (`source_exhausted_iff`); an annotated program has no such reading through
  its erasure, since a refusal can stop a run its erasure completes.
* `RefusedAt a e n`: an assumption refusal (`LoopExhaustionReference.Exhausted`,
  whose name predates this module).
* `OrdinaryAt a e n r`: the complete result `r`, with its state, and `r` is not
  a timeout. Success, revert, panic-encoded revert and stuck are all ordinary.
* `Unresolved a e`: every horizon is exhausted. Nothing here calls that
  divergence of an EVM run, and a single `ExhaustedAt` never implies it.
* `actual a e`: the horizon-independent run, `none` exactly when unresolved.
  It is the fuel-independent `snapshot` of master: complete for ordinary
  results; a refusal keeps its origin, guard and both states but not the fuel
  and proof of the raw receipt, which differ between horizons.
* Intrinsic `Exhausted` (last section) is a different notion: the halt
  `THalt.exhausted` of the horizon-free run, reached by `assumeFalse` and by
  resource limits. The intrinsic result has one tag for both, so it cannot be
  separated from a refusal on that side. It is never related to `ExhaustedAt`
  here, and no Source-to-target correspondence is claimed; the parent composes
  the two sides.

No premise restricts the program, plan, calldata, frame or state. The target
`Solidity.Goals.lowerLoopsCorrect` stays Unstated; this module binds no goal. -/
namespace Solidity.Correctness.Lowering.Total.ExecutionObservation.Exhaustion

open AnnotationInputProposal (Input Env execute)
open LoopExhaustionReference (Result forget inject liftResult snapshot)

/-! ## Result facts -/

/-- The partial projection is exact on its domain: nothing but the injection
of `x` projects to `x`. -/
theorem forget_eq_some_iff {E Γ Δ} (r : Result E Γ Δ)
    (x : Source.R (Source.Out E.layout Γ Δ) × (Source.Locals E.layout [] × Source.St E)) :
    forget r = some x ↔ r = inject x := by
  constructor
  · intro h
    rcases r with ⟨result, state⟩
    cases result with
    | ok value =>
      obtain rfl : (Except.ok value, state) = x := Option.some.inj h
      rfl
    | error why =>
      cases why with
      | source halt =>
        obtain rfl : (Except.error halt, state) = x := Option.some.inj h
        rfl
      | refused receipt => cases h
  · rintro rfl
    exact LoopExhaustionReference.forget_inject x

/-- The snapshot of an ordinary result determines the whole result. -/
theorem eq_inject_of_snapshot {E Γ Δ} {r : Result E Γ Δ}
    {x : Source.R (Source.Out E.layout Γ Δ) × (Source.Locals E.layout [] × Source.St E)}
    (h : snapshot r = snapshot (inject x)) : r = inject x := by
  rcases r with ⟨result, state⟩
  rcases x with ⟨xr, xs⟩
  cases result with
  | ok value => cases xr <;> simp_all [snapshot, inject, liftResult]
  | error why => cases why <;> cases xr <;> simp_all [snapshot, inject, liftResult]

/-- An injected result times out exactly when the Source result does. -/
theorem timedOut_inject_iff {E Γ Δ}
    (x : Source.R (Source.Out E.layout Γ Δ) × (Source.Locals E.layout [] × Source.St E)) :
    LoopExhaustionReference.TimedOut (inject x) ↔ x.1 = .error .timeout := by
  rcases x with ⟨xr, xs⟩
  cases xr <;> simp [LoopExhaustionReference.TimedOut, inject, liftResult]

/-! ## The three horizon observations -/

/-- The fuel-independent complete observation: every result tag, the refusal
origin with both of its states, and the complete post-state. -/
abbrev Snapshot (a : Input) :=
  Except (Source.Halt ⊕ LoopExhaustionReference.RefusalState a.env)
    (Source.Out a.env.layout a.before a.after) ×
    (Source.Locals a.env.layout [] × Source.St a.env)

/-- Exhaustion of horizon `n`: the actual result is the Source timeout. -/
def ExhaustedAt (a : Input) (e : Env a) (n : Nat) : Prop :=
  LoopExhaustionReference.TimedOut (execute a e n)

/-- Assumption refusal at horizon `n`. -/
def RefusedAt (a : Input) (e : Env a) (n : Nat) : Prop :=
  LoopExhaustionReference.Exhausted (execute a e n)

/-- The ordinary terminal observation `r` at horizon `n`: the complete Source
result and state, other than timeout. -/
def OrdinaryAt (a : Input) (e : Env a) (n : Nat) (r : SourceResult a.erase) : Prop :=
  forget (execute a e n) = some r ∧ r.1 ≠ .error .timeout

/-- Every horizon is exhausted. A statement about the evaluator family only. -/
def Unresolved (a : Input) (e : Env a) : Prop := ∀ n, ExhaustedAt a e n

variable {a : Input} {e : Env a} {n m : Nat} {r r' : SourceResult a.erase}

theorem ordinaryAt_iff :
    OrdinaryAt a e n r ↔ execute a e n = inject r ∧ r.1 ≠ .error .timeout :=
  and_congr_left fun _ => forget_eq_some_iff _ _

/-- The exhausted result written out: the Source timeout together with the
timeout state, which stays in the observation. This only unfolds the
definition; the correspondence with the actual run is `exhaustedAt_iff_actual`
and `exhaustedAt_iff_prefix`. -/
theorem exhaustedAt_iff_timeout :
    ExhaustedAt a e n ↔ execute a e n = inject (.error .timeout, (execute a e n).2) := by
  constructor
  · intro h
    exact Prod.ext h rfl
  · intro h
    exact (congrArg Prod.fst h : _)

/-- The same through the compatibility projection. -/
theorem exhaustedAt_iff_forget :
    ExhaustedAt a e n ↔ forget (execute a e n) = some (.error .timeout, (execute a e n).2) :=
  exhaustedAt_iff_timeout.trans (forget_eq_some_iff _ _).symm

/-- Every horizon observes one of the three; no horizon is left out. They
exclude one another by `OrdinaryAt.not_exhausted`, `RefusedAt.not_exhausted`
and `OrdinaryAt.never_refused`. -/
theorem classify (a : Input) (e : Env a) (n : Nat) :
    (∃ r, OrdinaryAt a e n r) ∨ ExhaustedAt a e n ∨ RefusedAt a e n := by
  rcases h : execute a e n with ⟨result, state⟩
  cases result with
  | ok value =>
    exact .inl ⟨(.ok value, state), ordinaryAt_iff.mpr ⟨h, fun x => by cases x⟩⟩
  | error why =>
    cases why with
    | refused receipt => exact .inr (.inr ⟨receipt, by rw [h]⟩)
    | source halt =>
      cases halt with
      | timeout => exact .inr (.inl (by unfold ExhaustedAt; rw [h]; rfl))
      | revert data =>
        exact .inl ⟨(.error (.revert data), state), ordinaryAt_iff.mpr ⟨h, fun x => by cases x⟩⟩
      | stuck reason =>
        exact .inl ⟨(.error (.stuck reason), state), ordinaryAt_iff.mpr ⟨h, fun x => by cases x⟩⟩

theorem OrdinaryAt.not_exhausted (h : OrdinaryAt a e n r) : ¬ ExhaustedAt a e n := by
  intro timeout
  unfold ExhaustedAt at timeout
  rw [(ordinaryAt_iff.mp h).1] at timeout
  exact h.2 ((timedOut_inject_iff r).mp timeout)

theorem RefusedAt.not_exhausted (h : RefusedAt a e n) : ¬ ExhaustedAt a e n := by
  intro timeout
  obtain ⟨receipt, refused⟩ := h
  cases (refused.symm.trans timeout : _)

/-- Exhaustion is distinct from refusal, from every ordinary result, and in
particular from revert, panic-encoded revert, stuck and success. -/
theorem ExhaustedAt.distinct (h : ExhaustedAt a e n) :
    ¬ RefusedAt a e n ∧ (∀ r, ¬ OrdinaryAt a e n r) ∧
    (∀ data, (execute a e n).1 ≠ .error (.source (.revert data))) ∧
    (∀ code, (execute a e n).1 ≠ liftResult (Source.panic code)) ∧
    (∀ reason, (execute a e n).1 ≠ .error (.source (.stuck reason))) ∧
    ∀ value, (execute a e n).1 ≠ .ok value := by
  have timeout : (execute a e n).1 = .error (.source .timeout) := h
  refine ⟨fun refused => refused.not_exhausted h, fun r ordinary => ordinary.not_exhausted h,
    ?_, ?_, ?_, ?_⟩ <;> intro x other <;> cases (timeout.symm.trans other : _)

/-! ## Horizon growth -/

/-- The unchanged stability of the executor, at this vocabulary. -/
theorem below (a : Input) (e : Env a) (le : n ≤ m) :
    ExhaustedAt a e n ∨ snapshot (execute a e n) = snapshot (execute a e m) :=
  LoopExhaustionReference.run_below e.glob e.frame n m e.nps e.placeholder
    a.items e.initial.1 (.nil, e.initial.2) e.plan e.calldataKnown [] le

/-- A completed horizon fixes the complete observation of every larger one. -/
theorem stable_of_done (le : n ≤ m) (done : ¬ ExhaustedAt a e n) :
    snapshot (execute a e m) = snapshot (execute a e n) := by
  rcases below a e le with timeout | same
  · exact (done timeout).elim
  · exact same.symm

/-- Exhaustion is closed under smaller horizons. -/
theorem ExhaustedAt.downward (le : n ≤ m) (h : ExhaustedAt a e m) : ExhaustedAt a e n := by
  rcases below a e le with timeout | same
  · exact timeout
  · apply (AnnotationInputProposal.snapshot_timeout_iff _).mp
    rw [same]
    exact (AnnotationInputProposal.snapshot_timeout_iff _).mpr h

/-- Exhaustion at `n` says precisely that no horizon up to `n` completed. -/
theorem exhaustedAt_iff_prefix :
    ExhaustedAt a e n ↔ ∀ k, k ≤ n → ExhaustedAt a e k :=
  ⟨fun h _ le => h.downward le, fun h => h n (Nat.le_refl n)⟩

/-- An ordinary terminal observation is the same complete observation at every
larger horizon (the reused `ordinary_stable`). -/
theorem OrdinaryAt.stable (h : OrdinaryAt a e n r) (more : n ≤ m) : OrdinaryAt a e m r :=
  ⟨AnnotationInputProposal.ordinary_stable a e h.1 h.2 more, h.2⟩

/-- An ordinary execution is refused at no horizon (the reused
`ordinary_never_refused`). -/
theorem OrdinaryAt.never_refused (h : OrdinaryAt a e n r) (m : Nat) : ¬ RefusedAt a e m :=
  AnnotationInputProposal.ordinary_never_refused a e h.1 h.2 m

/-- Two ordinary observations of one execution agree, whatever their horizons. -/
theorem OrdinaryAt.unique (h : OrdinaryAt a e n r) (h' : OrdinaryAt a e m r') : r = r' :=
  Option.some.inj ((h.stable (Nat.le_max_left n m)).1.symm.trans
    (h'.stable (Nat.le_max_right n m)).1)

theorem RefusedAt.stable (h : RefusedAt a e n) (more : n ≤ m) : RefusedAt a e m :=
  LoopExhaustionReference.exhausted_mono a e more h

/-! ## The actual run -/

/-- The actual run of the execution: its complete horizon-independent
observation, or `none` when every horizon is exhausted. `none` is not a
divergence claim about any other semantics. -/
noncomputable def actual (a : Input) (e : Env a) : Option (Snapshot a) :=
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
  constructor
  · intro none n
    apply Classical.byContradiction
    intro done
    rw [actual_of_done done] at none
    cases none
  · intro all
    unfold actual
    rw [dif_neg]
    rintro ⟨n, done⟩
    exact done (all n)

/-- A resolved actual run is the observation of some completed horizon. -/
theorem actual_eq_some {s : Snapshot a} (h : actual a e = some s) :
    ∃ n, ¬ ExhaustedAt a e n ∧ snapshot (execute a e n) = s := by
  apply Classical.byContradiction
  intro absent
  have all : Unresolved a e := fun n => Classical.byContradiction fun done =>
    absent ⟨n, done, Option.some.inj ((actual_of_done done).symm.trans h)⟩
  rw [actual_eq_none_iff.mpr all] at h
  cases h

/-- At every horizon: the horizon completed if and only if its observation is
the actual run. -/
theorem done_iff_actual :
    ¬ ExhaustedAt a e n ↔ actual a e = some (snapshot (execute a e n)) := by
  refine ⟨actual_of_done, fun h timeout => ?_⟩
  obtain ⟨k, done, same⟩ := actual_eq_some h
  apply done
  apply (AnnotationInputProposal.snapshot_timeout_iff _).mp
  rw [same]
  exact (AnnotationInputProposal.snapshot_timeout_iff _).mpr timeout

/-- At every horizon: exhaustion if and only if the observation is not yet the
actual run. Whether a later horizon completes is left open, not denied. -/
theorem exhaustedAt_iff_actual :
    ExhaustedAt a e n ↔ actual a e ≠ some (snapshot (execute a e n)) :=
  ⟨fun h same => done_iff_actual.mpr same h,
    fun h => Classical.byContradiction fun done => h (actual_of_done done)⟩

/-- The actual run is exactly the observation of all sufficiently large
horizons. -/
theorem actual_eq_some_iff {s : Snapshot a} :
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
  rw [actual_of_done h.not_exhausted, (ordinaryAt_iff.mp h).1]

/-- Both directions at every horizon: the ordinary observation `r` is seen at
`n` exactly when `n` completed and the actual run is `r`. -/
theorem ordinaryAt_iff_actual :
    OrdinaryAt a e n r ↔ ¬ ExhaustedAt a e n ∧ actual a e = some (snapshot (inject r)) := by
  refine ⟨fun h => ⟨h.not_exhausted, h.actual_eq⟩, fun ⟨done, run⟩ => ?_⟩
  have same : execute a e n = inject r :=
    eq_inject_of_snapshot (Option.some.inj ((actual_of_done done).symm.trans run))
  refine ordinaryAt_iff.mpr ⟨same, fun timeout => done ?_⟩
  unfold ExhaustedAt
  rw [same]
  exact (timedOut_inject_iff r).mpr timeout

/-- The actual run is the ordinary result `r` exactly when all sufficiently
large horizons observe `r`. -/
theorem actual_ordinary_iff :
    actual a e = some (snapshot (inject r)) ↔ ∃ N, ∀ n, N ≤ n → OrdinaryAt a e n r := by
  constructor
  · intro h
    obtain ⟨N, later⟩ := actual_eq_some_iff.mp h
    exact ⟨N, fun n le => ordinaryAt_iff_actual.mpr ⟨(later n le).1, h⟩⟩
  · rintro ⟨N, h⟩
    exact (h N (Nat.le_refl N)).actual_eq

/-- A refusal is also the actual run, with its origin and both states; it is
neither an ordinary result nor unresolved. -/
theorem RefusedAt.actual_refusal (h : RefusedAt a e n) :
    ∃ refusal state, actual a e = some (.error (.inr refusal), state) := by
  obtain ⟨receipt, refused⟩ := h
  refine ⟨⟨receipt.ctx, receipt.origin, receipt.guard, receipt.glob, receipt.frame,
    receipt.plan, receipt.calldataKnown, receipt.before, receipt.after⟩, (execute a e n).2, ?_⟩
  rw [actual_of_done (RefusedAt.not_exhausted ⟨receipt, refused⟩)]
  simp only [snapshot, refused]

theorem unresolved_iff_actual : Unresolved a e ↔ actual a e = none := actual_eq_none_iff.symm

/-- After an exhausted horizon the family is unresolved, or a strictly larger
horizon completes with the actual run. This is a case split, true of every
execution; that both cases occur is shown by the controls. -/
theorem ExhaustedAt.later (h : ExhaustedAt a e n) :
    Unresolved a e ∨
      ∃ m, n < m ∧ ¬ ExhaustedAt a e m ∧ actual a e = some (snapshot (execute a e m)) := by
  apply Classical.byContradiction
  intro neither
  apply neither
  left
  intro m
  apply Classical.byContradiction
  intro done
  apply neither
  right
  refine ⟨m, Nat.lt_of_not_le fun le => done (h.downward le), done, actual_of_done done⟩

/-- A completed horizon refutes unresolvedness, even after exhausted ones. -/
theorem not_unresolved_of_done (done : ¬ ExhaustedAt a e n) : ¬ Unresolved a e :=
  fun all => done (all n)

/-! ## Legacy Source observations and the frozen Source policy -/

section Legacy

variable {s : SourceProgram} (e : SourceExecution s)

/-- On an unannotated program the lossless Source observation times out
exactly at exhaustion. -/
theorem source_exhausted_iff (n : Nat) :
    Source.ExecutionObservation.TimedOut (source e n) ↔
      ExhaustedAt (LoopExhaustionReference.Program.ofSource s) e n :=
  (timedOut_inject_iff (e.result n)).symm

/-- On an unannotated program this module's unresolvedness is that of the
lossless Source family. -/
theorem source_unresolved_iff :
    Source.ExecutionObservation.Unresolved (fun n => source e n) ↔
      Unresolved (LoopExhaustionReference.Program.ofSource s) e :=
  forall_congr' fun n => source_exhausted_iff e n

/-- The lossless Source observation is ordinary exactly when it is the whole
non-timeout result. -/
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

/-- An unannotated program is refused at no horizon. -/
theorem source_never_refused (n : Nat) :
    ¬ RefusedAt (LoopExhaustionReference.Program.ofSource s) e n := by
  intro refused
  have absent := (LoopExhaustionReference.forget_none_iff_exhausted _).mpr refused
  rw [LoopExhaustionReference.legacy_compatibility s e n] at absent
  cases absent

private theorem first_prefix {f : Nat → Option Roadmap.Outcome} {o : Option Roadmap.Outcome} :
    ∀ n, (∀ k, k ≤ n → f k = none ∨ f k = o) →
      Observe.first f n = none ∨ Observe.first f n = o
  | 0, h => h 0 (Nat.le_refl 0)
  | n + 1, h => by
    rcases first_prefix n (fun k le => h k (Nat.le_succ_of_le le)) with absent | same
    · simp only [Observe.first, absent]
      exact h (n + 1) (Nat.le_refl _)
    · cases o with
      | none =>
        simp only [Observe.first, same]
        exact h (n + 1) (Nat.le_refl _)
      | some outcome => exact .inr (by simp only [Observe.first, same])

private theorem first_last {f : Nat → Option Roadmap.Outcome} {o : Option Roadmap.Outcome}
    (n : Nat) (h : ∀ k, k ≤ n → f k = none ∨ f k = o) (last : f n = o) :
    Observe.first f n = o := by
  cases n with
  | zero => exact last
  | succ n =>
    rcases first_prefix n (fun k le => h k (Nat.le_succ_of_le le)) with absent | same
    · simp only [Observe.first, absent]
      exact last
    · cases o with
      | none =>
        simp only [Observe.first, same]
        exact last
      | some outcome => simp only [Observe.first, same]

/-- The frozen Source policy, read through `source_policy`: from an ordinary
horizon onward it observes the outcome kind of that one result. The policy
keeps the kind only; the lossless family above keeps the rest. -/
theorem ordinary_policy {n m : Nat} {r : SourceResult s}
    (h : OrdinaryAt (LoopExhaustionReference.Program.ofSource s) e n r) (more : n ≤ m) :
    (Observe.source s).observe e m e.result = Observe.silent (Observe.sourceOutcome r.1) := by
  rw [← source_policy]
  apply congrArg Observe.silent
  apply first_last
  · intro k _
    rcases Classical.em (ExhaustedAt (LoopExhaustionReference.Program.ofSource s) e k) with
      timeout | done
    · left
      have result : (source e k).result.1 = .error .timeout := (source_exhausted_iff e k).mpr timeout
      simp only [result, Observe.sourceOutcome]
    · right
      have same := ((source_ordinary_iff e k r).mp (ordinaryAt_iff_actual.mpr ⟨done, h.actual_eq⟩)).1
      rw [same]
  · rw [((source_ordinary_iff e m r).mp (h.stable more)).1]

/-- The frozen Source policy observes nothing at an exhausted horizon. The
converse fails by design of that policy (a stuck result also observes nothing);
exhaustion itself is read from the lossless observation, not from the policy. -/
theorem exhausted_policy {n : Nat}
    (h : ExhaustedAt (LoopExhaustionReference.Program.ofSource s) e n) :
    (Observe.source s).observe e n e.result = Observe.silent none := by
  rw [← source_policy]
  apply congrArg Observe.silent
  have timeout : ∀ k, k ≤ n → Observe.sourceOutcome (source e k).result.1 = none := by
    intro k le
    have result : (source e k).result.1 = .error .timeout :=
      (source_exhausted_iff e k).mpr (h.downward le)
    simp only [result, Observe.sourceOutcome]
  exact first_last n (fun k le => .inl (timeout k le)) (timeout n (Nat.le_refl n))

end Legacy

/-! ## The intrinsic run

The intrinsic run has no horizon: one result, observed at every bound. Its
`exhausted` halt (`assumeFalse` or a resource limit, one tag for both) is kept
apart from `diverge`, although the frozen target policy observes nothing for
either. Every other result is observed by `target_policy` unchanged at every
bound. -/

section Target

variable {C : Contract} {Γ : Ctx} (p : Blk C Γ) (t : State C Γ)

theorem target_exhausted_iff :
    Solidity.ExecutionObservation.Exhausted (target p t) ↔ p.2.run t = .error .exhausted :=
  Iff.rfl

theorem target_diverges_iff :
    Solidity.ExecutionObservation.Diverges (target p t) ↔ p.2.run t = .error .diverge :=
  Iff.rfl

/-- Intrinsic exhaustion is distinct from divergence, revert (with or without
data), panic and success. -/
theorem target_exhausted_distinct (h : Solidity.ExecutionObservation.Exhausted (target p t)) :
    ¬ Solidity.ExecutionObservation.Diverges (target p t) ∧
    (target p t).result ≠ .error .revert ∧ (target p t).result ≠ .error .panic ∧
    (∀ data, (target p t).result ≠ .error (.revertWith data)) ∧
    ∀ out, (target p t).result ≠ .ok out := by
  have exhausted : (target p t).result = .error .exhausted := h
  refine ⟨Solidity.ExecutionObservation.exhausted_not_diverges h, ?_, ?_, ?_, ?_⟩
  · intro other; cases (exhausted.symm.trans other : _)
  · intro other; cases (exhausted.symm.trans other : _)
  · intro data other; cases (exhausted.symm.trans other : _)
  · intro out other; cases (exhausted.symm.trans other : _)

/-- The frozen target policy, read through `target_policy`, observes nothing
at any bound for an exhausted run. -/
theorem target_exhausted_policy (h : Solidity.ExecutionObservation.Exhausted (target p t))
    (n : Nat) : (Observe.target p).observe t n (fun _ => p.2.run t) = Observe.silent none := by
  rw [← target_policy]
  have exhausted : (target p t).result = .error .exhausted := h
  rw [exhausted]
  rfl

/-- The same policy observes nothing for a diverging run. The two runs agree
under the policy and still differ as lossless observations
(`target_exhausted_distinct`). -/
theorem target_diverges_policy (h : Solidity.ExecutionObservation.Diverges (target p t))
    (n : Nat) : (Observe.target p).observe t n (fun _ => p.2.run t) = Observe.silent none := by
  rw [← target_policy]
  have diverges : (target p t).result = .error .diverge := h
  rw [diverges]
  rfl

end Target

end Solidity.Correctness.Lowering.Total.ExecutionObservation.Exhaustion

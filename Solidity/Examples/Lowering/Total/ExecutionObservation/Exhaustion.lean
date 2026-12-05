import Solidity.Correctness.Lowering.Total.ExecutionObservation.Exhaustion
import Solidity.Source.SemanticsExamples
import Solidity.Source.SoundnessExamples
import Solidity.Examples.Termination

/-! Controls for the ordinary and exhaustion correspondence, on actual Source
and intrinsic executions:

* a terminating loop (`uint8 i; while (i < 3) i += 1;`);
* the same loop at a horizon that is exhausted although it later terminates;
* a loop that is exhausted at every horizon, for every execution input;
* an annotated program whose exhausted horizon is followed by a refusal;
* the intrinsic exhaustion halt and an intrinsic diverging loop, which the
  frozen target policy observes alike and the lossless observation separates.

The exhausted horizons of the second and third controls satisfy the same
`ExhaustedAt`; only the whole family tells them apart. -/
namespace Solidity.Examples.Lowering.Total.ExecutionObservation.Exhaustion

open Solidity.Source
open Solidity.Source.SemanticsExamples (E0 G0 F0 s0)
open Solidity.Correctness.Lowering.Total
open Solidity.Correctness.Lowering.Total.ExecutionObservation
open Solidity.Correctness.Lowering.Total.ExecutionObservation.Exhaustion
open LoopExhaustionReference (Program)

/-! ## A terminating loop -/

/-- `uint8 i; while (i < 3) i += 1;` -/
def loopSource : SourceProgram :=
  ⟨E0, [], false, .body, [], [.int IntTy.u8], SoundnessExamples.loopItems⟩

/-- Legacy pipeline, no failure plan, known calldata, empty initial locals. -/
def loopInput : SourceExecution loopSource :=
  ⟨G0 .legacy, F0, 0, none, (.nil, s0), none, true⟩

/-- The loop completes normally at horizon ten. -/
theorem loop_normal : ∃ locals, (loopInput.result 10).1 = .ok (.normal locals) := ⟨_, rfl⟩

/-- Horizon ten observes the complete actual result as ordinary. -/
theorem loop_ordinary :
    OrdinaryAt (Program.ofSource loopSource) loopInput 10 (loopInput.result 10) :=
  (source_ordinary_iff loopInput 10 _).mpr ⟨rfl, fun timeout => by
    obtain ⟨locals, normal⟩ := loop_normal
    cases (normal.symm.trans timeout : _)⟩

/-- Every larger horizon observes that same complete result and state. -/
theorem loop_stable {m : Nat} (more : 10 ≤ m) :
    OrdinaryAt (Program.ofSource loopSource) loopInput m (loopInput.result 10) :=
  loop_ordinary.stable more

/-- The ordinary observation is the actual run. -/
theorem loop_actual :
    actual (Program.ofSource loopSource) loopInput =
      some (LoopExhaustionReference.snapshot
        (LoopExhaustionReference.inject (loopInput.result 10))) :=
  loop_ordinary.actual_eq

/-- The terminating loop is refused at no horizon. -/
theorem loop_never_refused (m : Nat) :
    ¬ RefusedAt (Program.ofSource loopSource) loopInput m :=
  loop_ordinary.never_refused m

/-- From horizon ten the frozen Source policy observes success. -/
theorem loop_policy {m : Nat} (more : 10 ≤ m) :
    (Observe.source loopSource).observe loopInput m loopInput.result =
      Observe.silent (some (.success [])) := by
  rw [ordinary_policy loopInput loop_ordinary more]
  obtain ⟨locals, normal⟩ := loop_normal
  rw [normal]
  rfl

/-! ## A finite-horizon timeout that later terminates -/

/-- Horizon nine of the same loop is exhausted: the actual result is timeout. -/
theorem loop_exhausted : ExhaustedAt (Program.ofSource loopSource) loopInput 9 :=
  (source_exhausted_iff loopInput 9).mp rfl

/-- So is every smaller horizon. -/
theorem loop_exhausted_below {n : Nat} (le : n ≤ 9) :
    ExhaustedAt (Program.ofSource loopSource) loopInput n :=
  loop_exhausted.downward le

/-- The exhausted horizon is not the actual run, is not a refusal, and has no
ordinary observation; the frozen policy observes nothing there. -/
theorem loop_exhausted_observation :
    actual (Program.ofSource loopSource) loopInput ≠
        some (LoopExhaustionReference.snapshot
          (AnnotationInputProposal.execute (Program.ofSource loopSource) loopInput 9)) ∧
      ¬ RefusedAt (Program.ofSource loopSource) loopInput 9 ∧
      (∀ r, ¬ OrdinaryAt (Program.ofSource loopSource) loopInput 9 r) ∧
      (Observe.source loopSource).observe loopInput 9 loopInput.result = Observe.silent none :=
  ⟨exhaustedAt_iff_actual.mp loop_exhausted, loop_exhausted.distinct.1,
    loop_exhausted.distinct.2.1, exhausted_policy loopInput loop_exhausted⟩

/-- Exhaustion at horizon nine is not unresolvedness: the next horizon
completes. Exhaustion of one horizon is never read as nontermination. -/
theorem loop_exhausted_not_unresolved :
    ExhaustedAt (Program.ofSource loopSource) loopInput 9 ∧
      ¬ Unresolved (Program.ofSource loopSource) loopInput :=
  ⟨loop_exhausted, not_unresolved_of_done loop_ordinary.not_exhausted⟩

/-! ## A genuinely nonterminating run -/

/-- `while (true) true;` times out at every horizon, from every state and for
every global, frame, plan and calldata knowledge. -/
theorem spin_statement {E : Env} {R : List STy} {M l u : Bool} (G : Glob E) (F : Fr)
    (nps : Nat) (ph : Option (Ph E)) (plan : FailureExecution.RuntimePlan) (known : Bool) :
    ∀ (n : Nat) (state : Locals E.layout [] × St E),
      ((execS G F n nps ph (R := R) (M := M) (Γ := [])
        (.whileLoop (l := l) (u := u) (.bool true) (.expr (.bool true))) .nil plan known).run
          state).1 = .error .timeout
  | 0, _ => rfl
  | 1, _ => by cases known <;> rfl
  | 2, _ => by cases known <;> rfl
  | n + 3, state => by
    have again := spin_statement (R := R) (M := M) (l := l) (u := u) G F nps ph plan known
      (n + 2) state
    have condition : (EM.sub (Γ := []) (.nil : Locals E.layout [])
        (evalE G F (n + 2) (.bool true) plan known)).run state =
        (.ok (.val (.bool true), .nil), state) := by
      cases known <;> rfl
    have value : (getV (E := E) (Γ := []) (.val (.bool true))).run state =
        (.ok (.bool true), state) := rfl
    have body : (execS G F (n + 2) nps ph (R := R) (M := M) (k := ⟨true, u⟩) (Γ := [])
        (.expr (.bool true)) .nil plan known).run state = (.ok (.normal .nil), state) := by
      cases known <;> rfl
    rw [execS, Hoare.run_bind, condition]
    dsimp only
    rw [Hoare.run_bind, value]
    dsimp only
    rw [Hoare.run_bind, body]
    dsimp only
    rw [Hoare.run_bind]
    exact again

/-- `while (true) true;` -/
def spinSource : SourceProgram :=
  ⟨E0, [], false, .body, [], [],
    .stmt (.whileLoop (.bool true) (.expr (.bool true))) .nil⟩

/-- Every horizon of every execution of the loop is the actual timeout. -/
theorem spin_result (e : SourceExecution spinSource) :
    ∀ n, (e.result n).1 = .error .timeout
  | 0 => rfl
  | n + 1 => by
    rcases e with ⟨G, F, nps, ph, ⟨locals, state⟩, plan, known⟩
    cases locals
    have statement := spin_statement (R := []) (M := false) (l := false) (u := false)
      G F nps ph plan known n (.nil, state)
    change ((execItems G F (n + 1) nps ph spinSource.items .nil plan known).run (.nil, state)).1 = _
    unfold spinSource
    rw [execItems, Hoare.run_bind]
    generalize (execS G F n nps ph (.whileLoop (.bool true) (.expr (.bool true))) Locals.nil
      plan known).run (.nil, state) = outcome at statement ⊢
    rcases outcome with ⟨result, final⟩
    cases statement
    rfl

/-- The whole family is unresolved, with no admission premise. -/
theorem spin_unresolved (e : SourceExecution spinSource) :
    Unresolved (Program.ofSource spinSource) e :=
  fun n => (source_exhausted_iff e n).mp (spin_result e n)

/-- The actual run has no result; every horizon is exhausted, none is
ordinary and none is refused. -/
theorem spin_actual (e : SourceExecution spinSource) :
    actual (Program.ofSource spinSource) e = none ∧
      ∀ n, ExhaustedAt (Program.ofSource spinSource) e n ∧
        (∀ r, ¬ OrdinaryAt (Program.ofSource spinSource) e n r) ∧
        ¬ RefusedAt (Program.ofSource spinSource) e n :=
  ⟨actual_eq_none_iff.mpr (spin_unresolved e), fun n =>
    ⟨spin_unresolved e n, (spin_unresolved e n).distinct.2.1, (spin_unresolved e n).distinct.1⟩⟩

/-- The frozen Source policy observes nothing at any horizon. -/
theorem spin_policy (e : SourceExecution spinSource) (n : Nat) :
    (Observe.source spinSource).observe e n e.result = Observe.silent none :=
  exhausted_policy e (spin_unresolved e n)

/-- The two controls share an exhausted horizon and differ as families: the
same horizon observation cannot be read as either termination or its absence. -/
theorem exhaustion_undetermined :
    (ExhaustedAt (Program.ofSource loopSource) loopInput 9 ∧
      ¬ Unresolved (Program.ofSource loopSource) loopInput) ∧
    ∀ e : SourceExecution spinSource,
      ExhaustedAt (Program.ofSource spinSource) e 9 ∧ Unresolved (Program.ofSource spinSource) e :=
  ⟨loop_exhausted_not_unresolved, fun e => ⟨spin_unresolved e 9, spin_unresolved e⟩⟩

/-! ## Exhaustion followed by refusal -/

/-- `assume(false);` before the terminating loop. -/
def refusedProgram : Program := (Program.ofSource loopSource).assume "stop" (.bool false)

/-- Horizon zero is exhausted; horizon two is the actual refusal. The two
observations are distinct, and the run is neither ordinary nor unresolved. -/
theorem refused_control :
    ExhaustedAt refusedProgram loopInput 0 ∧ RefusedAt refusedProgram loopInput 2 ∧
      ¬ ExhaustedAt refusedProgram loopInput 2 ∧ ¬ Unresolved refusedProgram loopInput ∧
      ∀ n r, ¬ OrdinaryAt refusedProgram loopInput n r := by
  have refused : RefusedAt refusedProgram loopInput 2 := ⟨_, rfl⟩
  exact ⟨rfl, refused, refused.not_exhausted, not_unresolved_of_done refused.not_exhausted,
    fun n r ordinary => ordinary.never_refused 2 refused⟩

/-- The refusal, not a timeout, is the actual run. -/
theorem refused_actual :
    ∃ refusal state, actual refusedProgram loopInput = some (.error (.inr refusal), state) :=
  RefusedAt.actual_refusal refused_control.2.1

/-! ## The intrinsic run -/

/-- The intrinsic `assumeFalse` run is exhausted at every bound. It is not
divergence, revert or panic, and the frozen target policy observes nothing.
This halt is the intrinsic counterpart of a refusal, not of a Source horizon
timeout. -/
theorem target_control {C : Contract} {Γ : Ctx} (t : State C Γ) :
    let p : Blk C Γ := ⟨Γ, .cons .assumeFalse .nil⟩
    Solidity.ExecutionObservation.Exhausted (target p t) ∧
      ¬ Solidity.ExecutionObservation.Diverges (target p t) ∧
      (target p t).result ≠ .error .revert ∧ (target p t).result ≠ .error .panic ∧
      ∀ n, (Observe.target p).observe t n (fun _ => p.2.run t) = Observe.silent none := by
  intro p
  have exhausted : Solidity.ExecutionObservation.Exhausted (target p t) := rfl
  have distinct := target_exhausted_distinct p t exhausted
  exact ⟨exhausted, distinct.1, distinct.2.1, distinct.2.2.1,
    target_exhausted_policy p t exhausted⟩

open Solidity.Examples.Termination (Flags FlagCtx) in
/-- The intrinsic `while (true) { }` diverges and is not exhausted; the frozen
target policy observes nothing at any bound, exactly as for `target_control`. -/
theorem target_diverging_control (t : State Flags FlagCtx) :
    let p : Blk Flags FlagCtx :=
      ⟨FlagCtx, .cons (.loop .auto (.simple (.bool true)) (.nil : Prog Flags FlagCtx FlagCtx)) .nil⟩
    Solidity.ExecutionObservation.Diverges (target p t) ∧
      ¬ Solidity.ExecutionObservation.Exhausted (target p t) ∧
      ∀ n, (Observe.target p).observe t n (fun _ => p.2.run t) = Observe.silent none := by
  intro p
  have diverges : Solidity.ExecutionObservation.Diverges (target p t) := by
    have loop := Solidity.Examples.Termination.scoped_spin_diverges t
    show Prog.run t (.cons (.loop .auto (.simple (.bool true))
      (.nil : Prog Flags FlagCtx FlagCtx)) (.nil : Prog Flags FlagCtx FlagCtx)) = .error .diverge
    show TRun.seq (Stmt.runR (.loop .auto (.simple (.bool true))
      (.nil : Prog Flags FlagCtx FlagCtx))) (Prog.runR (.nil : Prog Flags FlagCtx FlagCtx)) t = _
    simp only [TRun.seq, Stmt.run] at loop ⊢
    rw [loop]
  exact ⟨diverges, fun exhausted =>
    Solidity.ExecutionObservation.exhausted_not_diverges exhausted diverges,
    target_diverges_policy p t diverges⟩

end Solidity.Examples.Lowering.Total.ExecutionObservation.Exhaustion

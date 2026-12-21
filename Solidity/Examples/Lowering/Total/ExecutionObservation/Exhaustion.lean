import Solidity.Semantics.ExecutionObservation
import Solidity.Correctness.Lowering.Total.Boundary
import Solidity.Correctness.Lowering.Total.LoopExhaustionReference
import Solidity.Source.SoundnessExamples
import Solidity.Examples.Termination

/-! Controls for the ordinary and exhaustion correspondence on actual runs: a
terminating loop, the same loop at an exhausted horizon that later terminates,
a loop exhausted at every horizon for every execution input, an exhausted
horizon followed by refusal, and the intrinsic exhausted and diverging runs.
The exhausted horizons of the second and third control satisfy the same
`ExhaustedAt`; only the whole family tells them apart. -/
namespace Solidity.Examples.Lowering.Total.ExecutionObservation.Exhaustion

open Solidity.Source Solidity.Correctness.Lowering.Total
open Solidity.Source.SemanticsExamples (E0 G0 F0 s0)
open ExecutionObservation ExecutionObservation.Exhaustion
open LoopExhaustionReference (Program snapshot inject)

/-- `uint8 i; while (i < 3) i += 1;` -/
def loopSource : SourceProgram :=
  ⟨E0, [], false, .body, [], [.int IntTy.u8], SoundnessExamples.loopItems⟩

/-- The loop, unannotated. -/
abbrev loopProgram : Program := .ofSource loopSource

/-- Legacy pipeline, no failure plan, known calldata, empty initial locals. -/
def loopInput : SourceExecution loopSource := ⟨G0 .legacy, F0, 0, none, (.nil, s0), none, true⟩

/-- Terminating loop: horizon ten observes the complete normal result of
`uint8 i; while (i < 3) i += 1;` as ordinary. -/
theorem loop_ordinary :
    OrdinaryAt loopProgram loopInput 10 (loopInput.result 10) ∧
      ∃ locals, (loopInput.result 10).1 = .ok (.normal locals) :=
  have normal : ∃ locals, (loopInput.result 10).1 = .ok (.normal locals) := ⟨_, rfl⟩
  ⟨(source_ordinary_iff loopInput 10 _).mpr ⟨rfl, fun timeout => by
    obtain ⟨_, h⟩ := normal
    cases (h.symm.trans timeout : _)⟩, normal⟩

/-- Every larger horizon of the loop observes that same result: the actual run
and only ordinary observation, never refused; the frozen policy observes success. -/
theorem loop_stable {m : Nat} (more : 10 ≤ m) :
    OrdinaryAt loopProgram loopInput m (loopInput.result 10) ∧
      actual loopProgram loopInput = some (snapshot (inject (loopInput.result 10))) ∧
      (∀ k r, OrdinaryAt loopProgram loopInput k r → r = loopInput.result 10) ∧
      (∀ k, ¬ RefusedAt loopProgram loopInput k) ∧
      (Observe.source loopSource).observe loopInput m loopInput.result =
        Observe.silent (some (.success [])) := by
  obtain ⟨ordinary, locals, normal⟩ := loop_ordinary
  refine ⟨ordinary.stable more, ordinary.actual_eq, fun k r h => h.unique ordinary,
    ordinary.never_refused, ?_⟩
  rw [ordinary_policy loopInput ordinary more, normal]
  rfl

/-- Finite-horizon timeout that later terminates: the loop is exhausted up to
horizon nine, which is not the actual run, a refusal or ordinary; the policy
observes nothing, and all large horizons observe the actual run. -/
theorem loop_exhausted :
    (∀ n, n ≤ 9 → ExhaustedAt loopProgram loopInput n) ∧ ¬ Unresolved loopProgram loopInput ∧
      actual loopProgram loopInput ≠ some (snapshot (AnnotationInputProposal.execute loopProgram loopInput 9)) ∧
      ¬ RefusedAt loopProgram loopInput 9 ∧ (∀ r, ¬ OrdinaryAt loopProgram loopInput 9 r) ∧
      (Observe.source loopSource).observe loopInput 9 loopInput.result = Observe.silent none ∧
      ∃ N, ∀ n, N ≤ n → ¬ ExhaustedAt loopProgram loopInput n ∧
        snapshot (AnnotationInputProposal.execute loopProgram loopInput n) = snapshot (inject (loopInput.result 10)) := by
  have timeout : ExhaustedAt loopProgram loopInput 9 := (source_exhausted_iff loopInput 9).mp rfl
  exact ⟨(exhaustedAt_iff_prefix).mp timeout, not_unresolved_of_done loop_ordinary.1.not_exhausted,
    (exhaustedAt_iff_actual).mp timeout, timeout.distinct.1, timeout.distinct.2.1,
    exhausted_policy loopInput timeout, (actual_eq_some_iff).mp loop_ordinary.1.actual_eq⟩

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
    have value : (getV (E := E) (Γ := []) (.val (.bool true))).run state = (.ok (.bool true), state) := rfl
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
  ⟨E0, [], false, .body, [], [], .stmt (.whileLoop (.bool true) (.expr (.bool true))) .nil⟩

/-- Every horizon of every execution of `while (true) true;` is the timeout. -/
theorem spin_result (e : SourceExecution spinSource) : ∀ n, (e.result n).1 = .error .timeout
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

/-- Genuinely nonterminating run: `while (true) true;` is unresolved for every
execution input, with no actual result; every horizon is exhausted (as horizon
nine of `loop_exhausted` is), none ordinary or refused; the policy observes nothing. -/
theorem spin_unresolved (e : SourceExecution spinSource) :
    Unresolved (.ofSource spinSource) e ∧ actual (.ofSource spinSource) e = none ∧
      ∀ n, ExhaustedAt (.ofSource spinSource) e n ∧
        (∀ r, ¬ OrdinaryAt (.ofSource spinSource) e n r) ∧
        ¬ RefusedAt (.ofSource spinSource) e n ∧
        (Observe.source spinSource).observe e n e.result = Observe.silent none :=
  have all : Unresolved (.ofSource spinSource) e := (source_unresolved_iff e).mp (spin_result e)
  ⟨all, (actual_eq_none_iff).mpr all, fun n =>
    ⟨all n, (all n).distinct.2.1, (all n).distinct.1, exhausted_policy e (all n)⟩⟩

/-- `assume(false);` before the terminating loop. -/
def refusedProgram : Program := loopProgram.assume "stop" (.bool false)

/-- Exhaustion followed by refusal: horizon zero of `assume(false); …` is
exhausted and horizon two is the refusal, which is the actual run. Every
horizon is one or the other; none is ordinary and the run is not unresolved. -/
theorem refused_control :
    ExhaustedAt refusedProgram loopInput 0 ∧ RefusedAt refusedProgram loopInput 2 ∧
      ¬ ExhaustedAt refusedProgram loopInput 2 ∧ ¬ Unresolved refusedProgram loopInput ∧
      (∀ n, ExhaustedAt refusedProgram loopInput n ∨ RefusedAt refusedProgram loopInput n) ∧
      ∃ refusal state, actual refusedProgram loopInput = some (.error (.inr refusal), state) := by
  have refused : RefusedAt refusedProgram loopInput 2 := ⟨_, rfl⟩
  exact ⟨rfl, refused, refused.not_exhausted, not_unresolved_of_done refused.not_exhausted,
    fun n => (classify _ _ n).resolve_left fun ⟨_, ordinary⟩ => ordinary.never_refused 2 refused,
    refused.actual_refusal⟩

open Solidity.Examples.Termination (Flags FlagCtx) in
/-- Intrinsic runs: `assume(false);` is exhausted, not divergence, revert or
panic; `while (true) { }` diverges and is not exhausted. The frozen target
policy observes nothing for either at any bound. -/
theorem target_controls (t : State Flags FlagCtx) :
    let stop : Blk Flags FlagCtx := ⟨FlagCtx, .cons .assumeFalse .nil⟩
    let spin : Blk Flags FlagCtx :=
      ⟨FlagCtx, .cons (.loop .auto (.simple (.bool true)) (.nil : Prog Flags FlagCtx FlagCtx)) .nil⟩
    Solidity.ExecutionObservation.Exhausted (target stop t) ∧
      ¬ Solidity.ExecutionObservation.Diverges (target stop t) ∧
      (target stop t).result ≠ .error .revert ∧ (target stop t).result ≠ .error .panic ∧
      Solidity.ExecutionObservation.Diverges (target spin t) ∧
      ¬ Solidity.ExecutionObservation.Exhausted (target spin t) ∧
      ∀ n, (Observe.target stop).observe t n (fun _ => stop.2.run t) = Observe.silent none ∧
        (Observe.target spin).observe t n (fun _ => spin.2.run t) = Observe.silent none := by
  intro stop spin
  have exhausted : Solidity.ExecutionObservation.Exhausted (target stop t) := rfl
  have diverges : Solidity.ExecutionObservation.Diverges (target spin t) := by
    have loop := Solidity.Examples.Termination.scoped_spin_diverges t
    show TRun.seq (Stmt.runR (.loop .auto (.simple (.bool true))
      (.nil : Prog Flags FlagCtx FlagCtx))) (Prog.runR (.nil : Prog Flags FlagCtx FlagCtx)) t = _
    simp only [TRun.seq, Stmt.run] at loop ⊢
    rw [loop]
  have distinct := target_exhausted_distinct stop t exhausted
  exact ⟨exhausted, distinct.1, distinct.2.1, distinct.2.2.1, diverges,
    fun h => Solidity.ExecutionObservation.exhausted_not_diverges h diverges,
    fun n => ⟨target_exhausted_policy stop t exhausted n, target_diverges_policy spin t diverges n⟩⟩

end Solidity.Examples.Lowering.Total.ExecutionObservation.Exhaustion

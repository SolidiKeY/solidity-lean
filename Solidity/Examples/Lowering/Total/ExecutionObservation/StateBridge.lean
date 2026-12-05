import Solidity.Correctness.Lowering.Total.ExecutionObservation.StateBridge
import Solidity.Examples.Lowering.Total.ExecutionObservation

/-! Controls for the complete terminal-state and ordered-event bridge. Each
runs an actual Source program and an actual intrinsic program from related
entry states under one concrete state relation (agreement of the storage
variable `x`), and reads the correspondence, the committed state and the
ordered events off the bridge theorems. -/
namespace Solidity.Examples.Lowering.Total.ExecutionObservation.StateBridge

open Solidity.Source (panicData)
open Solidity.Source.SemanticsExamples
open Solidity.Correctness.Lowering.Total
open Solidity.Correctness.Lowering.Total.ExecutionObservation
open Solidity.Correctness.Lowering.Total.ExecutionObservation.StateBridge

/-- The intrinsic contract: one storage word `x`. -/
def xContract : Contract := { vars := [("x", .prim .uint)] }

/-- The intrinsic storage word `x`, read by the actual evaluator. -/
def targetX {Γ : Ctx} (t : State xContract Γ) : Option Int :=
  match (Val.read (.root "x" rfl) : Val xContract Γ .uint).evalT t with
  | .ok value => some value.1
  | .error _ => none

/-- One concrete relation for every control: the Source and intrinsic storage
word `x` agree. Locals are unconstrained; no result or event is inspected. -/
def storageRel : Simulation.StateRelation EB xContract where
  val := fun _ _ _ _ _ => True
  glob := fun _ _ source target => readX source = targetX target

/-- `x = k;` in the intrinsic model. -/
def writeX (k : Int) (h : PrimTy.uint.inRange k = true := by decide) : Stmt xContract [] [] :=
  .assign (.root "x" rfl) (.val (.simple (.lit k h)))

/-- The intrinsic entry state with `x = 3`, produced by an actual write. -/
def entry : State xContract [] :=
  match (Prog.cons (writeX 3) .nil).run (State.init xContract) with
  | .ok out => out.st.glob
  | .error _ => State.init xContract

/-- Entry states are related: both hold `x = 3`. -/
theorem entry_related (G : Source.Glob EB) (F : Source.Fr) : storageRel.glob G F sB entry := by
  change readX sB = targetX entry
  rfl

/-! ### A successful storage write -/

/-- Source `x = 1;` from `x = 3`, in an ordinary (non-static) frame. -/
def writeSource : SourceProgram := ⟨EB, [], false, .body, [], [], .stmt (setX (lit 1)) .nil⟩

def writeInput : SourceExecution writeSource :=
  ⟨GB answerOnly, FC, 0, none, (.nil, sB), none, true⟩

def writeTarget : Prog xContract [] [] := .cons (writeX 1) .nil

/-- The actual Source write completes normally with `x = 1`. -/
theorem write_result :
    writeInput.result 12 = (.ok (.normal .nil), (writeInput.result 12).2) ∧
    readX (writeInput.result 12).2.2 = some 1 := ⟨rfl, rfl⟩

/-- **Successful storage write.** The actual pair corresponds: both complete,
and the complete final globals are related (both hold the written `x = 1`). -/
theorem write_corresponds (m m' : Lowering.V07.ContextMap [] []) (emb : Thin [] []) :
    Corresponds (s := writeSource) storageRel m m' emb writeInput.glob writeInput.frame
      (.ordinary (writeInput.result 12)) (writeTarget.run entry) := by
  rw [write_result.1]
  exact (corresponds_normal_iff _ _ _).mpr ⟨_, rfl, (by intro τ i; cases i), (by rfl)⟩

/-- The same pair matches at the lossless observations and through a true
annotation one horizon later; both are the correspondence, not a weaker one. -/
theorem write_matches (spec : AnnotationInputProposal.Specification)
    (m m' : Lowering.V07.ContextMap [] []) (emb : Thin [] []) :
    Matches (s := writeSource) storageRel m m' emb writeInput.glob writeInput.frame
      (source writeInput 12) (target ⟨[], writeTarget⟩ entry) ∧
    AnnotationInputProposal.Matches spec
      ((LoopExhaustionReference.Program.ofSource writeSource).assume "entry" (.bool true))
      storageRel m m' emb writeInput 13 (writeTarget.run entry) :=
  ⟨(matches_run_iff ⟨[], writeTarget⟩ writeInput entry 12 m m' emb).mpr (write_corresponds m m' emb),
    (true_legacy_corresponds_iff spec writeSource "entry" writeInput 12 storageRel m m' emb _).mpr
      (write_corresponds m m' emb)⟩

/-- The committed states are the written ones on both sides, and related. -/
theorem write_committed (m m' : Lowering.V07.ContextMap [] []) (emb : Thin [] []) :
    readX (sourceCommitted (s := writeSource) sB (.ordinary (writeInput.result 12))) = some 1 ∧
    targetX (targetCommitted entry (writeTarget.run entry)) = some 1 ∧
    storageRel.glob writeInput.glob writeInput.frame
      (sourceCommitted (s := writeSource) sB (.ordinary (writeInput.result 12)))
      (targetCommitted entry (writeTarget.run entry)) :=
  ⟨rfl, rfl, (write_corresponds m m' emb).committed (entry_related _ _)⟩

/-- A successful write does not correspond to a reverting, panicking,
diverging or exhausted target. -/
theorem write_not_failure (m m' : Lowering.V07.ContextMap [] []) (emb : Thin [] []) (halt : THalt) :
    ¬ Corresponds (s := writeSource) (H := entry.H) (Δ := []) storageRel m m' emb
      writeInput.glob writeInput.frame (.ordinary (writeInput.result 12)) (.error halt) := by
  rw [write_result.1, corresponds_normal_iff]
  rintro ⟨out, impossible, _⟩
  cases impossible

/-! ### A revert with rollback -/

/-- Source `x = 1; revert();` from `x = 3`. -/
def revertSource : SourceProgram :=
  ⟨EB, [], false, .body, [], [],
    .stmt (setX (lit 1)) (.stmt (.expr (.builtin .revert .nil rfl)) .nil)⟩

def revertInput : SourceExecution revertSource :=
  ⟨GB answerOnly, FC, 0, none, (.nil, sB), none, true⟩

def revertTarget : Prog xContract [] [] := .cons (writeX 1) (.cons .revert .nil)

/-- The actual Source run reverts without data; its retained failure state
still shows the write (`x = 1`), which is why the commit must roll back. -/
theorem revert_result :
    revertInput.result 14 = (.error (.revert []), (revertInput.result 14).2) ∧
    readX (revertInput.result 14).2.2 = some 1 := ⟨rfl, rfl⟩

/-- The intrinsic run reverts, with no post-state. -/
theorem revert_target : revertTarget.run entry = .error .revert := rfl

/-- **Revert with rollback.** The pair corresponds on the revert and its
(empty) data; both commit the entry state `x = 3`, not the written `x = 1`,
and the committed states are related. -/
theorem revert_corresponds (m m' : Lowering.V07.ContextMap [] []) (emb : Thin [] []) :
    Corresponds (s := revertSource) storageRel m m' emb revertInput.glob revertInput.frame
      (.ordinary (revertInput.result 14)) (revertTarget.run entry) ∧
    readX (sourceCommitted (s := revertSource) sB (.ordinary (revertInput.result 14))) = some 3 ∧
    targetX (targetCommitted entry (revertTarget.run entry)) = some 3 ∧
    storageRel.glob revertInput.glob revertInput.frame
      (sourceCommitted (s := revertSource) sB (.ordinary (revertInput.result 14)))
      (targetCommitted entry (revertTarget.run entry)) := by
  have corresponds : Corresponds (s := revertSource) storageRel m m' emb revertInput.glob
      revertInput.frame (.ordinary (revertInput.result 14)) (revertTarget.run entry) := by
    rw [revert_result.1, revert_target]
    exact .revert [] _
  exact ⟨corresponds, rfl, rfl, corresponds.committed (entry_related _ _)⟩

/-- The Source evaluator's own rollback to the entry mark turns the retained
failure state back into the committed storage `x = 3`. -/
theorem revert_rollback :
    readX ((Source.rollbackTo (E := EB) (Γ := [])
      (sB.ex.journal.length, sB.logs.length, sB.heap)).run (revertInput.result 14).2).2.2 =
      readX (sourceCommitted (s := revertSource) sB (.ordinary (revertInput.result 14))) := rfl

/-- The reverting Source run does not correspond to the successful write, and a
data-free revert is not a panic. -/
theorem revert_not_success (m m' : Lowering.V07.ContextMap [] []) (emb : Thin [] []) :
    ¬ Corresponds (s := revertSource) storageRel m m' emb revertInput.glob revertInput.frame
      (.ordinary (revertInput.result 14)) (writeTarget.run entry) ∧
    ¬ Corresponds (s := revertSource) (H := entry.H) (Δ := []) storageRel m m' emb
      revertInput.glob revertInput.frame (.ordinary (revertInput.result 14)) (.error .panic) := by
  rw [revert_result.1]
  constructor
  · rw [corresponds_source_revert_iff]
    rintro (impossible | ⟨impossible, _⟩) <;> cases impossible
  · rw [corresponds_source_revert_iff]
    rintro (impossible | ⟨_, code, impossible⟩)
    · cases impossible
    · have length := congrArg List.length impossible
      rw [Source.panicData_length] at length
      cases length

/-! ### A panic code -/

/-- Source `assert(false);`. -/
def panicSource : SourceProgram :=
  ⟨EB, [], false, .body, [], [],
    .stmt (.expr (.builtin .assert (.cons (.bool false) .nil) rfl)) .nil⟩

def panicInput : SourceExecution panicSource :=
  ⟨GB answerOnly, FC, 0, none, (.nil, sB), none, true⟩

def panicTarget : Prog xContract [] [] := .cons (.assert (.simple (.bool false))) .nil

/-- The actual Source run reverts with the encoding of the assertion code. -/
theorem panic_result :
    panicInput.result 12 = (.error (.revert (panicData .assert)), (panicInput.result 12).2) := rfl

theorem panic_target : panicTarget.run entry = .error .panic := rfl

/-- **Panic with code.** The pair corresponds on the panic; the intrinsic halt
has no code, and the only code the Source result encodes is the assertion code
`0x01`; both sides commit the related entry state. -/
theorem panic_corresponds (m m' : Lowering.V07.ContextMap [] []) (emb : Thin [] []) :
    Corresponds (s := panicSource) storageRel m m' emb panicInput.glob panicInput.frame
      (.ordinary (panicInput.result 12)) (panicTarget.run entry) ∧
    (∀ code state, View.ordinary (panicInput.result 12) =
        .ordinary (.error (.revert (panicData code)), state) → code = .assert ∧ code.code = 1) ∧
    storageRel.glob panicInput.glob panicInput.frame
      (sourceCommitted (s := panicSource) sB (.ordinary (panicInput.result 12)))
      (targetCommitted entry (panicTarget.run entry)) := by
  have corresponds : Corresponds (s := panicSource) storageRel m m' emb panicInput.glob
      panicInput.frame (.ordinary (panicInput.result 12)) (panicTarget.run entry) := by
    rw [panic_result, panic_target]
    exact .panic .assert _
  refine ⟨corresponds, ?_, corresponds.committed (entry_related _ _)⟩
  intro code state same
  rw [panic_result] at same
  have data : panicData .assert = panicData code := by
    injection same with same
    injection same with same
    injection same with same
    injection same
  have codes := congrArg (fun bytes => Source.beValue (bytes.drop 4)) data
  simp only [Source.panicData_code] at codes
  have := Source.PanicCode.code_injective codes
  subst this
  exact ⟨rfl, rfl⟩

/-- The panic is not a data-free revert, and a panicking target is matched by
no successful or timed-out Source view. -/
theorem panic_not_revert (m m' : Lowering.V07.ContextMap [] []) (emb : Thin [] []) :
    ¬ Corresponds (s := panicSource) storageRel m m' emb panicInput.glob panicInput.frame
      (.ordinary (panicInput.result 12)) (revertTarget.run entry) := by
  rw [panic_result, revert_target, corresponds_revert_iff]
  rintro ⟨state, impossible⟩
  injection impossible with impossible
  injection impossible with impossible
  injection impossible with impossible
  injection impossible with impossible
  have length := congrArg List.length impossible
  rw [Source.panicData_length] at length
  cases length

/-- Inherited from the frozen `Final`, not added here: the same Source panic
also corresponds to a target reverting with exactly the panic bytes as data. -/
theorem panic_as_data (m m' : Lowering.V07.ContextMap [] []) (emb : Thin [] []) :
    Corresponds (s := panicSource) (H := entry.H) (Δ := []) storageRel m m' emb panicInput.glob
      panicInput.frame (.ordinary (panicInput.result 12))
      (.error (.revertWith (panicData .assert))) := by
  rw [panic_result]
  exact .revert (panicData .assert) _

/-! ### Ordered events: multi-event success -/

/-- The intrinsic counterpart of the eventful call: it completes unchanged. -/
def idleTarget : Prog xContract [] [] := .nil

/-- **Multi-event success.** The actual eventful call corresponds to the
completing target with related final storage, and retains both events in order. -/
theorem event_corresponds (m m' : Lowering.V07.ContextMap [.address false] [])
    (emb : Thin [] []) :
    Corresponds (s := eventSource) storageRel m m' emb eventInput.glob eventInput.frame
      (.ordinary (eventInput.result 20)) (idleTarget.run entry) ∧
    (View.ordinary (eventInput.result 20) : View EB [.address false] [.address false]).events =
      [.call ext (word 0) (selOf "ping()") false, .answer (.success []) none] := by
  refine ⟨?_, event_run_control.2⟩
  have shape : eventInput.result 20 =
      (.ok (.normal eventInput.initial.1), (eventInput.result 20).2) := rfl
  rw [shape]
  exact (corresponds_normal_iff _ _ _).mpr ⟨_, rfl, (by intro τ i; exact True.intro), (by rfl)⟩

/-- Through a true annotation the match holds at every horizon from 21 on with
exactly the two ordered events, and every smaller horizon shows a prefix. -/
theorem event_matches_stable (spec : AnnotationInputProposal.Specification)
    (m m' : Lowering.V07.ContextMap [.address false] []) (emb : Thin [] []) :
    let a := (LoopExhaustionReference.Program.ofSource eventSource).assume "entry" (.bool true)
    (∀ k, 21 ≤ k →
      AnnotationInputProposal.Matches spec a storageRel m m' emb eventInput k (idleTarget.run entry) ∧
      (AnnotationInputProposal.execute a eventInput k).2.2.events =
        [.call ext (word 0) (selOf "ping()") false, .answer (.success []) none]) ∧
    (∀ k, k ≤ 21 → (AnnotationInputProposal.execute a eventInput k).2.2.events <+:
      [.call ext (word 0) (selOf "ping()") false, .answer (.success []) none]) := by
  intro a
  have events : (AnnotationInputProposal.execute a eventInput 21).2.2.events =
      [.call ext (word 0) (selOf "ping()") false, .answer (.success []) none] := by
    rw [show (21 : Nat) = 20 + 1 from rfl, AnnotationInputProposal.true_legacy_result]
    exact event_run_control.2
  have matched := (true_legacy_corresponds_iff spec eventSource "entry" eventInput 20 storageRel
    m m' emb _).mpr (event_corresponds m m' emb).1
  have stable := annotated_matches_stable spec a storageRel m m' emb eventInput 21 _ matched
    (by intro impossible; cases impossible)
  refine ⟨fun k le => ⟨(stable.1 k le).1, (stable.1 k le).2.trans events⟩, fun k le => ?_⟩
  rw [← events]
  exact stable.2 k le

/-! ### An event before rollback -/

/-- Source `I(target).ping(); revert();`. -/
def eventRevertSource : SourceProgram :=
  ⟨EB, [], false, .body, [.address false], [.address false],
    .stmt (.expr (.extCall (.convExplicit (τ := .contract ⟨none, "I"⟩) (.local .here) (by decide))
      dPing dPing_sig (lit 0) .nil)) (.stmt (.expr (.builtin .revert .nil rfl)) .nil)⟩

def eventRevertInput : SourceExecution eventRevertSource :=
  ⟨GB answerOnly, FC, 0, none, (.cons (.address ext) .nil, sB), none, true⟩

def revertOnly : Prog xContract [] [] := .cons .revert .nil

/-- **An event before rollback.** The pair corresponds on the revert; the
ordered call and answer made before the failure stay in the observed trace,
while the committed states are the related entry states. -/
theorem event_revert_corresponds (m m' : Lowering.V07.ContextMap [.address false] [])
    (emb : Thin [] []) :
    Corresponds (s := eventRevertSource) storageRel m m' emb eventRevertInput.glob
      eventRevertInput.frame (.ordinary (eventRevertInput.result 22)) (revertOnly.run entry) ∧
    (View.ordinary (eventRevertInput.result 22) :
        View EB [.address false] [.address false]).events =
      [.call ext (word 0) (selOf "ping()") false, .answer (.success []) none] ∧
    sourceCommitted (s := eventRevertSource) sB (.ordinary (eventRevertInput.result 22)) = sB ∧
    targetCommitted entry (revertOnly.run entry) = entry.glob := by
  have shape : eventRevertInput.result 22 =
      (.error (.revert []), (eventRevertInput.result 22).2) := rfl
  refine ⟨?_, rfl, rfl, rfl⟩
  rw [shape]
  exact .revert [] _

/-! ### An event before refusal, and smaller-horizon timeouts -/

def refusingTarget : Prog xContract [] [] := .cons .assumeFalse .nil

/-- **An event before refusal.** The actual annotated refusal matches target
exhaustion from horizon 22 on, always with the two ordered events made before
the refusal; smaller horizons show prefixes of that trace. -/
theorem event_refusal_matches (spec : AnnotationInputProposal.Specification)
    (m m' : Lowering.V07.ContextMap [.address false] []) (emb : Thin [] []) :
    (∀ k, 22 ≤ k →
      AnnotationInputProposal.Matches spec eventThenRefusal storageRel m m' emb eventInput k
        (refusingTarget.run entry) ∧
      (AnnotationInputProposal.execute eventThenRefusal eventInput k).2.2.events =
        [.call ext (word 0) (selOf "ping()") false, .answer (.success []) none]) ∧
    (∀ k, k ≤ 22 → (AnnotationInputProposal.execute eventThenRefusal eventInput k).2.2.events <+:
      [.call ext (word 0) (selOf "ping()") false, .answer (.success []) none]) := by
  have control := event_refusal_prefix_control 22 (Nat.le_refl 22)
  have matched : AnnotationInputProposal.Matches spec eventThenRefusal storageRel m m' emb
      eventInput 22 (refusingTarget.run entry) :=
    (annotated_matches_iff spec eventThenRefusal storageRel m m' emb eventInput 22 _).mpr
      ((corresponds_exhausted_iff _).mpr ((View.ofSegment_refused_iff _).mpr control.1))
  have stable := annotated_matches_stable spec eventThenRefusal storageRel m m' emb eventInput 22 _
    matched (by intro impossible; cases impossible)
  refine ⟨fun k le => ⟨(stable.1 k le).1, (stable.1 k le).2.trans control.2.1⟩, fun k le => ?_⟩
  rw [← control.2.1]
  exact stable.2 k le

/-- **Smaller-horizon timeout.** At horizon 0 the same annotated input is a
finite timeout: it corresponds to a diverging target only, so neither the
exhausted target it matches later nor any ordinary result is inferred. -/
theorem event_refusal_zero (spec : AnnotationInputProposal.Specification)
    (m m' : Lowering.V07.ContextMap [.address false] []) (emb : Thin [] [])
    (tgt : TRes (Out xContract entry.H [])) :
    (View.ofSegment (AnnotationInputProposal.execute eventThenRefusal eventInput 0)).TimedOut ∧
    (AnnotationInputProposal.Matches spec eventThenRefusal storageRel m m' emb eventInput 0 tgt ↔
      tgt = .error .diverge) ∧
    ¬ AnnotationInputProposal.Matches spec eventThenRefusal storageRel m m' emb eventInput 0
      (refusingTarget.run entry) := by
  have view : View.ofSegment (AnnotationInputProposal.execute eventThenRefusal eventInput 0) =
      .ordinary (.error .timeout, (.nil, eventInput.initial.2)) := rfl
  have iff : AnnotationInputProposal.Matches spec eventThenRefusal storageRel m m' emb
      eventInput 0 tgt ↔ tgt = .error .diverge := by
    rw [annotated_matches_iff, view]
    exact corresponds_source_timeout_iff _ _
  refine ⟨(by rw [view]; rfl), iff, ?_⟩
  intro matched
  exact event_refusal_zero_timeout.2 matched

/-- The eventful success at horizon 0 is likewise only a finite timeout: it
does not correspond to the completing target that horizon 20 corresponds to. -/
theorem event_zero_timeout (m m' : Lowering.V07.ContextMap [.address false] [])
    (emb : Thin [] []) :
    ¬ Corresponds (s := eventSource) storageRel m m' emb eventInput.glob eventInput.frame
      (.ordinary (eventInput.result 0)) (idleTarget.run entry) ∧
    (View.ordinary (eventInput.result 0) : View EB [.address false] [.address false]).events <+:
      (View.ordinary (eventInput.result 20) : View EB [.address false] [.address false]).events := by
  have shape : eventInput.result 0 = (.error .timeout, (.nil, eventInput.initial.2)) := rfl
  constructor
  · rw [shape, corresponds_source_timeout_iff]
    intro impossible
    cases impossible
  · rw [shape]
    exact List.nil_prefix

/-! ### The closed recursive family, under `hEv` -/

open Source.AssumptionV2 in
/-- Given `hEv` for the legacy program of the eventful call, its actual
recursive root corresponds to the completing target at every horizon from 20
on with the same complete result and both ordered events, and every smaller
horizon shows a prefix of them. `hEv` is assumed, not proved, here. -/
theorem event_recursive_control
    (hEv : EventPrefixMonotone eventInput.glob (Program.legacy eventInput.glob.prog) eventInput.plan)
    (m m' : Lowering.V07.ContextMap [.address false] []) (emb : Thin [] [])
    (path bodyPath modsPath : List Nat) (calls : List Source.Decl) :
    let root : Traversal.Invocation EB [] (Source.Out EB.layout [.address false] [.address false]) :=
      .items eventInput.frame eventInput.calldataKnown path calls eventInput.nps
        (eventInput.placeholder.map (fun p => Continuation.ofSource p bodyPath modsPath calls))
        (.legacy eventSource.items) eventInput.initial.1
    let run := fun k => (root.run eventInput.glob (Program.legacy eventInput.glob.prog)
      eventInput.plan k).run (.nil, eventInput.initial.2)
    (∀ k, 20 ≤ k →
      Corresponds (s := eventSource) storageRel m m' emb eventInput.glob eventInput.frame
        (View.ofRecursive (run k)) (idleTarget.run entry) ∧
      (run k).2.2.events =
        [.call ext (word 0) (selOf "ping()") false, .answer (.success []) none]) ∧
    (∀ k, k ≤ 20 → (run k).2.2.events <+:
      [.call ext (word 0) (selOf "ping()") false, .answer (.success []) none]) := by
  intro root run
  have view := recursive_legacy_view (s := eventSource) eventInput 20 path bodyPath modsPath calls
  have state : (run 20).2 = (eventInput.result 20).2 := by
    have := View.ofRecursive_state (run 20)
    rw [show View.ofRecursive (run 20) = .ordinary (eventInput.result 20) from view] at this
    exact this.symm
  have events : (run 20).2.2.events =
      [.call ext (word 0) (selOf "ping()") false, .answer (.success []) none] := by
    rw [state]
    exact event_run_control.2
  have corresponds : Corresponds (s := eventSource) storageRel m m' emb eventInput.glob
      eventInput.frame (View.ofRecursive (run 20)) (idleTarget.run entry) := by
    rw [show View.ofRecursive (run 20) = .ordinary (eventInput.result 20) from view]
    exact (event_corresponds m m' emb).1
  have stable := recursive_corresponds_stable (s := eventSource) hEv storageRel m m' emb
    eventInput.frame root (.nil, eventInput.initial.2) 20 _ corresponds
    (by intro impossible; cases impossible)
  refine ⟨fun k le => ⟨(stable.1 k le).2, ?_⟩, fun k le => ?_⟩
  · show ((root.run eventInput.glob (Program.legacy eventInput.glob.prog) eventInput.plan k).run
      (.nil, eventInput.initial.2)).2.2.events = _
    rw [(stable.1 k le).1]
    exact events
  · rw [← events]
    exact stable.2 k le

open Source.AssumptionV2 in
/-- Without any hypothesis, horizon 0 of every actual invocation is a finite
timeout that keeps its entire entry state: no terminal result is invented. -/
theorem recursive_zero_timeout {E : Source.Env} {Γ : Source.RCtx} {α : Type} (G : Source.Glob E)
    (program : Program G.prog) (plan : Source.FailureExecution.RuntimePlan)
    (invocation : Traversal.Invocation E Γ α) (before : Source.AssumptionV2.State E Γ) :
    (recursivePrefix ((invocation.run G program plan 0).run before)).final = none ∧
    (recursivePrefix ((invocation.run G program plan 0).run before)).events = before.2.events := by
  rw [Traversal.Invocation.run_zero]
  exact ⟨(recursivePrefix_none_iff _).mpr rfl, rfl⟩

end Solidity.Examples.Lowering.Total.ExecutionObservation.StateBridge

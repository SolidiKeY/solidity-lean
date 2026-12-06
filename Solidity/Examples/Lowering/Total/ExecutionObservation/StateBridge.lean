import Solidity.Correctness.Lowering.Total.ExecutionObservation.StateBridge
import Solidity.Examples.Lowering.Total.ExecutionObservation
/-! Controls for the state bridge: actual Source and intrinsic programs run from related entry
states under one concrete relation (the storage word `x` agrees on both sides). -/
namespace Solidity.Examples.Lowering.Total.ExecutionObservation.StateBridge
open Solidity.Source (panicData RItems)
open Solidity.Source.SemanticsExamples Solidity.Correctness.Lowering.Total
open Solidity.Correctness.Lowering.Total.ExecutionObservation
open Solidity.Correctness.Lowering.Total.ExecutionObservation.StateBridge
open AnnotationInputProposal (execute)
/-- The intrinsic contract, one storage word `x`, read by the actual evaluator. -/
def xContract : Contract := { vars := [("x", .prim .uint)] }
def targetX {Γ : Ctx} (t : State xContract Γ) : Option Int :=
  match (Val.read (.root "x" rfl) : Val xContract Γ .uint).evalT t with
  | .ok value => some value.1
  | .error _ => none
/-- The relation of every control: the storage words `x` agree; locals are unconstrained. -/
def storageRel : Simulation.StateRelation EB xContract :=
  ⟨fun _ _ _ _ _ => True, fun _ _ source target => readX source = targetX target⟩
def writeX (k : Int) (h : PrimTy.uint.inRange k = true := by decide) : Stmt xContract [] [] :=
  .assign (.root "x" rfl) (.val (.simple (.lit k h)))
/-- The intrinsic entry state `x = 3`, produced by an actual write; Source `sB` has `x = 3`. -/
def entry : State xContract [] :=
  match (Prog.cons (writeX 3) .nil).run (State.init xContract) with
  | .ok out => out.st.glob
  | .error _ => State.init xContract
theorem entry_related (G : Source.Glob EB) (F : Source.Fr) : storageRel.glob G F sB entry := by
  change readX sB = targetX entry; rfl
/-- Source programs without locals, run from `x = 3` in an ordinary frame. -/
def src (items : RItems EB [] false .body [] []) : SourceProgram := ⟨EB, [], false, .body, [], [], items⟩
def run (items : RItems EB [] false .body [] []) : SourceExecution (src items) :=
  ⟨GB answerOnly, FC, 0, none, (.nil, sB), none, true⟩
def writeItems : RItems EB [] false .body [] [] := .stmt (setX (lit 1)) .nil
def revertItems : RItems EB [] false .body [] [] :=
  .stmt (setX (lit 1)) (.stmt (.expr (.builtin .revert .nil rfl)) .nil)
def panicItems : RItems EB [] false .body [] [] :=
  .stmt (.expr (.builtin .assert (.cons (.bool false) .nil) rfl)) .nil
def writeTarget : Prog xContract [] [] := .cons (writeX 1) .nil
def revertTarget : Prog xContract [] [] := .cons (writeX 1) (.cons .revert .nil)
def panicTarget : Prog xContract [] [] := .cons (.assert (.simple (.bool false))) .nil
/-- Inhabited local alignment: Source address 9 occupies an intrinsic uint local. -/
def eventMap : Lowering.V07.ContextMap [.address false] [.val .uint] :=
  .cons .empty (.address false) (.val .uint)
def eventEntry : State xContract [.val .uint] := entry.push (PrimTy.ofLit .uint 9 (by decide))
def idleTarget : Prog xContract [.val .uint] [.val .uint] := .nil
abbrev pingTrace : List Roadmap.Event :=
  [.call ext (word 0) (selOf "ping()") false, .answer (.success []) none]
variable (spec : AnnotationInputProposal.Specification) (m m' : Lowering.V07.ContextMap [] [])
  (emb : Thin [] [])
/-- **Successful storage write** (`x = 1;` on both sides). The pair corresponds, matches at the
lossless observations and through a true annotation, and both commit the written `x = 1`. -/
theorem write_control :
    Corresponds (s := src writeItems) storageRel m m' emb (GB answerOnly) FC
      (.ordinary ((run writeItems).result 12)) (writeTarget.run entry) ∧
    Matches (s := src writeItems) storageRel m m' emb (GB answerOnly) FC
      (source (run writeItems) 12) (target ⟨[], writeTarget⟩ entry) ∧
    AnnotationInputProposal.Matches spec
      ((LoopExhaustionReference.Program.ofSource (src writeItems)).assume "entry" (.bool true))
      storageRel m m' emb (run writeItems) 13 (writeTarget.run entry) ∧
    readX (sourceCommitted (s := src writeItems) sB (.ordinary ((run writeItems).result 12))) = some 1 ∧
    targetX (targetCommitted entry (writeTarget.run entry)) = some 1 := by
  have c : Corresponds (s := src writeItems) storageRel m m' emb (GB answerOnly) FC
      (.ordinary ((run writeItems).result 12)) (writeTarget.run entry) := by
    rw [show (run writeItems).result 12 = (.ok (.normal .nil), ((run writeItems).result 12).2) from rfl]
    exact (corresponds_iff_of_source _ _).mpr ⟨_, rfl, (by intro τ i; cases i), (by rfl)⟩
  exact ⟨c, (matches_run_iff ⟨[], writeTarget⟩ (run writeItems) entry 12 m m' emb).mpr c,
    (true_legacy_corresponds spec "entry" (run writeItems) 12 _).2.1.mpr c, rfl, rfl⟩
/-- **Revert with rollback** (`x = 1; revert();`). The pair corresponds on the data-free revert.
The failure state still shows `x = 1`; the commit is the entry `x = 3`, as the evaluator's own
`rollbackTo` the entry mark gives; the commits are related; no successful target corresponds. -/
theorem revert_control :
    Corresponds (s := src revertItems) storageRel m m' emb (GB answerOnly) FC
      (.ordinary ((run revertItems).result 14)) (revertTarget.run entry) ∧
    readX ((run revertItems).result 14).2.2 = some 1 ∧
    readX (sourceCommitted (s := src revertItems) sB (.ordinary ((run revertItems).result 14))) = some 3 ∧
    readX ((Source.rollbackTo (E := EB) (Γ := []) (sB.ex.journal.length, sB.logs.length, sB.heap)).run
      ((run revertItems).result 14).2).2.2 = some 3 ∧
    storageRel.glob (GB answerOnly) FC
      (sourceCommitted (s := src revertItems) sB (.ordinary ((run revertItems).result 14)))
      (targetCommitted entry (revertTarget.run entry)) ∧
    ∀ out : Out xContract entry.H [], ¬ Corresponds (s := src revertItems) storageRel m m' emb
      (GB answerOnly) FC (.ordinary ((run revertItems).result 14)) (.ok out) := by
  have shape : (run revertItems).result 14 =
      (.error (.revert []), ((run revertItems).result 14).2) := rfl
  have c : Corresponds (s := src revertItems) storageRel m m' emb (GB answerOnly) FC
      (.ordinary ((run revertItems).result 14)) (revertTarget.run entry) := by
    rw [shape]; exact .revert [] _
  refine ⟨c, rfl, rfl, rfl, c.committed (entry_related _ _), fun out bad => ?_⟩
  rw [shape] at bad
  rcases (corresponds_iff_of_source _ _).mp bad with h | ⟨h, _⟩ <;> cases h
/-- **Panic with code** (`assert(false);`). The pair corresponds on the panic; the only code
the Source data encodes is the assertion code `0x01`; the panic is not a data-free revert. -/
theorem panic_control :
    Corresponds (s := src panicItems) storageRel m m' emb (GB answerOnly) FC
      (.ordinary ((run panicItems).result 12)) (panicTarget.run entry) ∧
    (∀ code state, (run panicItems).result 12 = (.error (.revert (panicData code)), state) →
      code.code = 1) ∧
    ¬ Corresponds (s := src panicItems) (H := entry.H) (Δ := []) storageRel m m' emb
      (GB answerOnly) FC (.ordinary ((run panicItems).result 12)) (.error .revert) := by
  have shape : (run panicItems).result 12 =
      (.error (.revert (panicData .assert)), ((run panicItems).result 12).2) := rfl
  refine ⟨by rw [shape]; exact .panic .assert _, fun code state same => ?_, fun bad => ?_⟩
  · have data : panicData .assert = panicData code := by
      rw [shape] at same; injection same with same; injection same with same; injection same
    have codes := congrArg (fun bytes => Source.beValue (bytes.drop 4)) data
    simp only [Source.panicData_code] at codes
    exact codes.symm
  · rw [shape] at bad
    rcases (corresponds_iff_of_source _ _).mp bad with h | ⟨h, _⟩ <;> cases h

/-- **Multi-event success.** The actual eventful call corresponds to a completing target. -/
theorem event_corresponds :
    Corresponds (s := eventSource) storageRel eventMap eventMap .refl eventInput.glob eventInput.frame
      (.ordinary (eventInput.result 20)) (idleTarget.run eventEntry) := by
  rw [show eventInput.result 20 = (.ok (.normal eventInput.initial.1), (eventInput.result 20).2) from rfl]
  exact (corresponds_iff_of_source _ _).mpr ⟨_, rfl, (by intro τ i; exact True.intro), (by rfl)⟩
def eventTrue : AnnotationInputProposal.Input :=
  (LoopExhaustionReference.Program.ofSource eventSource).assume "entry" (.bool true)
/-- Through a true annotation the match holds from horizon 21 on with exactly the two ordered
events; every smaller horizon (finite timeouts included) shows a prefix of them. -/
theorem event_control :
    (∀ k, 21 ≤ k →
      AnnotationInputProposal.Matches spec eventTrue storageRel eventMap eventMap .refl eventInput k (idleTarget.run eventEntry) ∧
      (execute eventTrue eventInput k).2.2.events = pingTrace) ∧
    (∀ k, k ≤ 21 → (execute eventTrue eventInput k).2.2.events <+: pingTrace) := by
  have legacy := true_legacy_corresponds (rel := storageRel) (m := eventMap) (m' := eventMap) (emb := .refl)
    spec "entry" eventInput 20 (idleTarget.run eventEntry)
  have events : (execute eventTrue eventInput 21).2.2.events = pingTrace := by
    rw [← View.ofSegment_state]
    exact (congrArg (fun v => v.state.2.events) legacy.1).trans event_run_control.2
  have stable := annotated_matches_stable spec eventTrue storageRel eventMap eventMap .refl eventInput 21 _
    (legacy.2.1.mpr (event_corresponds)) (by intro bad; cases bad)
  exact ⟨fun k le => ⟨(stable.1 k le).1, (stable.1 k le).2.trans events⟩,
    fun k le => events ▸ stable.2 k le⟩
/-- Source `I(target).ping(); revert();`. -/
def eventRevertSource : SourceProgram :=
  ⟨EB, [], false, .body, [.address false], [.address false],
    .stmt (.expr (.extCall (.convExplicit (τ := .contract ⟨none, "I"⟩) (.local .here) (by decide))
      dPing dPing_sig (lit 0) .nil)) (.stmt (.expr (.builtin .revert .nil rfl)) .nil)⟩
def eventRevertInput : SourceExecution eventRevertSource :=
  ⟨GB answerOnly, FC, 0, none, (.cons (.address ext) .nil, sB), none, true⟩

/-- **An event before rollback.** The pair corresponds on the revert; the ordered call and
answer made before the failure stay in the observed state, while the commit is the entry state. -/
theorem event_revert_control :
    Corresponds (s := eventRevertSource) storageRel eventMap eventMap .refl (GB answerOnly) FC
      (.ordinary (eventRevertInput.result 22)) ((Prog.cons .revert .nil : Prog xContract [.val .uint] [.val .uint]).run eventEntry) ∧
    (View.ordinary (eventRevertInput.result 22) :
      View EB [.address false] [.address false]).state.2.events = pingTrace ∧
    sourceCommitted (s := eventRevertSource) sB (.ordinary (eventRevertInput.result 22)) = sB := by
  have shape : eventRevertInput.result 22 = (.error (.revert []), (eventRevertInput.result 22).2) := rfl
  exact ⟨by rw [shape]; exact .revert [] _, rfl, rfl⟩

/-- **An event before refusal, and the smaller-horizon timeout.** The annotated refusal matches
target exhaustion from horizon 22 on, with the two events made before it; smaller horizons show
prefixes. At horizon 0 the same input is a finite timeout and matches a diverging target only. -/
theorem event_refusal_control (tgt : TRes (Out xContract eventEntry.H [.val .uint])) :
    (∀ k, 22 ≤ k →
      AnnotationInputProposal.Matches spec eventThenRefusal storageRel eventMap eventMap .refl eventInput k
        ((Prog.cons .assumeFalse .nil : Prog xContract [.val .uint] [.val .uint]).run eventEntry) ∧
      (execute eventThenRefusal eventInput k).2.2.events = pingTrace) ∧
    (∀ k, k ≤ 22 → (execute eventThenRefusal eventInput k).2.2.events <+: pingTrace) ∧
    (AnnotationInputProposal.Matches spec eventThenRefusal storageRel eventMap eventMap .refl eventInput 0 tgt ↔
      tgt = .error .diverge) := by
  have control := event_refusal_prefix_control 22 (Nat.le_refl 22)
  have stable := annotated_matches_stable spec eventThenRefusal storageRel eventMap eventMap .refl eventInput 22
    (.error .exhausted : TRes (Out xContract eventEntry.H [.val .uint]))
    ((annotated_matches_iff spec eventThenRefusal storageRel eventMap eventMap .refl eventInput 22 _).mpr
      ((corresponds_exhausted_iff _).mpr ((View.ofSegment_refused_iff _).mpr control.1)))
    (by intro bad; cases bad)
  refine ⟨fun k le => ⟨(stable.1 k le).1, (stable.1 k le).2.trans control.2.1⟩,
    fun k le => by rw [← show _ = pingTrace from control.2.1]; exact stable.2 k le, ?_⟩
  rw [annotated_matches_iff, show View.ofSegment (execute eventThenRefusal eventInput 0) =
    .ordinary (.error .timeout, (.nil, eventInput.initial.2)) from rfl]
  exact corresponds_iff_of_source _ _
open Source.AssumptionV2 in
/-- **The closed recursive family, given `hEv`** (assumed, not proved). The legacy root of the
eventful call corresponds from horizon 20 on, with the same two events; below, a prefix. -/
theorem event_recursive_control
    (hEv : EventPrefixMonotone eventInput.glob (Program.legacy eventInput.glob.prog) eventInput.plan)
    (path bodyPath modsPath : List Nat) (calls : List Source.Decl) :
    let run := fun k => ((Traversal.Invocation.items eventInput.frame eventInput.calldataKnown path
      calls eventInput.nps
      (eventInput.placeholder.map (fun p => Continuation.ofSource p bodyPath modsPath calls))
      (.legacy eventSource.items) eventInput.initial.1).run eventInput.glob
      (Program.legacy eventInput.glob.prog) eventInput.plan k).run (.nil, eventInput.initial.2)
    (∀ k, 20 ≤ k →
      Corresponds (s := eventSource) storageRel eventMap eventMap .refl eventInput.glob eventInput.frame
        (View.ofRecursive (run k)) (idleTarget.run eventEntry) ∧
      (View.ofRecursive (run k) : View EB [.address false] [.address false]).state.2.events =
        pingTrace) ∧
    (∀ k, k ≤ 20 → (run k).2.2.events <+: (run 20).2.2.events) := by
  intro run
  have view : View.ofRecursive (run 20) = .ordinary (eventInput.result 20) :=
    recursive_legacy_view (s := eventSource) eventInput 20 path bodyPath modsPath calls
  have stable := recursive_corresponds_stable (s := eventSource) hEv storageRel eventMap eventMap .refl
    eventInput.frame _ (.nil, eventInput.initial.2) 20 _ (view ▸ event_corresponds)
    (by intro bad; cases bad)
  refine ⟨fun k le => ⟨(stable.1 k le).2, ?_⟩, stable.2⟩
  have same : run k = run 20 := (stable.1 k le).1
  rw [same, view]; exact event_run_control.2
end Solidity.Examples.Lowering.Total.ExecutionObservation.StateBridge

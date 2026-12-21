import Solidity.Semantics.AllocBytes
import Solidity.Goals.ElabTotal
import Solidity.Correctness.Lowering.Sim.Expr.Operand
import Solidity.Examples.Lowering.Total.ExecutionObservation
import Solidity.Semantics.FrameExecution.Assignment
import Solidity.Semantics.Transient
import Solidity.Semantics.ContractWorld
import Solidity.Semantics.StaticInvocation

namespace Solidity.Examples.Lowering.Total.ExecutionObservation.FrameStatic

open Solidity.Correctness.Lowering.Total

/-- `if (false) { flag = true; }` retains the real resolved write in Source. -/
def source : SourceProgram :=
  { flagSource with items := .stmt (.ifThen (.bool false) (.block flagSource.items)) .nil }

/-- The actual Source execution inherits the static frame of the flag example. -/
def input : SourceExecution source :=
  ⟨(flagInput true).glob, (flagInput true).frame, (flagInput true).nps,
    (flagInput true).placeholder, (flagInput true).initial,
    (flagInput true).plan, (flagInput true).calldataKnown⟩

/-- An unselected write succeeds in an actual static Source frame unchanged. -/
theorem source_static_success :
    input.result 12 = (.ok (.normal .nil), input.initial) := rfl

/-- Matching intrinsic syntax retains the write in the unselected branch. -/
def target : Prog flagRequest.contract [] [] :=
  .cons (.ite (.simple (.bool false)) flagTarget .nil) .nil

/-- The existing empty-body guard refuses even this unselected write. -/
theorem emptyBody_rejects : ContractWorld.emptyBody target = false := rfl

/-- The existing entry-wide mutability guard also refuses this shape. -/
theorem ordinaryAllowed_rejects :
    Transient.Program.ordinaryAllowed { static := true } .nonpayable target = false := rfl

/-- Existing branch selection only invokes the empty branch, so the new
assignment guard is never reached. This is a combinator control, not run glue. -/
theorem selected_empty (σ : State flagRequest.contract []) :
    TRun.ite (.simple (.bool false)) .refl
      (FrameExecution.assign .static (.root "flag" rfl) (.val (.simple (.bool true))))
      .refl TRun.nil σ = .ok ⟨σ, List.prefix_refl _⟩ := rfl

/-- A reached static root write is refused even when the value is unchanged. -/
theorem noop_write_refused (σ : State flagRequest.contract []) :
    FrameExecution.assign .static (.root "flag" rfl)
      (.val (.read (.root "flag" rfl))) σ = .error .revert :=
  FrameExecution.assign_static_reached _ _ σ _ _ rfl rfl

/-- Ordinary `flag = true` preserves the full existing assignment result. -/
theorem ordinary_assignment (σ : State flagRequest.contract []) :
    FrameExecution.assign .call (.root "flag" rfl) (.val (.simple (.bool true))) σ =
      TRun.assign (.root "flag" rfl) (.val (.simple (.bool true))) σ :=
  congrFun (FrameExecution.assign_call _ _) σ

private def failingRhs : Src flagRequest.contract [] (.prim .bool) :=
  .val (.binop .eqB (p := .uint) rfl rfl
    (.binop .div rfl rfl (.simple (.lit 1 rfl)) (.simple (.lit 0 rfl)))
    (.simple (.lit 0 rfl)))

/-- `flag = (1 / 0 == 0)` retains the existing intrinsic RHS error.
This control uses Run.lean, whose TRes.ofOpt maps arithmetic failure to revert. -/
theorem rhs_failure_before_write (σ : State flagRequest.contract []) :
    FrameExecution.assign .static (.root "flag" rfl) failingRhs σ = .error .revert :=
  FrameExecution.assign_static_rhs_error _ _ σ .revert rfl

private def unsetLocation :
    Loc flagRequest.contract [.alias (.array (.prim .bool))] (.prim .bool) :=
  .index (.arr .dyn) (.alias .here) (.simple (.lit 0 rfl))

/-- `unsetAlias[0] = true` retains location failure after a successful RHS. -/
theorem location_failure_before_write (σ : State flagRequest.contract []) :
    FrameExecution.assign .static unsetLocation (.val (.simple (.bool true)))
      (σ.push (t := .alias (.array (.prim .bool))) none) = .error .revert :=
  FrameExecution.assign_static_location_error _ _ _ _ .revert rfl rfl

/-- `++x` is an actual local update in a static Source frame. Static mode
restricts effects, not successful execution of every nonempty body. -/
def localInput : SourceExecution incrementSource :=
  { incrementInput with frame := { incrementInput.frame with static := true } }

open Source.SemanticsExamples in
/-- The selected local update succeeds and retains the complete Source state. -/
theorem source_static_local_success :
    localInput.result 12 =
      (.ok (.normal (.cons (.int 2 (by decide)) .nil)), (.nil, localInput.initial.2)) := rfl

/-- Reading `flag` into a local uses the existing typed local-update step.
This equation is a primitive control, not a framed-program interpreter. -/
theorem read_local_success (σ : State flagRequest.contract [.val .bool]) :
    TRun.assignLocal .here (.read (.root "flag" rfl)) σ =
      .ok ⟨σ.setLocal .here ((σ.storage.get (f := "flag") rfl).view), List.prefix_refl _⟩ := rfl


/-- `this.setFlag()` explicitly requests a static child frame. -/
def staticSelfCall : ExtCall flagRequest.contract [] :=
  ⟨.lit 7 rfl, "setFlag", [], .static, .unknown⟩

/-- The nonzero receiver is the actual current contract. -/
def selfState : State flagRequest.contract [] :=
  { State.init flagRequest.contract with tx := { selfAddress := ⟨7, rfl⟩ } }

private def fail : Prog flagRequest.contract [] [] := .cons .revert .nil

/-- Every failure continuation reverts, so success can only come from the child. -/
def selfTarget : Prog flagRequest.contract [] [] :=
  .cons (.tryCall staticSelfCall .nil .nil fail .none fail fail .nil flagTarget true) .nil

/-- The current intrinsic self-call path ignores the requested static mode. -/
theorem legacy_static_self_success : ∃ out, selfTarget.run selfState = .ok out := ⟨_, rfl⟩

/-- Inheriting the requested static mode refuses the same reached assignment.
Thus universal agreement with the old run and corrected static self execution
cannot both be required of this result. This is a boundary control, not new call glue. -/
theorem inherited_static_self_refusal :
    TRun.tryCall staticSelfCall .nil .refl TRun.nil
      .refl (fun _ => .error .revert) .none .refl (fun _ => .error .revert)
      .refl (fun _ => .error .revert) .nil .refl
      (FrameExecution.assign (StaticInvocation.inheritMode .call staticSelfCall.mode)
        (.root "flag" rfl) (.val (.simple (.bool true)))) true selfState = .error .revert := rfl


/-- Even this one actual self-call input rules out simultaneous old-run
agreement and static refusal. Universal ordinary agreement implies this instance;
this obstruction does not define a replacement interpreter or weaken either law. -/
theorem ordinary_inherited_static_incompatible
    (candidate : (σ : State flagRequest.contract []) →
      TRes (Out flagRequest.contract σ.H []))
    (ordinary : candidate selfState = selfTarget.run selfState)
    (refuses : candidate selfState = .error .revert) : False := by
  obtain ⟨out, success⟩ := legacy_static_self_success
  rw [ordinary, success] at refuses
  cases refuses

/-- Storage roots for `bool[]` copy controls, including a missing nested slot. -/
private def copyContract : Contract :=
  { vars := [("xs", .array (.prim .bool)), ("xss", .array (.array (.prim .bool)))] }

/-- `xs = unsetMemory` fails while evaluating the actual memory source. -/
theorem copy_memory_source_failure (σ : State copyContract []) :
    let st := σ.push (t := .mem (.array (.prim .bool))) none
    let p : MPath copyContract [.mem (.array (.prim .bool))] (.array (.prim .bool)) :=
      .var .here rfl
    p.mvalT st = .error .revert ∧
      FrameExecution.assign .static (.root "xs" rfl) (.copyMem p) st = .error .revert :=
  ⟨rfl, (FrameExecution.assign_copyMem_static _ _ _).trans rfl⟩

/-- `xs = unsetAlias` preserves failure of actual storage source resolution. -/
theorem copy_storage_source_failure (σ : State copyContract []) :
    let st := σ.push (t := .alias (.array (.prim .bool))) none
    let p : SPath copyContract [.alias (.array (.prim .bool))] (.array (.prim .bool)) :=
      .alias .here
    p.resolveT st = .error .revert ∧
      FrameExecution.assign .static (.root "xs" rfl) (.copy p rfl) st = .error .revert :=
  ⟨rfl, (FrameExecution.assign_copy_static _ _ _ _).trans rfl⟩

/-- An alias to the absent `xss[0]` resolves, but its actual storage read fails. -/
theorem copy_storage_missing_value :
    let ref := (SRef.ofRoot (C := copyContract) "xss" rfl).index (.arr .dyn) (uintOfNat 0)
    let st := (State.init copyContract).push (t := .alias (.array (.prim .bool))) (some ref)
    let p : SPath copyContract [.alias (.array (.prim .bool))] (.array (.prim .bool)) :=
      .alias .here
    p.resolveT st = .ok ref ∧ st.storage.find ref = none ∧
      FrameExecution.assign .static (.root "xs" rfl) (.copy p rfl) st = .error .revert := by
  have missing : (State.init copyContract).storage.find
      ((SRef.ofRoot "xss" rfl).index (.arr .dyn) (uintOfNat 0)) = none := by
    apply Option.isNone_iff_eq_none.mp
    decide +kernel
  refine ⟨rfl, missing, ?_⟩
  apply FrameExecution.assign_static_rhs_error _ _ _ .revert
  change TRes.ofOpt ((State.init copyContract).storage.find
    ((SRef.ofRoot "xss" rfl).index (.arr .dyn) (uintOfNat 0))) = .error .revert
  rw [missing]
  rfl

/-- `unsetAlias[0] = xs` evaluates the storage source before destination failure. -/
theorem copy_storage_destination_failure (σ : State copyContract []) :
    let st := σ.push (t := .alias (.array (.array (.prim .bool)))) none
    let l : Loc copyContract [.alias (.array (.array (.prim .bool)))] (.array (.prim .bool)) :=
      .index (.arr .dyn) (.alias .here) (.simple (.lit 0 rfl))
    let r : Src copyContract [.alias (.array (.array (.prim .bool)))] (.array (.prim .bool)) :=
      .copy (.loc (.root "xs" rfl)) rfl
    r.valueT st = .ok (σ.storage.get (f := "xs") rfl) ∧
      l.resolveT st = .error .revert ∧
      FrameExecution.assign .static l r st = .error .revert :=
  ⟨rfl, rfl, FrameExecution.assign_static_location_error _ _ _ _ .revert rfl rfl⟩

/-- Literal native `xs = xs` reaches static refusal, even for an unchanged value.
This does not resolve the separately retained Source static self-copy obstruction. -/
theorem copy_storage_reached_refusal (σ : State copyContract []) :
    FrameExecution.assign .static (.root "xs" rfl)
      (.copy (.loc (.root "xs" rfl)) rfl) σ = .error .revert :=
  FrameExecution.assign_static_reached _ _ σ _ _ rfl rfl

/-- A real memory reference evaluates successfully before the static refusal. -/
theorem copy_memory_reached_refusal (σ : State copyContract [])
    (ref : HRef σ.H (.array (.prim .bool))) :
    let st := σ.push (t := .mem (.array (.prim .bool))) (some ref)
    let p : MPath copyContract [.mem (.array (.prim .bool))] (.array (.prim .bool)) :=
      .var .here rfl
    (Src.copyMem p).valueT st = .ok (MVal.copyMToSt σ.heap ref) ∧
      FrameExecution.assign .static (.root "xs" rfl) (.copyMem p) st = .error .revert :=
  ⟨rfl, FrameExecution.assign_static_reached _ _ _ _ _ rfl rfl⟩

/-- Ordinary `xs = memoryLocal` retains the complete native memory-copy result. -/
theorem copy_memory_ordinary_complete (σ : State copyContract [])
    (ref : Option (HRef σ.H (.array (.prim .bool)))) :
    let st := σ.push (t := .mem (.array (.prim .bool))) ref
    let p : MPath copyContract [.mem (.array (.prim .bool))] (.array (.prim .bool)) :=
      .var .here rfl
    FrameExecution.assign .call (.root "xs" rfl) (.copyMem p) st =
      TRun.assignFromMem (.root "xs" rfl) p st :=
  congrFun (FrameExecution.assign_copyMem_call _ _) _

open FrameSemanticAdapterV2.Proposal

/-- `if (false) { flag = true; }` completes in the selected coarse rich Source policy. -/
theorem proposal_source_static_rich :
    (sourceRich (LoopExhaustionReference.Program.ofSource source)).observe input 12
      (LoopExhaustionReference.execute (LoopExhaustionReference.Program.ofSource source) input) =
      ⟨[], some (.completed (.success []))⟩ := by
  rw [sourceRich_reference]
  rfl

/-- The same actual static execution completes in the ordinary coarse policy. -/
theorem proposal_source_static_ordinary :
    (sourceOrdinary (LoopExhaustionReference.Program.ofSource source)).observe input 12
      (LoopExhaustionReference.execute (LoopExhaustionReference.Program.ofSource source) input) =
      ⟨[], some (.success [])⟩ := by
  rw [sourceOrdinary_reference]
  rfl

/-- A fixed compatible specification preserves this actual static success and its
silent legacy observation; this control supplies no specification instance. -/
theorem compatible_static_source_observation (spec : AnnotationInputProposal.Specification)
    (h : SourceCompatibility spec) :
    let a := LoopExhaustionReference.Program.ofSource source
    let run := LoopExhaustionReference.execute a input
    ((spec.source a).observe input 12 run).final ≠ some .exhausted ∧
    ((spec.source a).observe input 12 run).events = [] ∧
    (spec.ordinary a).observe input 12 run = (Observe.source source).observe input 12 input.result ∧
    SemanticAdapter.DraftV3.forget ((spec.source a).observe input 12 run) =
      (spec.ordinary a).observe input 12 run := by
  refine ⟨?_, compatibility_silent h (LoopExhaustionReference.Program.ofSource source) input 12,
    compatibility_silentLegacyComparison h source input 12, compatibility_projection h (LoopExhaustionReference.Program.ofSource source) input 12⟩
  intro refused
  obtain ⟨receipt, hr⟩ := (compatibility_exhaustion h (LoopExhaustionReference.Program.ofSource source) input 12).mp refused
  cases hr

/-- The unselected static write retains the complete successful raw Source snapshot. -/
theorem proposal_snapshot_static_success :
    Snapshot.sourceSnapshot (LoopExhaustionReference.execute
      (LoopExhaustionReference.Program.ofSource source) input 12) =
      (.ok (.normal .nil), input.initial) := by
  rw [LoopExhaustionReference.execute_ofSource, source_static_success,
    Snapshot.sourceSnapshot_success]

/-- The selected static write retains the actual revert and its complete Source state. -/
theorem proposal_snapshot_static_failure :
    Snapshot.sourceSnapshot (LoopExhaustionReference.execute
      (LoopExhaustionReference.Program.ofSource flagSource) (flagInput true) 12) =
      (.error (.source (.revert [])), (flagInput true).initial) := by
  rw [LoopExhaustionReference.execute_ofSource, flag_static_result,
    Snapshot.sourceSnapshot_failure]

/-- Equality to the static success endpoint retains exactly the public raw snapshot,
without claiming equality of fuel-bearing receipts. -/
theorem proposal_snapshot_static_fidelity
    (r : LoopExhaustionReference.Result source.env source.before source.after) :
    Snapshot.sourceSnapshot r = (.ok (.normal .nil), input.initial) ↔
      LoopExhaustionReference.snapshot r = (.ok (.normal .nil), input.initial) := by
  have h := Snapshot.sourceSnapshot_eq_iff r (LoopExhaustionReference.execute
    (LoopExhaustionReference.Program.ofSource source) input 12)
  rw [proposal_snapshot_static_success] at h
  exact h

/-- The actual static success keeps complete outer state/events, is not an intrinsic
halt, and has a state-preserving nonrefusal view. No target execution is asserted. -/
theorem proposal_snapshot_static_fields :
    let r := LoopExhaustionReference.execute (LoopExhaustionReference.Program.ofSource source) input 12
    (Snapshot.sourceSnapshot r).2 = input.initial ∧
    (Snapshot.sourceSnapshot r).2.2.events = input.initial.2.events ∧
    (∀ halt, (Snapshot.sourceSnapshot r).1 ≠ .error (.intrinsic halt)) ∧
    ∃ v, Snapshot.nonrefusalView (Snapshot.sourceSnapshot r) = some v ∧
      v.2 = input.initial ∧ Snapshot.nonrefusalView (Snapshot.sourceSnapshot r) ≠ none := by
  dsimp only
  have hs := Snapshot.sourceSnapshot_state (LoopExhaustionReference.execute
    (LoopExhaustionReference.Program.ofSource source) input 12)
  have hv : Snapshot.nonrefusalView (Snapshot.sourceSnapshot (LoopExhaustionReference.execute
      (LoopExhaustionReference.Program.ofSource source) input 12)) =
      some (.ok (.normal .nil), input.initial) := by
    rw [proposal_snapshot_static_success]
    rfl
  refine ⟨hs, Snapshot.sourceSnapshot_events _, fun halt => Snapshot.sourceSnapshot_not_intrinsic _ halt,
    _, hv, (Snapshot.nonrefusalView_state _ _ hv).trans hs, ?_⟩
  intro absent
  obtain ⟨q, hq⟩ := (Snapshot.nonrefusalView_none_iff _).mp absent
  rw [proposal_snapshot_static_success] at hq
  cases hq

/-- `if (b) {}` reads the same caller slot in the decoded Source body and
first emitted native condition. At the retained native seed it reads false,
while the Source caller is true. The same pipeline also admits a runtime input
whose local is true: its receipt alone does not select initialization authority.
This is a read-agreement obstruction, not a complete-result counterexample
(the branches are empty), a state relation or a refinement certificate. -/
theorem caller_seed_pipeline_read_boundary (kernel : Solidity.Goals.elabKernelTotal)
    (G : Source.Glob
      (Source.Syn.unit
        (.cons (.contract false Decode.contractName .none .nil .nil) .nil)).env)
    (F : Source.Fr)
    (st : Source.St
      (Source.Syn.unit
        (.cons (.contract false Decode.contractName .none .nil .nil) .nil)).env) :
    ∃ (r : Request) (o : ProductionOutput) (after : Solidity.Correctness.Lowering.Checker.Snapshot)
      (parts : SProg r.contract) (p : Blk r.contract r.context.ctx)
      (i : Idx r.context.ctx (.val .bool)),
      r.pipeline o after parts p ∧
      p = ⟨r.context.ctx, .cons (.ite (.simple (.local i)) .nil .nil) .nil⟩ ∧
      Decode.decode r = some
        ⟨(Source.Syn.unit
          (.cons (.contract false Decode.contractName .none .nil .nil) .nil)).env,
          [], false, .body, [.bool], [.bool],
          .stmt (.ifThen (.local .here) (.block .nil)) .nil⟩ ∧
      IntrinsicExhaustionSites.PipelineObservation r o after parts p
        (FrameExecution.LiteralSeed.state r.contract r.context.ctx)
        (Solidity.ExecutionObservation.execute p.2
          (FrameExecution.LiteralSeed.state r.contract r.context.ctx)) ∧
      (Val.simple (Simple.local i)).evalT
        (FrameExecution.LiteralSeed.state r.contract r.context.ctx) = .ok false ∧
      (Source.evalE G F 1 (.local (.here : Source.Idx [.bool] .bool))).run
        (.cons (.bool true) .nil, st) =
        (.ok (.val (.bool true)), (.cons (.bool true) .nil, st)) ∧
      ∃ other : State r.contract r.context.ctx,
        IntrinsicExhaustionSites.PipelineObservation r o after parts p other
          (Solidity.ExecutionObservation.execute p.2 other) ∧
        (Simple.local i).evalT other = true ∧
        (Val.simple (Simple.local i)).evalT other ≠ .ok false := by
  obtain ⟨hp, hd, _, ho, hs, _, hf, _⟩ :=
    FrameSemanticAdapterV2.CallerCondition.first_read_seed_obstruction
      kernel G F st 0
  refine ⟨_, _, _, _, _, ?_, hp, ?_, hd, ho, ?_, hs, ?_⟩
  · exact .here
  · rfl
  · exact hf
  · exact FrameSemanticAdapterV2.pipeline_allows_true_local hp
      (FrameExecution.LiteralSeed.state _ _) _

end Solidity.Examples.Lowering.Total.ExecutionObservation.FrameStatic


namespace Solidity.Examples.Lowering.Total.ExecutionObservation.FrameStatic
open Solidity.Correctness.Lowering.Total

/-- Both choices of the actual local condition terminate without changing their
respective complete inputs. The different reads remain observable: these are
not equal results across states and do not supply caller-state authority. -/
theorem caller_empty_branch_controls (C : Contract) :
    let seed := FrameExecution.LiteralSeed.state C [.val .bool]
    let other := (State.init C).push (t := .val .bool) true
    let p : Prog C [.val .bool] [.val .bool] :=
      .cons (.ite (.simple (.local .here)) .nil .nil) .nil
    p.runR seed = .ok ⟨seed, List.prefix_refl _⟩ ∧
    p.runR other = .ok ⟨other, List.prefix_refl _⟩ ∧
    (Val.simple (Simple.local .here)).evalT seed = .ok false ∧
    (Val.simple (Simple.local .here)).evalT other = .ok true := by
  exact ⟨FrameSemanticAdapterV2.empty_local_branch_run .here _,
    FrameSemanticAdapterV2.empty_local_branch_run .here _,
    FrameExecution.LiteralSeed.literal_initial_bool C _ _,
    FrameExecution.LiteralSeed.arbitrary_local_true_control C⟩

end Solidity.Examples.Lowering.Total.ExecutionObservation.FrameStatic


namespace Solidity.Examples.Lowering.Total.ExecutionObservation.FrameStatic
open Solidity.Correctness.Lowering.Total

/-- The actual decoded caller request has terminating Source/native witnesses
whose unchanged returned locals still fail every primitive context relation. -/
example (kernel : Solidity.Goals.elabKernelTotal) :
    let source : SourceProgram :=
      ⟨(Source.Syn.unit
        (.cons (.contract false Decode.contractName .none .nil .nil) .nil)).env,
        [], false, .body, [.bool], [.bool],
        .stmt (.ifThen (.local .here) (.block .nil)) .nil⟩
    ∃ (r : Request) (o : ProductionOutput)
      (after : Solidity.Correctness.Lowering.Checker.Snapshot)
      (parts : SProg r.contract) (p : Prog r.contract r.context.ctx r.context.ctx)
      (st : State r.contract r.context.ctx),
      r.pipeline o after parts ⟨_, p⟩ ∧ Decode.decode r = some source ∧
      ∀ e : SourceExecution source, ∃ caller : SourceExecution source,
        caller.result 5 = (.ok (.normal caller.initial.1), (.nil, e.initial.2)) ∧
        (Solidity.ExecutionObservation.execute p st).result =
          .ok ⟨st, List.prefix_refl _⟩ ∧
        ∀ m : Lowering.V07.ContextMap source.after r.context.ctx,
          ¬ m.Related (Relation.val source.env r.contract st.H) caller.initial.1 st.env := by
  dsimp only
  refine ⟨_, _, _, _, _, FrameExecution.LiteralSeed.state _ _,
    (FrameSemanticAdapterV2.CallerCondition.pipeline_finite_exit kernel).1, ?_, ?_⟩
  · rfl
  · intro e
    obtain ⟨_, _, hs, ht, hm⟩ :=
      FrameSemanticAdapterV2.CallerCondition.finite_exit_seed_authority_obstruction kernel e 0
    exact ⟨_, hs, ht, hm⟩

end Solidity.Examples.Lowering.Total.ExecutionObservation.FrameStatic

import Solidity.Correctness.Lowering.Total.FrameSemanticAdapterV2

/-!
Literal static-frame read synchronization (leaf of the H8926 read conclusion).
For the request `if (false) {}` with no caller locals, the actual production,
elaboration and placement emit the literal operand `.simple (.bool false)` as
the first condition, every successful pipeline run yields exactly that program,
and decoding gives `.bool false` as the condition of the first Source
statement. The two positions are linked only by both being the first
statement's condition, not by a decoder correspondence relation. Native reads
of the operand are `.ok false` at every state; the Source condition, evaluated
on its own from any execution's initial state, is `.ok (.val (.bool false))`
and leaves that state unchanged.

The five archived literal-caller subjects (`seed_get_primitive`,
`literal_initial_bool`, `literal_initial_not_true`, `named_bool_operand`,
`initial_agreement_forces_false`) get literal counterparts here, at every state, as
`literal_get_primitive`, `literal_operand_bool`, `literal_operand_not_true`,
`literal_bool_operand` and `literal_agreement_forces_false`. The archived
statements and receipts (LiteralCaller.lean, b6c8668fd446) are UNVERIFIABLE (H151). The existing statements are unchanged.

Not claimed: prestate preservation at reached reads, state authority,
reachability, the remaining obligations of the five subjects, both refinements,
canonical binding or parent acceptance. Only `Goals.elabKernelTotal` is assumed.
-/

namespace Solidity.Correctness.Lowering.Total.FrameSemanticAdapterV2.LiteralReadSync
open Solidity.ExecutionObservation IntrinsicExhaustionSites

private def names : FreshNames := .ofPrefixes "se" "sp" "ie" "mv"
local instance : FreshNames := names

/-- The request's empty contract. -/
def contract : Contract := { vars := [] }
/-- No caller locals. -/
def caller : ECtx := []
/-- No callee functions. -/
def scope : ElabScope := { funs := [] }
/-- `if (false) {}`. -/
def raw : RawStmt := .ite (.bool false) [] []
/-- The emitted literal operand. -/
def condition : Val contract [] .bool := .simple (.bool false)
/-- The elaborated statement parts. -/
def parts : SProg contract := [.of (ECtx.toNCtx caller) (.ite condition .nil .nil)]
/-- The placed program. -/
def program : Blk contract [] := ⟨_, .cons (.ite condition .nil .nil) .nil⟩
/-- The production and elaboration snapshot. -/
def before : Checker.Snapshot := ⟨(caller, 0), {}⟩
/-- The request for `if (false) {}`. -/
def request : Request := ⟨contract, ⟨names, none, [raw], scope, before⟩, none⟩
/-- Production leaves the raw program unchanged. -/
def output : ProductionOutput := ⟨[raw], before⟩

/-- The actual loop producer succeeds on the request. -/
theorem lowered : request.success output := by
  have nil : lowerList none [] = pure ([], []) := by rw [lowerList.eq_def]
  change (((lowerLoops none [raw]).run scope).run (caller, 0)).run {} = _
  unfold lowerLoops raw
  rw [lowerList.eq_def]
  dsimp only
  rw [lowerStmt.eq_def]
  dsimp only
  simp only [nil]
  rfl

/-- The checker reads the raw literal as the literal operand. -/
theorem checked : check contract (ECtx.toNCtx caller) .bool (.bool false) =
    .ok condition := by
  rw [check, checkVia, synth]
  all_goals first | rfl | (intros; contradiction)

/-- Each empty branch elaborates to the empty block. -/
theorem empty_branch :
    elabScope contract (ECtx.toNCtx caller) [] scope (caller, 0) {} =
      .ok ((⟨_, .nil⟩, (caller, 0)), {}) :=
  Sim.CoverageBranch.actual_scope (.nil _ _) rfl

/-- One statement step elaborates the `if`. -/
theorem arm (kernel : Goals.elabKernelTotal) :
    elabStmt1 contract raw scope (caller, 0) {} = .ok ((parts, (caller, 0)), {}) :=
  Sim.CoverageControl.producer_ite_success contract kernel (.bool false) [] [] scope
    (caller, 0) (caller, 0) (caller, 0) (caller, 0) {} {} {} {} condition ⟨_, .nil⟩ ⟨_, .nil⟩
    (by simp only [checkIn, checked]; rfl) empty_branch empty_branch

/-- The full statement elaborator emits the literal condition. -/
theorem emitted (kernel : Goals.elabKernelTotal) :
    elabStmtP contract raw scope (caller, 0) {} = .ok ((parts, (caller, 0)), {}) := by
  have fix := (kernel.1 contract).1
  have single : elabStmtP contract = elabStmtPWith contract (elabRec contract ()) :=
    fix.2.2.1
  rw [single]
  unfold raw
  conv => lhs; whnf
  simp only [RawStmt.mapExprsM]
  conv => lhs; whnf
  simp only [fnPure_other]
  conv => lhs; whnf
  simp only [bytesStmt, RawStmt.mapExprsM, bytesPure_other]
  conv => lhs; whnf
  simp only [RawStmt.exprs, List.map_cons, List.map_nil, List.forIn_cons, List.forIn_nil,
    Bool.false_eq_true, if_false, (narrowWholeUse?_other contract caller).2.1]
  conv => lhs; whnf
  simp only [narrowPure_other]
  conv => lhs; whnf
  dsimp only [Bind.bind, ReaderT.bind, StateT.bind, Except.bind, Pure.pure,
    ReaderT.pure, StateT.pure, Except.pure]
  rw [fix.2.2.2.1, ← (Sim.CoverageControl.producer_equations contract kernel).1]
  rw [show elabStmt1 contract (.ite (.bool false) [] []) scope (caller, 0) {} =
    .ok ((parts, (caller, 0)), {}) from arm kernel]
  rfl

/-- The actual pipeline succeeds and places `program`. -/
theorem pipeline (kernel : Goals.elabKernelTotal) :
    request.pipeline output before parts program := by
  refine ⟨lowered, ?_, ?_⟩
  · change elabStmtsP contract [raw] scope (caller, 0) {} = _
    rw [elabStmtsP_cons, elabStmtsP_nil]
    dsimp only [Bind.bind, ReaderT.bind, StateT.bind, Except.bind]
    rw [emitted kernel]
    rfl
  · rfl

/-- The decoded Source environment. -/
def sourceEnv : Source.Env :=
  (Source.Syn.unit
    (.cons (.contract false Decode.contractName .none .nil .nil) .nil)).env

/-- The decoded Source condition. -/
def sourceCondition : Source.RExpr sourceEnv [] .bool := .bool false

/-- The decoded Source program `if (false) {}`. -/
def source : SourceProgram :=
  ⟨sourceEnv, [], false, .body, [], [], .stmt (.ifThen sourceCondition (.block .nil)) .nil⟩

/-- The actual decoder produces `source`. -/
theorem decoded : Decode.decode request = some source := rfl

/-- Every successful pipeline run of the request has exactly the known
output, snapshot, parts and placed program. No program shape is assumed. -/
theorem pipeline_unique (kernel : Goals.elabKernelTotal) {o : ProductionOutput}
    {after : Checker.Snapshot} {parts' : SProg request.contract}
    {p : Blk request.contract request.context.ctx}
    (hp : request.pipeline o after parts' p) :
    o = output ∧ after = before ∧ parts' = parts ∧ p = program := by
  obtain ⟨hs, he, hc⟩ := hp
  obtain ⟨oraw, ⟨ol, om⟩⟩ := o
  have run : (((lowerLoops none [raw]).run scope).run (caller, 0)).run {} =
      .ok ((oraw, ol), om) := hs
  have known : (((lowerLoops none [raw]).run scope).run (caller, 0)).run {} =
      .ok (([raw], (caller, 0)), {}) := lowered
  rw [known] at run
  cases run
  obtain ⟨-, he', hc'⟩ := pipeline kernel
  obtain ⟨al, am⟩ := after
  have run : elabStmtsP contract [raw] scope (caller, 0) {} =
      .ok ((parts', al), am) := he
  have known : elabStmtsP contract [raw] scope (caller, 0) {} =
      .ok ((parts, (caller, 0)), {}) := he'
  rw [known] at run
  cases run
  have known : SProg.chain request.context.names request.context.ctx parts = .ok program := hc'
  rw [known] at hc
  cases hc
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Literal counterpart of `seed_get_primitive`: its Simple read is false
at every state. -/
theorem literal_get_primitive {C : Contract} {Γ : Ctx} (st : State C Γ) :
    (Simple.bool false : Simple C Γ .bool).evalT st = false := rfl

/-- Literal counterpart of `literal_initial_bool`: the Val read is `.ok false` at every state. -/
theorem literal_operand_bool {C : Contract} {Γ : Ctx} (st : State C Γ) :
    (Val.simple (Simple.bool false) : Val C Γ .bool).evalT st = .ok false := rfl

/-- Literal counterpart of `literal_initial_not_true`. -/
theorem literal_operand_not_true {C : Contract} {Γ : Ctx} (st : State C Γ) :
    (Val.simple (Simple.bool false) : Val C Γ .bool).evalT st ≠ .ok true := by
  rw [literal_operand_bool]
  intro h
  cases h

/-- Literal counterpart of `named_bool_operand`: the public synthesizer selects the literal
operand in every context. -/
theorem literal_bool_operand [FreshNames] (C : Contract) (N : NCtx) :
    synth C N (.bool false) = .ok (.val .bool (.simple (.bool false))) := by
  rw [synth]
  rfl

/-- Literal counterpart of `initial_agreement_forces_false`; no agreement is a premise of the
read theorems. -/
theorem literal_agreement_forces_false {C : Contract} {Γ : Ctx} (st : State C Γ) (b : Bool)
    (agreement : (Val.simple (Simple.bool false) : Val C Γ .bool).evalT st = .ok b) :
    b = false := by
  rw [literal_operand_bool] at agreement
  exact (Except.ok.inj agreement).symm

/-- Every Source execution reads the literal as false without changing state. -/
theorem source_literal_false {s : SourceProgram} (e : SourceExecution s) (n : Nat) :
    (Source.evalE e.glob e.frame (n + 1) (.bool false : Source.RExpr s.env s.before .bool)
      (plan := e.plan) (calldataKnown := e.calldataKnown)).run e.initial =
      (.ok (.val (.bool false)), e.initial) := by
  cases e.calldataKnown <;> rfl

/-- Emitted occurrence and read/value agreement for `if (false) {}`, derived
from the actual pipeline: every successful run places the literal operand as
the first condition, its native read is false at every state with the exact
pipeline observation, and the condition of the decoded first Source statement,
evaluated on its own from any execution's initial state, reads false and leaves
that state unchanged. This is not a read at a reached Source prestate. The five restated subjects are
instantiated at the request. -/
theorem literal_read_sync (kernel : Goals.elabKernelTotal) :
    request.pipeline output before parts program ∧
    (∀ s, Decode.decode request = some s → s = source) ∧
    source.items = .stmt (.ifThen sourceCondition (.block .nil)) .nil ∧
    sourceCondition = .bool false ∧
    ∀ {o : ProductionOutput} {after : Checker.Snapshot} {parts' : SProg request.contract}
      {p : Blk request.contract request.context.ctx},
      request.pipeline o after parts' p →
      p = program ∧ program.2 = .cons (.ite condition .nil .nil) .nil ∧
      condition = .simple (.bool false) ∧
      synth request.contract request.context (.bool false) =
        .ok (.val .bool (.simple (.bool false))) ∧
      (∀ st : State request.contract request.context.ctx,
        PipelineObservation request o after parts' p st (execute p.2 st) ∧
        (Simple.bool false : Simple request.contract [] .bool).evalT st = false ∧
        condition.evalT st = .ok false ∧ condition.evalT st ≠ .ok true ∧
        ∀ b : Bool, condition.evalT st = .ok b → b = false) ∧
      ∀ (e : SourceExecution source) (n : Nat),
        (Source.evalE e.glob e.frame (n + 1) sourceCondition
          (plan := e.plan) (calldataKnown := e.calldataKnown)).run e.initial =
          (.ok (.val (.bool false)), e.initial) := by
  refine ⟨pipeline kernel, fun s h => Option.some.inj (Eq.trans (Eq.symm decoded) h) |>.symm, rfl, rfl, ?_⟩
  intro o after parts' p hp
  obtain ⟨-, -, -, rfl⟩ := pipeline_unique kernel hp
  exact ⟨rfl, rfl, rfl, literal_bool_operand _ _, fun st =>
    ⟨pipelineObservation_execute hp st, literal_get_primitive st, literal_operand_bool st,
      literal_operand_not_true st, literal_agreement_forces_false st⟩,
    fun e n => source_literal_false e n⟩

end Solidity.Correctness.Lowering.Total.FrameSemanticAdapterV2.LiteralReadSync

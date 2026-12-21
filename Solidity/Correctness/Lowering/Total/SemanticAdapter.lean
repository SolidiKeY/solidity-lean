import Solidity.Correctness.Lowering.Total.Boundary
import Solidity.Correctness.Lowering.Total.LoopExhaustionReference

/-! A versioned review proposal only. No instance, new execution semantics,
canonical goal binding or implication to frozen V2 is supplied. The fixed
parameters below must be reviewed before use; they are not existential escape
hatches for proving the finish-line goal. In particular Source has no exhaustion
result today. `Specification.exhausted` names the missing independent Source
interpretation, not a definition of it from timeout, divergence or revert.

The proposal retains V1 verbatim, all successful requests, total initial
matching and positional simulation. It proposes a distinct exhaustion branch
in a NEW matching relation. Frozen V2, including its rejecting `Final`/`Bound`,
remains unchanged and pending. Adoption requires a separate user decision.
-/
namespace Solidity.Correctness.Lowering.Total.SemanticAdapter.DraftV3

open Solidity.Roadmap Solidity.Roadmap.G49Final

/-- Intrinsic exhaustion is neither successful execution nor EVM out-of-gas.
The ordinary transaction outcomes are retained without a reserved byte encoding. -/
inductive Outcome where
  | completed (outcome : Solidity.Roadmap.Outcome)
  | exhausted
  deriving DecidableEq

/-- Compatibility projection only: the legacy prefix cannot express exhaustion.
This projection is never the richer refinement or an exhaustion/divergence law. -/
def forget (p : Prefix Event Outcome) : Prefix Event Solidity.Roadmap.Outcome :=
  ⟨p.events, p.final.bind fun o => match o with
    | .completed value => some value
    | .exhausted => none⟩

/-- A policy over the complete actual result family. Its consistency is required;
no particular policy or Source exhaustion detector is implemented here. -/
structure Policy {Env : Type} {Result : Env → Type}
    (execute : (e : Env) → Nat → Result e) where
  observe : (e : Env) → Nat → (Nat → Result e) → Prefix Event Outcome
  consistent : ∀ e, Prefixes.Consistent (fun n => observe e n (execute e))

/-- Reuse every legacy environment/resource/forward/guard predicate unchanged.
Only the terminal-observation alphabet is enlarged. -/
def Policy.language {Env : Type} {Result : Env → Type}
    {execute : (e : Env) → Nat → Result e}
    (legacy : ObservationPolicy execute) (rich : Policy execute) : Lang Event Outcome where
  Prog := Unit
  Env := Env
  Res := Nat
  resLE := inferInstance
  Allowed := legacy.allowed
  Admissible := legacy.admissible
  Forward _ := legacy.forward
  Guard _ := legacy.guard
  sem _ e n := rich.observe e n (execute e)
  consistent _ := rich.consistent

/-- A fixed-program comparison with no pass-domain restriction. -/
def comparison {SE TE : Type} {SR : SE → Type} {TR : TE → Type}
    {se : (e : SE) → Nat → SR e} {te : (e : TE) → Nat → TR e}
    (sl : ObservationPolicy se) (tl : ObservationPolicy te)
    (sr : Policy se) (tr : Policy te) (abs : TE → SE) :
    Pass (Policy.language sl sr) (Policy.language tl tr) where
  Dom _ := True
  run _ _ := ()
  envAbs := abs

/-- Both legacy PassCorrect and its outcome-polymorphic certificate are required.
They share the abstraction and resource translation. `Cert.need_ok` and
`Cert.back` retain both directions, soundness/onto and all resource/guard fields. -/
structure CoupledRefinement {SE TE : Type} {SR : SE → Type} {TR : TE → Type}
    {se : (e : SE) → Nat → SR e} {te : (e : TE) → Nat → TR e}
    (sl : ObservationPolicy se) (tl : ObservationPolicy te)
    (sr : Policy se) (tr : Policy te) where
  legacy : PassCorrect sl.behaviour tl.behaviour
  rich : Cert (comparison sl tl sr tr legacy.envAbs)
  need_eq : ∀ e n, rich.need () trivial e n = legacy.need e n

/-- Fixed proposed policies and independent Source exhaustion interpretation.
The latter cannot inspect a target program/state. Supplying this record is NOT
proof that Source execution exhausts. Its meaning and implementation, including
why an assumption refusal exhausts, require separate semantic review. -/
structure Specification where
  source : (s : SourceProgram) → Policy (fun e n => @SourceExecution.result s e n)
  target : {C : Contract} → {Γ : Ctx} → (p : Blk C Γ) →
    Policy (fun (e : State C Γ) (_ : Nat) => p.2.run e)
  exhausted : (s : SourceProgram) → SourceExecution s → Nat → Prop

/-- Proposed matching over actual results, retaining the entire Source family
and intrinsic result. Exhaustion uses the independent Source interpretation;
non-exhausted matching requires both its negation and the unchanged Final.
No failure post-state is fabricated. -/
def Matches (spec : Specification) {s : SourceProgram} {C Γ Δ H}
    (rel : Simulation.StateRelation s.env C)
    (m : Lowering.V07.ContextMap s.before Γ) (m' : Lowering.V07.ContextMap s.after Δ)
    (emb : Thin Γ Δ) (e : SourceExecution s) (n : Nat)
    (tgt : TRes (Out C H Δ)) : Prop :=
  match tgt with
  | .error .exhausted => spec.exhausted s e n
  | _ => ¬ spec.exhausted s e n ∧
      Simulation.Final rel m m' emb e.glob e.frame (e.result n) tgt

/-- No additional execution admission: arbitrary plans/calldataKnown and every
related initial pair are quantified. No identification of finite timeout with
exhaustion is supplied; the independent Source interpretation requires review. -/
def SimulatesAt (spec : Specification)
    (rel : (E : Source.Env) → (C : Contract) → Simulation.StateRelation E C)
    (s : SourceProgram) {C Γ} (p : Blk C Γ)
    (m : Lowering.V07.ContextMap s.before Γ) (m' : Lowering.V07.ContextMap s.after p.1)
    (emb : Thin Γ p.1) : Prop :=
  ∀ (e : SourceExecution s) (t : State C Γ),
    m.Related ((rel s.env C).val t.H) e.initial.1 t.env →
    (rel s.env C).glob e.glob e.frame e.initial.2 t.glob →
    ∃ N, ∀ n, Matches spec (rel s.env C) m m' emb e (n + N) (p.2.run t)

/-- The richer and legacy refinement witnesses share the positional simulation's
state relation. No unrelated environment abstraction can certify the pipeline. -/
def Bound (spec : Specification)
    (rel : (E : Source.Env) → (C : Contract) → Simulation.StateRelation E C)
    (i : RawSourceInterpretation) (decode : Request → Option SourceProgram) : Prop :=
  ∀ (r : Request) o after parts (p : Blk r.contract r.context.ctx) s,
    decode r = some s → r.pipeline o after parts p →
    ∃ m m' emb, Simulation.Positional m ∧ SimulatesAt spec rel s p m m' emb ∧
      ∃ c : CoupledRefinement (i.source s) (i.target p) (spec.source s) (spec.target p),
        ∀ t : State r.contract r.context.ctx,
          m.Related ((rel s.env r.contract).val t.H) (c.legacy.envAbs t).initial.1 t.env ∧
          (rel s.env r.contract).glob (c.legacy.envAbs t).glob (c.legacy.envAbs t).frame
            (c.legacy.envAbs t).initial.2 t.glob

/-- EXACT DRAFT DECLARATION FOR REVIEW, not the canonical goal.

V1 retains producer, decoder/association coverage and its allocation duties,
normal/return compatibility, both loop families and legacy PassCorrect. Richer
refinement additionally retains both directions at the new alphabet. The
full-domain and observation laws below are conclusions to prove, never supplied
as request exclusions. Every horizon is resource-ready, as in the original
horizon-only boundary; empty resource predicates cannot evade refinement.
No concrete parameters or inhabitant are provided. Full-state/ordinary-outcome
faithfulness and completeness of the allocation trace still require a concrete
reviewed boundary; these laws do not establish them merely by projection.

Semantic delta: new terminal exhaustion observation; independent Source
interpretation; full execution/resource admission and abstraction coherence; a new
positional Bound instead of claiming the frozen V2 Bound. The latter remains
an unchanged, separate pending obligation and is NOT implied by this draft.
-/
structure LowerLoopsCorrectContractV3Draft
    (spec : Specification)
    (rel : (E : Source.Env) → (C : Contract) → Simulation.StateRelation E C)
    (b : SemanticBoundary) (i : RawSourceInterpretation)
    (decode : Request → Option SourceProgram) : Prop where
  v1 : LowerLoopsCorrectContract b i decode
  fullDomain : FullDomain b
  admission : ∀ r, i.entry r ↔ r.Succeeds
  sourceExecutions : ∀ s e, (i.source s).allowed e
  targetExecutions : ∀ {C Γ} (p : Blk C Γ) e, (i.target p).allowed e
  sourceResources : ∀ s e n, (i.source s).behaviour.Ready e n
  targetResources : ∀ {C Γ} (p : Blk C Γ) e n, (i.target p).behaviour.Ready e n
  sourceProjection : ∀ s e n,
    forget ((spec.source s).observe e n e.result) = (i.source s).observe e n e.result
  targetProjection : ∀ {C Γ} (p : Blk C Γ) e n,
    forget ((spec.target p).observe e n (fun _ => p.2.run e)) =
      (i.target p).observe e n (fun _ => p.2.run e)
  sourceExhaustion : ∀ s e n,
    ((spec.source s).observe e n e.result).final = some .exhausted ↔ spec.exhausted s e n
  targetExhaustion : ∀ {C Γ} (p : Blk C Γ) e n,
    ((spec.target p).observe e n (fun _ => p.2.run e)).final = some .exhausted ↔
      p.2.run e = .error .exhausted
  initial : Simulation.InitialMatching rel decode
  relation : ∀ s {C Γ} (p : Blk C Γ), b.relates s p ↔
    ∃ m m' emb, SimulatesAt spec rel s p m m' emb
  bound : Bound spec rel i decode

end Solidity.Correctness.Lowering.Total.SemanticAdapter.DraftV3

/-! Annotation-preserving reviewed signatures. Local notation expands the existing
producer aliases without relocating them or importing the producer bridge.
These declarations retain the segment reference as an explicit review boundary;
no concrete association, recursive bridge or canonical binding is supplied. -/
namespace Solidity.Correctness.Lowering.Total.AnnotationInputProposal

open Solidity.Roadmap Solidity.Roadmap.G49Final
open SemanticAdapter.DraftV3

local notation "Input" => LoopExhaustionReference.Program
local notation "Env" => (fun a : LoopExhaustionReference.Program =>
  SourceExecution (LoopExhaustionReference.Program.erase a))
local notation "execute" => LoopExhaustionReference.execute

-- All fields are fixed review parameters, never existential choices of a proof.
-- No target program/state is an argument to Source execution or exhaustion.
structure Specification where
  source : (a : Input) → Policy (execute a)
  ordinary : (a : Input) → ObservationPolicy (execute a)
  target : {C : Contract} → {Γ : Ctx} → (p : Blk C Γ) →
    Policy (fun (t : State C Γ) (_ : Nat) => p.2.run t)
  associated : Request → Input → Prop
  relates : Input → {C : Contract} → {Γ : Ctx} → Blk C Γ → Prop

def Matches (spec : Specification) (a : Input) {C Γ Δ H}
    (rel : Simulation.StateRelation a.erase.env C)
    (m : Lowering.V07.ContextMap a.erase.before Γ)
    (m' : Lowering.V07.ContextMap a.erase.after Δ)
    (emb : Thin Γ Δ) (e : Env a) (n : Nat)
    (tgt : TRes (Out C H Δ)) : Prop :=
  match tgt with
  | .error .exhausted => LoopExhaustionReference.Exhausted (execute a e n)
  | _ => ¬ LoopExhaustionReference.Exhausted (execute a e n) ∧
      ∃ ordinary, LoopExhaustionReference.forget (execute a e n) = some ordinary ∧
        Simulation.Final rel m m' emb e.glob e.frame ordinary tgt

def SimulatesAt (spec : Specification)
    (rel : (E : Source.Env) → (C : Contract) → Simulation.StateRelation E C)
    (a : Input) {C Γ} (p : Blk C Γ)
    (m : Lowering.V07.ContextMap a.erase.before Γ)
    (m' : Lowering.V07.ContextMap a.erase.after p.1) (emb : Thin Γ p.1) : Prop :=
  ∀ (e : Env a) (t : State C Γ),
    m.Related ((rel a.erase.env C).val t.H) e.initial.1 t.env →
    (rel a.erase.env C).glob e.glob e.frame e.initial.2 t.glob →
    ∃ N, ∀ n, Matches spec a (rel a.erase.env C) m m' emb e (n + N) (p.2.run t)

-- Every associated annotation, not an existentially convenient annotation.
def InitialMatching (spec : Specification)
    (rel : (E : Source.Env) → (C : Contract) → Simulation.StateRelation E C) : Prop :=
  ∀ (r : Request) (a : Input), r.Succeeds → spec.associated r a →
    ∃ m : Lowering.V07.ContextMap a.erase.before r.context.ctx,
      Simulation.Positional m ∧ ∀ e : Env a, ∃ t : State r.contract r.context.ctx,
        m.Related ((rel a.erase.env r.contract).val t.H) e.initial.1 t.env ∧
        (rel a.erase.env r.contract).glob e.glob e.frame e.initial.2 t.glob

def Bound (spec : Specification)
    (rel : (E : Source.Env) → (C : Contract) → Simulation.StateRelation E C)
    (i : RawSourceInterpretation) : Prop :=
  ∀ (r : Request) o after parts (p : Blk r.contract r.context.ctx) a,
    spec.associated r a → r.pipeline o after parts p →
    ∃ m m' emb, Simulation.Positional m ∧ SimulatesAt spec rel a p m m' emb ∧
      ∃ c : CoupledRefinement (spec.ordinary a) (i.target p) (spec.source a) (spec.target p),
        ∀ t : State r.contract r.context.ctx,
          m.Related ((rel a.erase.env r.contract).val t.H)
            (c.legacy.envAbs t).initial.1 t.env ∧
          (rel a.erase.env r.contract).glob (c.legacy.envAbs t).glob
            (c.legacy.envAbs t).frame (c.legacy.envAbs t).initial.2 t.glob

-- Conclusions to prove for fixed, independently reviewed parameters. No field
-- may become a new per-request premise, input exclusion, or coverage axiom.
structure ProposedContract (spec : Specification)
    (rel : (E : Source.Env) → (C : Contract) → Simulation.StateRelation E C)
    (b : SemanticBoundary) (i : RawSourceInterpretation)
    (decode : Request → Option SourceProgram) : Prop where
  v1 : LowerLoopsCorrectContract b i decode
  fullDomain : FullDomain b
  admission : ∀ r, i.entry r ↔ r.Succeeds
  associationErasure : ∀ r s,
    i.associated r s ↔ ∃ a, spec.associated r a ∧ a.erase = s
  productionCoverage : ∀ r, r.Succeeds → ∃ a, spec.associated r a
  decoderAssociation : ∀ r s, r.Succeeds →
    (decode r = some s ↔ ∃ a, spec.associated r a ∧ a.erase = s)
  legacySourceExecutions : ∀ s e, (i.source s).allowed e
  legacySourceResources : ∀ s e n, (i.source s).behaviour.Ready e n
  sourceExecutions : ∀ a e, (spec.ordinary a).allowed e
  sourceResources : ∀ a e n, (spec.ordinary a).behaviour.Ready e n
  targetExecutions : ∀ {C Γ} (p : Blk C Γ) t, (i.target p).allowed t
  targetResources : ∀ {C Γ} (p : Blk C Γ) t n, (i.target p).behaviour.Ready t n
  legacyExecution : ∀ s (e : SourceExecution s) n,
    LoopExhaustionReference.forget
      (execute (LoopExhaustionReference.Program.ofSource s) e n) = some (e.result n)
  legacyPolicy : ∀ s (e : SourceExecution s) n,
    (spec.ordinary (LoopExhaustionReference.Program.ofSource s)).observe e n
      (execute (LoopExhaustionReference.Program.ofSource s) e) =
        (i.source s).observe e n e.result
  sourceProjection : ∀ a e n,
    forget ((spec.source a).observe e n (execute a e)) =
      (spec.ordinary a).observe e n (execute a e)
  targetProjection : ∀ {C Γ} (p : Blk C Γ) t n,
    forget ((spec.target p).observe t n (fun _ => p.2.run t)) =
      (i.target p).observe t n (fun _ => p.2.run t)
  sourceExhaustion : ∀ a e n,
    ((spec.source a).observe e n (execute a e)).final = some .exhausted ↔
      LoopExhaustionReference.Exhausted (execute a e n)
  targetExhaustion : ∀ {C Γ} (p : Blk C Γ) t n,
    ((spec.target p).observe t n (fun _ => p.2.run t)).final = some .exhausted ↔
      p.2.run t = .error .exhausted
  initial : InitialMatching spec rel
  relation : ∀ a {C Γ} (p : Blk C Γ), spec.relates a p ↔
    ∃ m m' emb, SimulatesAt spec rel a p m m' emb
  bound : Bound spec rel i

-- Explicit obligation ledger: the new contract does NOT imply frozen V2.
-- Retaining this separate conjunct is not a claim that it can be inhabited.
def RetainedObligations (spec : Specification)
    (rel : (E : Source.Env) → (C : Contract) → Simulation.StateRelation E C)
    (b : SemanticBoundary) (i : RawSourceInterpretation)
    (decode : Request → Option SourceProgram) : Prop :=
  LowerLoopsCorrectContractV2 rel b i decode ∧ ProposedContract spec rel b i decode

end Solidity.Correctness.Lowering.Total.AnnotationInputProposal

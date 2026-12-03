import Solidity.Source.ExecutionObservation
import Solidity.Source.AssumptionV2.Provenance
import Solidity.Semantics.ExecutionObservation
import Solidity.Correctness.Lowering.Total.Boundary
import Solidity.Correctness.Lowering.Total.SemanticAdapter
import Solidity.Correctness.Lowering.Total.LoopExhaustionReference

/-! Additive observation exports for the statement owner's adapter. These
observations recover actual executions exactly; they do not discharge decoding,
allocation, simulation or either direction of PassCorrect. The old policies
are recoverable projections, not claimed to be lossless. -/
namespace Solidity.Correctness.Lowering.Total.ExecutionObservation

abbrev SourceObservation (s : SourceProgram) :=
  Source.ExecutionObservation.Observation s.env s.before s.after

/-- The full horizon family, with no restriction on execution inputs. -/
def source {s : SourceProgram} (e : SourceExecution s) (n : Nat) : SourceObservation s :=
  Source.ExecutionObservation.family e.result n

noncomputable def target {C Γ} (p : Blk C Γ) (e : State C Γ) :
    Solidity.ExecutionObservation.Observation C e.H p.1 :=
  Solidity.ExecutionObservation.execute p.2 e

theorem source_result {s : SourceProgram} (e : SourceExecution s) (n : Nat) :
    (source e n).result = e.result n := Source.ExecutionObservation.result_observe _

theorem target_result {C Γ} (p : Blk C Γ) (e : State C Γ) :
    (target p e).result = p.2.run e := Solidity.ExecutionObservation.execute_result _ _

/-- Any predicate on both actual results transports without erasing a field.
In particular this transports the frozen Simulation.Final, with all its limits. -/
theorem relation_iff {s : SourceProgram} {C Γ} (p : Blk C Γ)
    (e : SourceExecution s) (t : State C Γ) (n : Nat)
    (R : SourceResult s → TRes (Out C t.H p.1) → Prop) :
    R (source e n).result (target p t).result ↔ R (e.result n) (p.2.run t) := by
  rw [source_result, target_result]

/-- Compatibility projection to the unchanged Source policy; the lossless
family remains available separately, including every timeout state. -/
theorem source_policy {s : SourceProgram} (e : SourceExecution s) (n : Nat) :
    Observe.silent (Observe.first (fun m => Observe.sourceOutcome (source e m).result.1) n) =
      (Observe.source s).observe e n e.result := rfl

theorem target_policy {C Γ} (p : Blk C Γ) (e : State C Γ) (n : Nat) :
    Observe.silent (Observe.targetOutcome (target p e).result) =
      (Observe.target p).observe e n (fun _ => p.2.run e) := rfl

/-- The frozen final matching predicate read through lossless observations.
This preserves its existing exclusions, including its refusal of exhaustion;
it does not assert that observation fidelity supplies a simulation. -/
def Matches {s : SourceProgram} {C Γ Δ H}
    (rel : Simulation.StateRelation s.env C) (m : Lowering.V07.ContextMap s.before Γ)
    (m' : Lowering.V07.ContextMap s.after Δ) (emb : Thin Γ Δ)
    (G : Source.Glob s.env) (F : Source.Fr) (src : SourceObservation s)
    (tgt : Solidity.ExecutionObservation.Observation C H Δ) : Prop :=
  Simulation.Final rel m m' emb G F src.result tgt.result

/-- The actual full horizon family, at precisely the original admission and
initial-state premises and with the original eventual matching quantifiers. -/
def SimulatesAt (rel : (E : Source.Env) → (C : Contract) → Simulation.StateRelation E C)
    (s : SourceProgram) {C Γ} (p : Blk C Γ)
    (m : Lowering.V07.ContextMap s.before Γ) (m' : Lowering.V07.ContextMap s.after p.1)
    (emb : Thin Γ p.1) : Prop :=
  ∀ (e : SourceExecution s) (t : State C Γ), Observe.Admitted e →
    m.Related ((rel s.env C).val t.H) e.initial.1 t.env →
    (rel s.env C).glob e.glob e.frame e.initial.2 t.glob →
    ∃ N, ∀ n, Matches (rel s.env C) m m' emb e.glob e.frame (source e (n + N)) (target p t)

/-- Observation matching is exactly the unchanged actual-execution simulation. -/
theorem simulatesAt_iff {rel s C Γ} {p : Blk C Γ} {m m' emb} :
    SimulatesAt rel s p m m' emb ↔ Simulation.SimulatesAt rel s p m m' emb := Iff.rfl

/-- Adapter bridge for the complete frozen V2 contract. The entire V1 contract
is retained verbatim: producer, coverage, allocation, both loop families and
PassCorrect (including need_ok, back, environment soundness/onto and all resource
and guard fields). Initial matching and positional binding also remain. This
is an equivalence of obligations, not an inhabitant of either contract. -/
theorem contractV2_iff_observed
    (rel : (E : Source.Env) → (C : Contract) → Simulation.StateRelation E C)
    (b : SemanticBoundary) (i : RawSourceInterpretation) (decode : Request → Option SourceProgram) :
    LowerLoopsCorrectContractV2 rel b i decode ↔
      LowerLoopsCorrectContract b i decode ∧ Simulation.InitialMatching rel decode ∧
      (∀ (r : Request) o after parts (program : Blk r.contract r.context.ctx) s,
        decode r = some s → r.pipeline o after parts program →
        ∃ m m' emb, Simulation.Positional m ∧ SimulatesAt rel s program m m' emb) := by
  unfold LowerLoopsCorrectContractV2 Simulation.Bound
  simp only [simulatesAt_iff]

end Solidity.Correctness.Lowering.Total.ExecutionObservation

namespace Solidity.Correctness.Lowering.Total.AnnotationInputProposal

/-- H4176 input aliases, retaining annotations and every actual execution input.
The adapter uses local expansions of these unchanged public aliases. -/
abbrev Input := LoopExhaustionReference.Program
abbrev Env (a : Input) := SourceExecution a.erase
abbrev execute (a : Input) := LoopExhaustionReference.execute a

/-- A leading literal-true annotation has the same complete legacy result
at the next horizon. Every result and state field survives, including finite timeout,
failure, loops and calls; all runtime inputs remain arbitrary. -/
theorem true_legacy_result (s : SourceProgram) (label : String)
    (e : SourceExecution s) (n : Nat) :
    execute ((LoopExhaustionReference.Program.ofSource s).assume label (.bool true))
      e (n + 1) = LoopExhaustionReference.inject (e.result n) := by
  cases n <;> cases e with
  | mk G F nps ph initial plan known => cases known <;> rfl

/-- The ordinary projection of the true wrapper is the complete actual Source
result at the preceding horizon, with no termination or admission premise. -/
theorem true_legacy_forget (s : SourceProgram) (label : String)
    (e : SourceExecution s) (n : Nat) :
    LoopExhaustionReference.forget (execute
      ((LoopExhaustionReference.Program.ofSource s).assume label (.bool true)) e (n + 1)) =
        some (e.result n) := by
  rw [true_legacy_result, LoopExhaustionReference.forget_inject]

open Source.AssumptionV2 in
/-- The actual closed recursive legacy family and the true-annotated reference
have the same complete ordinary projection, at their respective horizons.
Every runtime input and structural path is retained; no callback premise is added. -/
theorem recursive_legacy_true_projection (s : SourceProgram) (label : String)
    (e : SourceExecution s) (n : Nat) (path bodyPath modsPath : List Nat)
    (calls : List Source.Decl) :
    AM.forget (((family e.glob (Program.legacy e.glob.prog) e.plan n).items
      e.frame e.calldataKnown path calls e.nps
      (e.placeholder.map (fun p => Continuation.ofSource p bodyPath modsPath calls))
      (.legacy s.items) e.initial.1).run (.nil, e.initial.2)) =
        LoopExhaustionReference.forget (execute
          ((LoopExhaustionReference.Program.ofSource s).assume label (.bool true)) e (n + 1)) := by
  rw [true_legacy_forget]
  exact family_items_legacy_forget e.glob e.frame n e.nps e.placeholder e.plan
    e.calldataKnown path bodyPath modsPath calls s.items e.initial.1 (.nil, e.initial.2)

/-- Ordinary matching through a true annotation uses exactly the unchanged
Final relation and actual execution result. This does not prove simulation. -/
theorem true_legacy_final_iff (s : SourceProgram) (label : String)
    (e : SourceExecution s) (n : Nat) {C Γ Δ H}
    (rel : Simulation.StateRelation s.env C)
    (m : Lowering.V07.ContextMap s.before Γ) (m' : Lowering.V07.ContextMap s.after Δ)
    (emb : Thin Γ Δ) (tgt : TRes (Out C H Δ)) :
    (∃ ordinary, LoopExhaustionReference.forget (execute
        ((LoopExhaustionReference.Program.ofSource s).assume label (.bool true)) e (n + 1)) =
          some ordinary ∧ Simulation.Final (s := s) rel m m' emb e.glob e.frame ordinary tgt) ↔
      Simulation.Final (s := s) rel m m' emb e.glob e.frame (e.result n) tgt := by
  rw [true_legacy_forget]
  constructor
  · rintro ⟨ordinary, eq, matched⟩
    cases Option.some.inj eq
    exact matched
  · intro matched
    exact ⟨_, rfl, matched⟩

/-- Actual H4176 matching through a true annotation is exactly frozen Final
at the preceding horizon, including the exhausted-target case. No Source input,
policy faithfulness, termination or matching premise is assumed. -/
theorem true_legacy_matches_iff (spec : Specification) (s : SourceProgram) (label : String)
    (e : SourceExecution s) (n : Nat) {C Γ Δ H}
    (rel : Simulation.StateRelation s.env C)
    (m : Lowering.V07.ContextMap s.before Γ) (m' : Lowering.V07.ContextMap s.after Δ)
    (emb : Thin Γ Δ) (tgt : TRes (Out C H Δ)) :
    Matches spec ((LoopExhaustionReference.Program.ofSource s).assume label (.bool true))
      rel m m' emb e (n + 1) tgt ↔
        Simulation.Final (s := s) rel m m' emb e.glob e.frame (e.result n) tgt := by
  have noRefusal : ¬ LoopExhaustionReference.Exhausted (execute
      ((LoopExhaustionReference.Program.ofSource s).assume label (.bool true)) e (n + 1)) := by
    intro refused
    have noOrdinary := (LoopExhaustionReference.forget_none_iff_exhausted _).mpr refused
    rw [true_legacy_forget] at noOrdinary
    cases noOrdinary
  have ordinary := true_legacy_final_iff s label e n rel m m' emb tgt
  cases tgt with
  | ok out =>
    exact ⟨fun h => ordinary.mp h.2, fun h => ⟨noRefusal, ordinary.mpr h⟩⟩
  | error halt =>
    cases halt <;> try exact ⟨fun h => ordinary.mp h.2, fun h => ⟨noRefusal, ordinary.mpr h⟩⟩
    have reject : ¬ Simulation.Final (s := s) rel m m' emb e.glob e.frame
        (e.result n) (.error .exhausted : TRes (Out C H Δ)) := by
      rcases e.result n with ⟨result, state⟩
      cases result with
      | ok out => cases out <;> exact id
      | error halt =>
        cases halt with
        | revert data =>
          cases data <;> simp only [Simulation.Final, THalt.ofData, reduceCtorEq,
            false_and, or_self, not_false_eq_true]
        | stuck _ => exact id
        | timeout => exact id
    exact ⟨fun h => (noRefusal h).elim, fun h => (reject h).elim⟩

/-- A true annotated empty program completes with its entire original state,
for arbitrary runtime plan, calldata knowledge, placeholder and later horizon. -/
theorem true_nil_result {E R M k Γ} (label : String)
    (e : Env ⟨E, R, M, k, Γ, Γ, .assume label (.bool true) (.legacy .nil)⟩)
    (n : Nat) :
    execute ⟨E, R, M, k, Γ, Γ, .assume label (.bool true) (.legacy .nil)⟩ e (n + 2) =
      LoopExhaustionReference.inject (.ok (.normal e.initial.1), (.nil, e.initial.2)) := by
  cases e with
  | mk G F nps ph initial plan known => cases known <;> rfl

/-- Auxiliary ordinary correspondence, computed from both actual executions.
Only the existing initial local/global relation is required; no matching or
association premise is assumed. This is not the all-associated Bound theorem. -/
theorem true_nil_final {E R M k Γ C Δ} (label : String)
    (e : Env ⟨E, R, M, k, Γ, Γ, .assume label (.bool true) (.legacy .nil)⟩)
    (t : State C Δ) (rel : Simulation.StateRelation E C)
    (m : Lowering.V07.ContextMap Γ Δ)
    (locals : m.Related (rel.val t.H) e.initial.1 t.env)
    (globals : rel.glob e.glob e.frame e.initial.2 t.glob) (n : Nat) :
    ∃ ordinary, LoopExhaustionReference.forget
        (execute ⟨E, R, M, k, Γ, Γ, .assume label (.bool true) (.legacy .nil)⟩ e (n + 2)) =
          some ordinary ∧
      Simulation.Final (s := ⟨E, R, M, k, Γ, Γ, .nil⟩) rel m m Thin.refl
        e.glob e.frame ordinary ((Prog.nil : Prog C Δ Δ).run t) := by
  rw [true_nil_result, LoopExhaustionReference.forget_inject]
  exact ⟨_, rfl, locals, globals⟩

/-- Actual `revert()` under a true annotation retains the complete Source state.
The six-step horizon includes the guard, statement, builtin and empty arguments. -/
theorem true_revert_result {E R M k Γ} (label : String)
    (e : Env ⟨E, R, M, k, Γ, Γ,
      .assume label (.bool true) (.legacy (.stmt (.expr (.builtin .revert .nil rfl)) .nil))⟩)
    (n : Nat) :
    execute ⟨E, R, M, k, Γ, Γ,
      .assume label (.bool true) (.legacy (.stmt (.expr (.builtin .revert .nil rfl)) .nil))⟩ e (n + 6) =
      LoopExhaustionReference.inject (.error (.revert []), (.nil, e.initial.2)) := by
  cases e with
  | mk G F nps ph initial plan known => cases known <;> rfl

/-- The retained initial and bound obligations force an actual matching target
state for every Source execution of every associated successful request.
Positional uniqueness joins their independently quantified context maps. -/
theorem ProposedContract.execution_witness {spec : Specification}
    {rel : (E : Source.Env) → (C : Contract) → Simulation.StateRelation E C}
    {b : SemanticBoundary} {i : RawSourceInterpretation} {decode : Request → Option SourceProgram}
    (h : ProposedContract spec rel b i decode) (r : Request) o after parts
    (p : Blk r.contract r.context.ctx) (a : Input)
    (associated : spec.associated r a) (pipeline : r.pipeline o after parts p) (e : Env a) :
    ∃ (m : Lowering.V07.ContextMap a.erase.before r.context.ctx)
      (m' : Lowering.V07.ContextMap a.erase.after p.1) (emb : Thin r.context.ctx p.1)
      (t : State r.contract r.context.ctx) (N : Nat),
      Simulation.Positional m ∧
      m.Related ((rel a.erase.env r.contract).val t.H) e.initial.1 t.env ∧
      (rel a.erase.env r.contract).glob e.glob e.frame e.initial.2 t.glob ∧
      ∀ n, Matches spec a (rel a.erase.env r.contract) m m' emb e (n + N) (p.2.run t) := by
  obtain ⟨mi, hi, initial⟩ := h.initial r a ⟨o, after, parts, p, pipeline⟩ associated
  obtain ⟨m, m', emb, hm, sim, _⟩ := h.bound r o after parts p a associated pipeline
  cases Simulation.Positional.unique hi hm
  obtain ⟨t, locals, globals⟩ := initial e
  obtain ⟨N, matched⟩ := sim e t locals globals
  exact ⟨mi, m', emb, t, N, hi, locals, globals, matched⟩

private theorem ordinary_snapshot {E Γ Δ} (r : LoopExhaustionReference.Result E Γ Δ) :
    LoopExhaustionReference.forget r =
      (match (LoopExhaustionReference.snapshot r).1 with
      | .ok value => some (.ok value, (LoopExhaustionReference.snapshot r).2)
      | .error (.inl why) => some (.error why, (LoopExhaustionReference.snapshot r).2)
      | .error (.inr _) => none) := by
  rcases r with ⟨result, state⟩
  cases result with
  | ok _ => rfl
  | error why => cases why <;> rfl

/-- Actual ordinary completion preserves the complete result and post-state
at every greater horizon, including stuck and revert results. Only finite
Source timeout is excluded; no matching, admission or policy premise is used. -/
theorem ordinary_stable (a : Input) (e : Env a) {n m : Nat}
    {ordinary : SourceResult a.erase}
    (observed : LoopExhaustionReference.forget (execute a e n) = some ordinary)
    (done : ordinary.1 ≠ .error .timeout) (more : n ≤ m) :
    LoopExhaustionReference.forget (execute a e m) = some ordinary := by
  rcases LoopExhaustionReference.run_below e.glob e.frame n m e.nps e.placeholder
    a.items e.initial.1 (.nil, e.initial.2) e.plan e.calldataKnown [] more with timeout | stable
  · change (execute a e n).1 = .error (.source .timeout) at timeout
    simp only [LoopExhaustionReference.forget, timeout] at observed
    have same := Option.some.inj observed
    exact (done (congrArg Prod.fst same).symm).elim
  · change LoopExhaustionReference.snapshot (execute a e n) =
      LoopExhaustionReference.snapshot (execute a e m) at stable
    rw [ordinary_snapshot] at observed ⊢
    rw [← stable]
    exact observed

/-- A completed ordinary result and actual refusal cannot occur at different
horizons of the same annotated execution. Initial inputs, annotations and plan
are fixed; finite timeout alone gives no such exclusion. -/
theorem ordinary_never_refused (a : Input) (e : Env a) {n : Nat}
    {ordinary : SourceResult a.erase}
    (observed : LoopExhaustionReference.forget (execute a e n) = some ordinary)
    (done : ordinary.1 ≠ .error .timeout) (m : Nat) :
    ¬ LoopExhaustionReference.Exhausted (execute a e m) := by
  intro refused
  have later := ordinary_stable a e observed done (Nat.le_max_left n m)
  have refusal := LoopExhaustionReference.exhausted_mono a e (Nat.le_max_right n m) refused
  have absent := (LoopExhaustionReference.forget_none_iff_exhausted _).mpr refusal
  rw [later] at absent
  cases absent

/-- A bounded additive decoding case, not an admission predicate. Requests
outside this case keep the old decoder result and its unresolved coverage gaps. -/
def emptyScopeCase (r : Request) : Bool :=
  r.callee.isNone && r.input.returnSlots.isNone && r.input.scope.overflow.isNone &&
    r.input.raw.isEmpty

/-- The actual empty Source program retains the decoded context/locals and
request arithmetic-scope index. No lowered output or target execution is read. -/
def emptyScopeSource (r : Request) (C : Source.Ctx) (L : List (String × Source.STy)) :
    SourceProgram :=
  ⟨C.env, C.rets, C.inModifier, ⟨false, r.input.scope.unchecked⟩,
    Source.tysOf L, Source.tysOf L, .nil⟩

/-- Candidate repair for the unchecked-empty gap of `Solidity.Goals.lowerLoopsCorrect`. Every existing
stage-1 success takes priority, unchanged. This is neither a complete decoder
nor its final binding; context/local gaps and all other obligations remain. -/
def decodeWithEmptyScope (r : Request) : Option SourceProgram :=
  match Decode.decode r with
  | some s => some s
  | none => if emptyScopeCase r then do
      let C ← Decode.context r
      let L ← Decode.locals r.input.before.locals.1
      pure (emptyScopeSource r C L)
    else none

/-- The additive candidate preserves every existing successful decode exactly. -/
theorem decodeWithEmptyScope_preserves {r : Request} {s : SourceProgram}
    (old : Decode.decode r = some s) : decodeWithEmptyScope r = some s := by
  simp only [decodeWithEmptyScope, old]

/-- Exact new decoding frontier: no unsupported metadata is silently ignored,
and both original context and local decoding must succeed. -/
theorem decodeWithEmptyScope_new {r : Request} {s : SourceProgram}
    (missing : Decode.decode r = none) :
    decodeWithEmptyScope r = some s ↔ emptyScopeCase r = true ∧
      ∃ C L, Decode.context r = some C ∧ Decode.locals r.input.before.locals.1 = some L ∧
        emptyScopeSource r C L = s := by
  simp only [decodeWithEmptyScope, missing]
  cases hc : emptyScopeCase r <;> cases hctx : Decode.context r <;>
    cases hlocals : Decode.locals r.input.before.locals.1 <;>
    simp [hc, hctx, hlocals]

/-- Empty decoded execution preserves the complete initial locals and state
for every actual runtime input, in either arithmetic scope. -/
theorem emptyScopeSource_result (r : Request) (C : Source.Ctx) (L : List (String × Source.STy))
    (e : SourceExecution (emptyScopeSource r C L)) (n : Nat) :
    e.result (n + 1) = (.ok (.normal e.initial.1), (.nil, e.initial.2)) := by
  cases e <;> rfl

/-- Actual empty Source/model executions match for every related initial pair
and all runtime inputs. This local correspondence supplies no production
association, initial-totality witness, policy or full Bound certificate. -/
theorem emptyScopeSource_simulates (r : Request) (ctx : Source.Ctx)
    (L : List (String × Source.STy)) (spec : Specification)
    (rel : (E : Source.Env) → (C : Contract) → Simulation.StateRelation E C)
    {C Γ} (m : Lowering.V07.ContextMap (Source.tysOf L) Γ) :
    SimulatesAt spec rel (LoopExhaustionReference.Program.ofSource (emptyScopeSource r ctx L))
      (⟨Γ, .nil⟩ : Blk C Γ) m m Thin.refl := by
  intro e t locals globals
  refine ⟨1, fun n => ?_⟩
  change ¬ LoopExhaustionReference.Exhausted (LoopExhaustionReference.execute _ e (n + 1)) ∧
    ∃ ordinary, LoopExhaustionReference.forget (LoopExhaustionReference.execute _ e (n + 1)) =
      some ordinary ∧ Simulation.Final _ m m Thin.refl e.glob e.frame ordinary
        ((.nil : Prog C Γ Γ).run t)
  rw [LoopExhaustionReference.execute_ofSource, emptyScopeSource_result,
    LoopExhaustionReference.forget_inject]
  refine ⟨?_, _, rfl, locals, globals⟩
  rintro ⟨receipt, impossible⟩
  cases impossible

/-- A partial Source-controlled association candidate for the empty-input case
of `Solidity.Goals.lowerLoopsCorrect`. Exact annotated identity is selected from
request syntax/context/locals alone. This is not the full admitted association. -/
def EmptyScopeAssociated (r : Request) (a : Input) : Prop :=
  emptyScopeCase r = true ∧ ∃ ctx L,
    Decode.context r = some ctx ∧ Decode.locals r.input.before.locals.1 = some L ∧
      a = LoopExhaustionReference.Program.ofSource (emptyScopeSource r ctx L)

/-- The selected annotation is unique, not merely unique up to erasure. -/
theorem EmptyScopeAssociated.unique {r : Request} {a b : Input}
    (ha : EmptyScopeAssociated r a) (hb : EmptyScopeAssociated r b) : a = b := by
  obtain ⟨_, ctx, L, hc, hl, rfl⟩ := ha
  obtain ⟨_, ctx', L', hc', hl', rfl⟩ := hb
  have ec := Option.some.inj (hc.symm.trans hc')
  have el := Option.some.inj (hl.symm.trans hl')
  cases ec; cases el; rfl

/-- On the new decoder frontier, association yields the exact decoded erasure.
No pipeline success or target observation chooses the annotation. -/
theorem EmptyScopeAssociated.decode_new {r : Request} {a : Input}
    (ha : EmptyScopeAssociated r a) (missing : Decode.decode r = none) :
    decodeWithEmptyScope r = some a.erase := by
  obtain ⟨hc, ctx, L, hctx, hl, rfl⟩ := ha
  exact (decodeWithEmptyScope_new missing).mpr ⟨hc, ctx, L, hctx, hl, rfl⟩

/-- Every newly decoded empty Source result has an exactly selected annotated
input. This coverage statement is restricted to the additive fallback frontier. -/
theorem emptyScopeAssociated_new_iff {r : Request} {s : SourceProgram}
    (missing : Decode.decode r = none) :
    (∃ a, EmptyScopeAssociated r a ∧ a.erase = s) ↔
      decodeWithEmptyScope r = some s := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ha.decode_new missing
  · intro decoded
    obtain ⟨hc, ctx, L, hctx, hl, rfl⟩ := (decodeWithEmptyScope_new missing).mp decoded
    exact ⟨_, ⟨hc, ctx, L, hctx, hl, rfl⟩, rfl⟩

/-- Selected empty inputs cannot refuse at any horizon, including zero, for
EVERY actual runtime input. This follows from execution, not assumed matching. -/
theorem EmptyScopeAssociated.never_refused {r : Request} {a : Input}
    (ha : EmptyScopeAssociated r a) (e : Env a) (n : Nat) :
    ¬ LoopExhaustionReference.Exhausted (execute a e n) := by
  obtain ⟨_, ctx, L, _, _, rfl⟩ := ha
  have ordinary := LoopExhaustionReference.legacy_compatibility
    (emptyScopeSource r ctx L) e n
  intro refused
  have absent := (LoopExhaustionReference.forget_none_iff_exhausted _).mpr refused
  rw [ordinary] at absent
  cases absent

/-- Equal erasure does not permit inserting an assumption into the selected
input. Annotation identity is part of association even for a true guard. -/
theorem emptyScopeAssociated_not_assume (r : Request) (a : Input) (label : String)
    (guard : Source.RExpr a.env a.before .bool) :
    ¬ EmptyScopeAssociated r (a.assume label guard) := by
  rintro ⟨_, ctx, L, _, _, eq⟩
  have distinct := congrArg (fun p : Input => match p.items with
    | .legacy _ => true
    | _ => false) eq
  cases distinct

/-- Every actual caller pipeline with empty raw syntax places the intrinsic
empty program, independently of locals, memo, return slots and scope metadata.
This equation supplies a compiler endpoint for `Solidity.Goals.lowerLoopsCorrect`,
not decoder coverage or a semantic admission restriction. -/
theorem empty_pipeline_program {r : Request} {o after parts p}
    (caller : r.callee = none) (empty : r.input.raw = [])
    (pipeline : r.pipeline o after parts p) : p = ⟨r.context.ctx, .nil⟩ := by
  letI : FreshNames := r.input.names
  obtain ⟨produced, elaborated, placed⟩ := pipeline
  simp only [Request.success, caller, SuccessfulProductionRun, empty] at produced
  rw [lowerLoops, lowerList.eq_def] at produced
  have raw : o.raw = [] :=
    (congrArg (fun x => x.1.1) (Except.ok.inj produced)).symm
  rw [raw, elabStmtsP_nil] at elaborated
  have noParts : parts = [] :=
    (congrArg (fun x => x.1.1) (Except.ok.inj elaborated)).symm
  rw [noParts] at placed
  exact (Except.ok.inj placed).symm

/-- Every actual pipeline of a Source-selected empty input has local
correspondence. All runtime inputs remain quantified inside SimulatesAt;
related initial pairs are its existing premises, not a totality certificate. -/
theorem EmptyScopeAssociated.pipeline_simulates {r : Request} {a : Input}
    (selected : EmptyScopeAssociated r a) (spec : Specification)
    (rel : (E : Source.Env) → (C : Contract) → Simulation.StateRelation E C)
    (m : Lowering.V07.ContextMap a.erase.before r.context.ctx)
    {o after parts p} (pipeline : r.pipeline o after parts p) :
    ∃ m' emb, SimulatesAt spec rel a p m m' emb := by
  obtain ⟨frontier, ctx, L, _, _, rfl⟩ := selected
  simp only [emptyScopeCase, Bool.and_eq_true, Option.isNone_iff_eq_none,
    List.isEmpty_iff] at frontier
  have hp := empty_pipeline_program frontier.1.1.1 frontier.2 pipeline
  subst p
  exact ⟨m, Thin.refl, emptyScopeSource_simulates r ctx L spec rel m⟩

/-- Actual empty caller pipeline existence, retaining arbitrary metadata and
both complete checker-state layers; no totalized elaborator is assumed. -/
theorem empty_caller_pipeline (r : Request) (caller : r.callee = none)
    (empty : r.input.raw = []) :
    r.pipeline ⟨[], r.input.before⟩ r.input.before [] ⟨r.context.ctx, .nil⟩ := by
  letI : FreshNames := r.input.names
  refine ⟨?_, ?_, rfl⟩
  · simp only [Request.success, caller, SuccessfulProductionRun, empty]
    rw [lowerLoops, lowerList.eq_def]
    rfl
  · simp only [Request.elabScope, Request.elabState, caller]
    rw [elabStmtsP_nil]
    rfl

/-- Additive annotated decoder for empty caller syntax toward
`Solidity.Goals.lowerLoopsCorrect`. Return slots and overflow overrides need no
operation-level interpretation for nil; actual context/local decoding remains
mandatory. This partial candidate does not change any existing decoder. -/
def decodeEmptyCaller (r : Request) : Option Input :=
  if r.callee.isNone && r.input.raw.isEmpty then do
    let ctx ← Decode.context r
    let L ← Decode.locals r.input.before.locals.1
    pure (LoopExhaustionReference.Program.ofSource (emptyScopeSource r ctx L))
  else none

/-- Exact Source-controlled selection frontier, retaining annotated identity.
No pipeline receipt or target behavior is used to select the Source input. -/
theorem decodeEmptyCaller_eq_some {r : Request} {a : Input} :
    decodeEmptyCaller r = some a ↔ r.callee = none ∧ r.input.raw = [] ∧
      ∃ ctx L, Decode.context r = some ctx ∧
        Decode.locals r.input.before.locals.1 = some L ∧
        a = LoopExhaustionReference.Program.ofSource (emptyScopeSource r ctx L) := by
  cases hc : r.callee <;> cases hr : r.input.raw <;>
    cases hctx : Decode.context r <;> cases hl : Decode.locals r.input.before.locals.1 <;>
    simp [decodeEmptyCaller, hc, hr, hctx, hl, eq_comm]

/-- Every previously selected empty input is retained exactly; this extends
the partial association without replacing it or closing full coverage. -/
theorem EmptyScopeAssociated.decodeEmptyCaller {r : Request} {a : Input}
    (selected : EmptyScopeAssociated r a) : decodeEmptyCaller r = some a := by
  obtain ⟨frontier, ctx, L, hctx, hl, eq⟩ := selected
  simp only [emptyScopeCase, Bool.and_eq_true, Option.isNone_iff_eq_none,
    List.isEmpty_iff] at frontier
  exact decodeEmptyCaller_eq_some.mpr ⟨frontier.1.1.1, frontier.2, ctx, L, hctx, hl, eq⟩

/-- Every selected annotated input matches every actual empty caller pipeline
locally, with all runtime inputs and the existing related-pair premises intact.
No positional initial-totality or coupled-refinement certificate is supplied. -/
theorem decodeEmptyCaller_simulates {r : Request} {a : Input}
    (selected : decodeEmptyCaller r = some a) (spec : Specification)
    (rel : (E : Source.Env) → (C : Contract) → Simulation.StateRelation E C)
    (m : Lowering.V07.ContextMap a.erase.before r.context.ctx)
    {o after parts p} (pipeline : r.pipeline o after parts p) :
    ∃ m' emb, SimulatesAt spec rel a p m m' emb := by
  obtain ⟨caller, empty, ctx, L, _, _, rfl⟩ := decodeEmptyCaller_eq_some.mp selected
  have hp := empty_pipeline_program caller empty pipeline
  subst p
  exact ⟨m, Thin.refl, emptyScopeSource_simulates r ctx L spec rel m⟩

/-- Decoded legacy inputs cannot refuse at any horizon for any actual runtime
input. Timeout at zero is included and is not identified with exhaustion. -/
theorem decodeEmptyCaller_never_refused {r : Request} {a : Input}
    (selected : decodeEmptyCaller r = some a) (e : Env a) (n : Nat) :
    ¬ LoopExhaustionReference.Exhausted (execute a e n) := by
  obtain ⟨_, _, ctx, L, _, _, rfl⟩ := decodeEmptyCaller_eq_some.mp selected
  have ordinary := LoopExhaustionReference.legacy_compatibility (emptyScopeSource r ctx L) e n
  intro refused
  have absent := (LoopExhaustionReference.forget_none_iff_exhausted _).mpr refused
  rw [ordinary] at absent
  cases absent

/-- The selected Source locals supply a positional map and related model
locals for EVERY heap and actual Source locals. This closes only the locals
component toward `Solidity.Goals.lowerLoopsCorrect`; no global/frame admission
premise or complete initial target-state witness is introduced. -/
theorem decodeEmptyCaller_locals_matching {r : Request} {a : Input}
    (selected : decodeEmptyCaller r = some a) :
    ∃ m : Lowering.V07.ContextMap a.erase.before r.context.ctx,
      Simulation.Positional m ∧
      ∀ (H : HTy) (ls : Source.Locals a.env.layout a.before),
        ∃ env : TEnv r.contract H r.context.ctx,
          m.Related (Relation.val a.env r.contract H) ls env := by
  obtain ⟨caller, _, ctx, L, _, hL, rfl⟩ := decodeEmptyCaller_eq_some.mp selected
  obtain ⟨contract, input, callee⟩ := r
  dsimp only at caller
  subst callee
  obtain ⟨ps, hs, hm⟩ := Simulation.locals_primitive _ _ hL
  have key : ∀ {srcΓ : Source.RCtx} {Γ : Ctx},
      srcΓ = Source.Agreement.sourceContext ps → Γ = Source.Agreement.modelContext ps →
      ∃ m : Lowering.V07.ContextMap srcΓ Γ, Simulation.Positional m ∧
        ∀ (H : HTy) (ls : Source.Locals ctx.env.layout srcΓ),
          ∃ env : TEnv contract H Γ, m.Related (Relation.val ctx.env contract H) ls env := by
    intro srcΓ Γ e e'
    subst e e'
    exact ⟨Simulation.primitiveMap ps, Simulation.primitiveMap_positional ps,
      fun H ls => Simulation.locals_onto _ _ H ps ls⟩
  exact key hs (hm input.names)

/-- One actual positional witness serves both local-value totality and EVERY
pipeline simulation of the selected input. No context map is assumed by the
caller. Local values and simulation both use the existing stage-1 relation;
its global-state obstruction and coupled refinement remain open. -/
theorem decodeEmptyCaller_positional_pipelines {r : Request} {a : Input}
    (selected : decodeEmptyCaller r = some a) (spec : Specification) :
    ∃ m : Lowering.V07.ContextMap a.erase.before r.context.ctx,
      Simulation.Positional m ∧
      (∀ (H : HTy) (ls : Source.Locals a.env.layout a.before),
        ∃ env : TEnv r.contract H r.context.ctx,
          m.Related (Relation.val a.env r.contract H) ls env) ∧
      ∀ o after parts p, r.pipeline o after parts p →
        ∃ m' emb, SimulatesAt spec loopRel a p m m' emb := by
  obtain ⟨m, positional, locals⟩ := decodeEmptyCaller_locals_matching selected
  exact ⟨m, positional, locals, fun _ _ _ _ pipeline =>
    decodeEmptyCaller_simulates selected spec loopRel m pipeline⟩

/-- Actual execution has no successful exit at any horizon or incoming state.
All ordinary control exits, full post-states and refusal-origin paths are quantified. -/
def NoSuccessfulRun {E R M k Γ Δ} (G : Source.Glob E) (F : Source.Fr) (nps : Nat)
    (ph : Option (Source.Ph E)) (code : LoopExhaustionReference.Items E R M k Γ Δ)
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool) : Prop :=
  ∀ n (locals : Source.Locals E.layout Γ)
    (state : Source.Locals E.layout [] × Source.St E) (path : List Nat)
    (out : Source.Out E.layout Γ Δ) (after : Source.Locals E.layout [] × Source.St E),
    LoopExhaustionReference.run G F n nps ph code locals state plan known path ≠ (.ok out, after)

/-- An assumption preserves non-success of its continuation at every incoming
state. The true branch uses the actual guard post-state, without purity. -/
theorem noSuccessfulRun_assume {E R M k Γ Δ} {G : Source.Glob E} {F : Source.Fr}
    {nps : Nat} {ph : Option (Source.Ph E)}
    {rest : LoopExhaustionReference.Items E R M k Γ Δ}
    {plan : Source.FailureExecution.RuntimePlan} {known : Bool}
    (child : NoSuccessfulRun G F nps ph rest plan known)
    (label : String) (guard : Source.RExpr E Γ .bool) :
    NoSuccessfulRun G F nps ph (.assume label guard rest) plan known := by
  intro n locals state path out after
  cases n with
  | zero => intro h; cases h
  | succ n =>
    cases observed : (LoopExhaustionReference.guardRun G F n guard plan known).run
        (locals, state.2) with
    | mk result next =>
      rcases next with ⟨nextLocals, nextState⟩
      cases result with
      | error why =>
        rw [LoopExhaustionReference.assume_failure G F n nps ph label guard rest locals state
          plan known path why (nextLocals, nextState) observed]
        intro h; cases h
      | ok accepted =>
        cases accepted with
        | false =>
          rw [LoopExhaustionReference.assume_false G F n nps ph label guard rest locals state
            plan known path (nextLocals, nextState) observed]
          intro h; cases h
        | true =>
          rw [LoopExhaustionReference.assume_true G F n nps ph label guard rest locals state
            plan known path (nextLocals, nextState) observed]
          exact child n nextLocals (state.1, nextState) (path ++ [0]) out after

/-- A finite ordered prefix of actual Source guards; the continuation is unchanged. -/
def guardPrefix {E R M k Γ Δ} (guards : List (String × Source.RExpr E Γ .bool))
    (rest : LoopExhaustionReference.Items E R M k Γ Δ) :
    LoopExhaustionReference.Items E R M k Γ Δ :=
  guards.foldr (fun entry tail => .assume entry.1 entry.2 tail) rest

/-- Prefix construction preserves exact syntactic erasure, not execution effects. -/
theorem guardPrefix_erase {E R M k Γ Δ} (guards : List (String × Source.RExpr E Γ .bool))
    (rest : LoopExhaustionReference.Items E R M k Γ Δ) :
    (guardPrefix guards rest).erase = rest.erase := by
  induction guards with
  | nil => rfl
  | cons entry guards ih => exact ih

/-- Non-success is closed under every finite prefix, including effectful guards. -/
theorem guardPrefix_no_success {E R M k Γ Δ} {G : Source.Glob E} {F : Source.Fr}
    {nps : Nat} {ph : Option (Source.Ph E)}
    {rest : LoopExhaustionReference.Items E R M k Γ Δ}
    {plan : Source.FailureExecution.RuntimePlan} {known : Bool}
    (child : NoSuccessfulRun G F nps ph rest plan known)
    (guards : List (String × Source.RExpr E Γ .bool)) :
    NoSuccessfulRun G F nps ph (guardPrefix guards rest) plan known := by
  induction guards with
  | nil => exact child
  | cons entry guards ih => exact noSuccessfulRun_assume ih entry.1 entry.2

/-- A failing legacy segment propagates its actual halt and complete post-state;
no continuation or annotation is executed after that failure. -/
theorem thenLegacy_failure {E R M k Γ Θ Δ} (G : Source.Glob E) (F : Source.Fr)
    (n nps : Nat) (ph : Option (Source.Ph E))
    (first : Source.RItems E R M k Γ Θ) (rest : LoopExhaustionReference.Items E R M k Θ Δ)
    (locals : Source.Locals E.layout Γ)
    (state after : Source.Locals E.layout [] × Source.St E)
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool) (path : List Nat)
    (why : Source.Halt)
    (failed : (Source.execItems G F n nps ph first locals plan known).run state =
      (.error why, after)) :
    LoopExhaustionReference.run G F (n + 1) nps ph (.thenLegacy first rest)
      locals state plan known path = LoopExhaustionReference.inject (.error why, after) := by
  simp only [LoopExhaustionReference.run, failed]

/-- A legacy segment with no successful exit cannot acquire one from an
arbitrary annotated continuation. Abrupt successful exits are not discarded. -/
theorem noSuccessfulRun_thenLegacy {E R M k Γ Θ Δ} {G : Source.Glob E} {F : Source.Fr}
    {nps : Nat} {ph : Option (Source.Ph E)} {first : Source.RItems E R M k Γ Θ}
    {plan : Source.FailureExecution.RuntimePlan} {known : Bool}
    (firstNoSuccess : NoSuccessfulRun G F nps ph (.legacy first) plan known)
    (rest : LoopExhaustionReference.Items E R M k Θ Δ) :
    NoSuccessfulRun G F nps ph (.thenLegacy first rest) plan known := by
  intro n locals state path out after
  cases n with
  | zero => intro h; cases h
  | succ n =>
    cases observed : (Source.execItems G F n nps ph first locals plan known).run state with
    | mk result next =>
      cases result with
      | error why =>
        rw [thenLegacy_failure G F n nps ph first rest locals state next plan known path why observed]
        intro h; cases h
      | ok value =>
        have impossible := firstNoSuccess n locals state path value next
        apply False.elim
        apply impossible
        change LoopExhaustionReference.inject _ = _
        rw [observed]
        rfl

/-- Refusal after a legacy segment comes from the actual normal continuation,
with the identical receipt and complete final state at the predecessor horizon. -/
theorem thenLegacy_refusal_iff {E R M k Γ Θ Δ} (G : Source.Glob E) (F : Source.Fr)
    (n nps : Nat) (ph : Option (Source.Ph E))
    (first : Source.RItems E R M k Γ Θ) (rest : LoopExhaustionReference.Items E R M k Θ Δ)
    (locals : Source.Locals E.layout Γ)
    (state finalState : Source.Locals E.layout [] × Source.St E)
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool) (path : List Nat)
    (receipt : LoopExhaustionReference.Refusal E) :
    LoopExhaustionReference.run G F (n + 1) nps ph (.thenLegacy first rest)
      locals state plan known path = (.error (.refused receipt), finalState) ↔
    ∃ next middle,
      (Source.execItems G F n nps ph first locals plan known).run state =
        (.ok (.normal next), middle) ∧
      LoopExhaustionReference.run G F n nps ph rest next middle plan known (path ++ [1]) =
        (.error (.refused receipt), finalState) := by
  constructor
  · intro refused
    cases observed : (Source.execItems G F n nps ph first locals plan known).run state with
    | mk result middle =>
      cases result with
      | error why =>
        simp only [LoopExhaustionReference.run, observed, LoopExhaustionReference.inject,
          LoopExhaustionReference.liftResult] at refused
        cases refused
      | ok out =>
        cases out with
        | brk next | cont next | ret next =>
          simp only [LoopExhaustionReference.run, observed] at refused
          cases refused
        | normal next =>
          cases child : LoopExhaustionReference.run G F n nps ph rest next middle plan known
              (path ++ [1]) with
          | mk result after =>
            cases result with
            | error why =>
              refine ⟨next, middle, rfl, ?_⟩
              simp only [LoopExhaustionReference.run, observed, child] at refused
              cases refused
              exact child
            | ok value =>
              cases lifted : value.up Γ <;>
                simp only [LoopExhaustionReference.run, observed, child,
                  LoopExhaustionReference.liftResult, lifted] at refused <;> cases refused
  · rintro ⟨next, middle, completed, refused⟩
    simp only [LoopExhaustionReference.run, completed, refused]


/-- Finite operational provenance for the segment reference only. Every edge
retains an actual Source prefix and the exact refusal receipt/final state. -/
inductive SegmentRefusalTrace {E R M k} (G : Source.Glob E) (F : Source.Fr)
    (nps : Nat) (ph : Option (Source.Ph E))
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool) :
    {Γ Δ : Source.RCtx} → Nat → LoopExhaustionReference.Items E R M k Γ Δ →
    Source.Locals E.layout Γ → (Source.Locals E.layout [] × Source.St E) → List Nat →
    LoopExhaustionReference.Refusal E → (Source.Locals E.layout [] × Source.St E) → Prop where
  | leaf {Γ Δ n label} {guard : Source.RExpr E Γ .bool}
      {rest : LoopExhaustionReference.Items E R M k Γ Δ}
      {locals : Source.Locals E.layout Γ} {state : Source.Locals E.layout [] × Source.St E}
      {after : Source.EMState E Γ} {path : List Nat}
      (failed : (LoopExhaustionReference.guardRun G F n guard plan known).run
        (locals, state.2) = (.ok false, after)) :
      SegmentRefusalTrace G F nps ph plan known (n + 1) (.assume label guard rest)
        locals state path ⟨Γ, ⟨path, label⟩, guard, G, F, n, plan, known,
          (locals, state.2), after, failed⟩ (state.1, after.2)
  | guard {Γ Δ n label} {condition : Source.RExpr E Γ .bool}
      {rest : LoopExhaustionReference.Items E R M k Γ Δ}
      {locals : Source.Locals E.layout Γ} {state : Source.Locals E.layout [] × Source.St E}
      {after : Source.EMState E Γ} {path : List Nat} {receipt finalState}
      (accepted : (LoopExhaustionReference.guardRun G F n condition plan known).run
        (locals, state.2) = (.ok true, after))
      (child : SegmentRefusalTrace G F nps ph plan known n rest after.1
        (state.1, after.2) (path ++ [0]) receipt finalState) :
      SegmentRefusalTrace G F nps ph plan known (n + 1) (.assume label condition rest)
        locals state path receipt finalState
  | legacy {Γ Θ Δ n} {first : Source.RItems E R M k Γ Θ}
      {rest : LoopExhaustionReference.Items E R M k Θ Δ}
      {locals : Source.Locals E.layout Γ} {state : Source.Locals E.layout [] × Source.St E}
      {next : Source.Locals E.layout Θ} {middle : Source.Locals E.layout [] × Source.St E}
      {path : List Nat} {receipt finalState}
      (completed : (Source.execItems G F n nps ph first locals plan known).run state =
        (.ok (.normal next), middle))
      (child : SegmentRefusalTrace G F nps ph plan known n rest next middle
        (path ++ [1]) receipt finalState) :
      SegmentRefusalTrace G F nps ph plan known (n + 1) (.thenLegacy first rest)
        locals state path receipt finalState

/-- A segment trace reconstructs the actual execution, not just its refusal tag. -/
theorem SegmentRefusalTrace.sound {E R M k Γ Δ} {G : Source.Glob E} {F : Source.Fr}
    {nps : Nat} {ph : Option (Source.Ph E)} {plan : Source.FailureExecution.RuntimePlan}
    {known : Bool} {n : Nat} {code : LoopExhaustionReference.Items E R M k Γ Δ}
    {locals : Source.Locals E.layout Γ} {state : Source.Locals E.layout [] × Source.St E}
    {path : List Nat} {receipt finalState}
    (trace : SegmentRefusalTrace G F nps ph plan known n code locals state path receipt finalState) :
    LoopExhaustionReference.run G F n nps ph code locals state plan known path =
      (.error (.refused receipt), finalState) := by
  induction trace with
  | leaf failed =>
    exact LoopExhaustionReference.assume_false _ _ _ _ _ _ _ _ _ _ _ _ _ _ failed
  | guard accepted child ih =>
    rw [LoopExhaustionReference.assume_true _ _ _ _ _ _ _ _ _ _ _ _ _ _ accepted]
    exact ih
  | legacy completed child ih =>
    exact (thenLegacy_refusal_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr ⟨_, _, completed, ih⟩

/-- Every actual segment-reference refusal has a finite trace to its creating
false guard. No supplied inversion interface or assumed matching is required. -/
theorem segmentRefusalTrace_complete {E R M k Γ Δ} {G : Source.Glob E} {F : Source.Fr}
    {nps : Nat} {ph : Option (Source.Ph E)} {plan : Source.FailureExecution.RuntimePlan}
    {known : Bool} (code : LoopExhaustionReference.Items E R M k Γ Δ) (n : Nat)
    (locals : Source.Locals E.layout Γ) (state : Source.Locals E.layout [] × Source.St E)
    (path : List Nat) (receipt : LoopExhaustionReference.Refusal E)
    (finalState : Source.Locals E.layout [] × Source.St E)
    (refused : LoopExhaustionReference.run G F n nps ph code locals state plan known path =
      (.error (.refused receipt), finalState)) :
    SegmentRefusalTrace G F nps ph plan known n code locals state path receipt finalState := by
  induction code generalizing n state path receipt finalState with
  | legacy items =>
    cases observed : (Source.execItems G F n nps ph items locals plan known).run state with
    | mk outcome after =>
      cases outcome <;>
        simp only [LoopExhaustionReference.run, observed, LoopExhaustionReference.inject,
          LoopExhaustionReference.liftResult] at refused <;> cases refused
  | assume label guard rest ih =>
    cases n with
    | zero => cases refused
    | succ n =>
      cases observed : (LoopExhaustionReference.guardRun G F n guard plan known).run
          (locals, state.2) with
      | mk outcome after =>
        cases outcome with
        | error why =>
          rw [LoopExhaustionReference.assume_failure _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ observed] at refused
          cases refused
        | ok accepted =>
          cases accepted with
          | false =>
            rw [LoopExhaustionReference.assume_false _ _ _ _ _ _ _ _ _ _ _ _ _ _ observed] at refused
            cases refused
            exact .leaf observed
          | true =>
            rw [LoopExhaustionReference.assume_true _ _ _ _ _ _ _ _ _ _ _ _ _ _ observed] at refused
            apply SegmentRefusalTrace.guard observed
            apply ih
            exact refused
  | thenLegacy first rest ih =>
    cases n with
    | zero => cases refused
    | succ n =>
      obtain ⟨next, middle, completed, child⟩ :=
        (thenLegacy_refusal_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp refused
      apply SegmentRefusalTrace.legacy completed
      apply ih
      exact child

/-- Each traversed segment edge consumes one horizon and appends exactly one
origin component; the terminal false guard consumes the final unit. -/
theorem SegmentRefusalTrace.path_fuel {E R M k Γ Δ} {G : Source.Glob E} {F : Source.Fr}
    {nps : Nat} {ph : Option (Source.Ph E)} {plan : Source.FailureExecution.RuntimePlan}
    {known : Bool} {n : Nat} {code : LoopExhaustionReference.Items E R M k Γ Δ}
    {locals : Source.Locals E.layout Γ} {state : Source.Locals E.layout [] × Source.St E}
    {path : List Nat} {receipt finalState}
    (trace : SegmentRefusalTrace G F nps ph plan known n code locals state path receipt finalState) :
    ∃ trail, receipt.origin.path = path ++ trail ∧ receipt.horizon + trail.length + 1 = n := by
  induction trace with
  | leaf failed => exact ⟨[], by simp, by simp⟩
  | guard accepted child ih =>
    obtain ⟨trail, origin, fuel⟩ := ih
    refine ⟨0 :: trail, ?_, ?_⟩
    · simpa only [List.append_assoc, List.singleton_append] using origin
    · simp only [List.length_cons]; omega
  | legacy completed child ih =>
    obtain ⟨trail, origin, fuel⟩ := ih
    refine ⟨1 :: trail, ?_, ?_⟩
    · simpa only [List.append_assoc, List.singleton_append] using origin
    · simp only [List.length_cons]; omega

/-- The existing annotation-input boundary has exact segment traces for every
actual refusal, retaining the complete Env and result without an admission premise. -/
theorem execute_refusal_iff_segmentTrace (a : Input) (e : Env a) (n : Nat)
    (receipt : LoopExhaustionReference.Refusal a.env)
    (finalState : Source.Locals a.env.layout [] × Source.St a.env) :
    execute a e n = (.error (.refused receipt), finalState) ↔
    SegmentRefusalTrace e.glob e.frame e.nps e.placeholder e.plan e.calldataKnown n
      a.items e.initial.1 (.nil, e.initial.2) [] receipt finalState := by
  constructor
  · intro refused
    exact segmentRefusalTrace_complete a.items n e.initial.1 (.nil, e.initial.2) []
      receipt finalState refused
  · intro trace
    exact trace.sound

/-- Syntax-only lookup of a segment annotation, preserving its typing context,
label and exact guard. A successful lookup alone does not assert reachability. -/
def segmentAnnotationAt {E R M k Γ Δ}
    (code : LoopExhaustionReference.Items E R M k Γ Δ) :
    List Nat → Option (Σ ctx : Source.RCtx, String × Source.RExpr E ctx .bool) :=
  match code with
  | .legacy _ => fun _ => none
  | .assume label guard rest => fun path =>
    match path with
    | [] => some ⟨_, label, guard⟩
    | 0 :: tail => segmentAnnotationAt rest tail
    | _ => none
  | .thenLegacy _ rest => fun path =>
    match path with
    | 1 :: tail => segmentAnnotationAt rest tail
    | _ => none
termination_by structural code

/-- The creating receipt names the precise typed annotation in the original
segment syntax, at the exact suffix of the root's origin path. -/
theorem SegmentRefusalTrace.annotation {E R M k Γ Δ} {G : Source.Glob E} {F : Source.Fr}
    {nps : Nat} {ph : Option (Source.Ph E)} {plan : Source.FailureExecution.RuntimePlan}
    {known : Bool} {n : Nat} {code : LoopExhaustionReference.Items E R M k Γ Δ}
    {locals : Source.Locals E.layout Γ} {state : Source.Locals E.layout [] × Source.St E}
    {path : List Nat} {receipt finalState}
    (trace : SegmentRefusalTrace G F nps ph plan known n code locals state path receipt finalState) :
    ∃ trail, receipt.origin.path = path ++ trail ∧
      segmentAnnotationAt code trail = some ⟨receipt.ctx, receipt.origin.label, receipt.guard⟩ := by
  induction trace with
  | leaf failed => exact ⟨[], by simp, rfl⟩
  | guard accepted child ih =>
    obtain ⟨trail, origin, site⟩ := ih
    refine ⟨0 :: trail, ?_, site⟩
    simpa only [List.append_assoc, List.singleton_append] using origin
  | legacy completed child ih =>
    obtain ⟨trail, origin, site⟩ := ih
    refine ⟨1 :: trail, ?_, site⟩
    simpa only [List.append_assoc, List.singleton_append] using origin

/-- Every actual boundary refusal identifies its exact Source annotation.
Neither target execution nor a convenient association premise selects the site. -/
theorem execute_refusal_annotation (a : Input) (e : Env a) (n : Nat)
    (receipt : LoopExhaustionReference.Refusal a.env)
    (finalState : Source.Locals a.env.layout [] × Source.St a.env)
    (refused : execute a e n = (.error (.refused receipt), finalState)) :
    segmentAnnotationAt a.items receipt.origin.path =
      some ⟨receipt.ctx, receipt.origin.label, receipt.guard⟩ := by
  have trace := (execute_refusal_iff_segmentTrace a e n receipt finalState).mp refused
  obtain ⟨trail, origin, site⟩ := trace.annotation
  simpa only [List.nil_append] using origin ▸ site

/-- Actual guard approximation retains events and every completed guard result,
for arbitrary runtime plans and calldata knowledge. -/
theorem segment_guard_approx {E Γ} (G : Source.Glob E) (F : Source.Fr) (n : Nat)
    (guard : Source.RExpr E Γ .bool) (plan : Source.FailureExecution.RuntimePlan) (known : Bool) :
    Source.Approx (LoopExhaustionReference.guardRun G F n guard plan known)
      (LoopExhaustionReference.guardRun G F (n + 1) guard plan known) := by
  unfold LoopExhaustionReference.guardRun
  apply Source.Approx.bind
  · cases plan with
    | none => exact (Source.approxAtKnown G n).evalE known F guard
    | some points =>
      exact (Source.FailureExecution.PlannedApprox.approxAtKnown G (points := points) n).evalE
        known F guard
  · intro value
    apply Source.Approx.refl
    apply Source.Grow.bind (Source.getV_grow value)
    intro value
    cases value with
    | bool b => exact Source.Grow.pure _
    | memRef h addr => cases h
    | storRef h path => cases h
    | cdRef h off len => cases h

/-- Every annotated segment execution preserves the initial event prefix,
including ordinary failures, refusals, abrupt exits and finite timeout. -/
theorem segment_events_grow {E R M k Γ Δ} (G : Source.Glob E) (F : Source.Fr) (n nps : Nat)
    (ph : Option (Source.Ph E)) (code : LoopExhaustionReference.Items E R M k Γ Δ)
    (locals : Source.Locals E.layout Γ) (state : Source.Locals E.layout [] × Source.St E)
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool) (path : List Nat) :
    state.2.events <+:
      (LoopExhaustionReference.run G F n nps ph code locals state plan known path).2.2.events := by
  induction code generalizing n state path with
  | legacy items =>
    have growth : Source.Grow (Source.execItems G F n nps ph items locals plan known) := by
      cases plan with
      | none => exact ((Source.approxAtKnown G n).execItems known F nps ph items locals).1
      | some points =>
        exact ((Source.FailureExecution.PlannedApprox.approxAtKnown G (points := points) n).execItems
          known F nps ph items locals).1
    exact growth state
  | assume label guard rest ih =>
    cases n with
    | zero => exact List.prefix_refl _
    | succ n =>
      have growth := (segment_guard_approx G F n guard plan known).1 (locals, state.2)
      rcases eq : (LoopExhaustionReference.guardRun G F n guard plan known).run
          (locals, state.2) with ⟨result, next, after⟩
      rw [eq] at growth
      cases result with
      | error why =>
        rw [LoopExhaustionReference.assume_failure G F n nps ph label guard rest locals state
          plan known path why (next, after) eq]
        exact growth
      | ok value =>
        cases value with
        | false =>
          rw [LoopExhaustionReference.assume_false G F n nps ph label guard rest locals state
            plan known path (next, after) eq]
          exact growth
        | true =>
          rw [LoopExhaustionReference.assume_true G F n nps ph label guard rest locals state
            plan known path (next, after) eq]
          exact growth.trans (ih n next (state.1, after) (path ++ [0]))
  | thenLegacy first rest ih =>
    cases n with
    | zero => exact List.prefix_refl _
    | succ n =>
      have growth : Source.Grow (Source.execItems G F n nps ph first locals plan known) := by
        cases plan with
        | none => exact ((Source.approxAtKnown G n).execItems known F nps ph first locals).1
        | some points =>
          exact ((Source.FailureExecution.PlannedApprox.approxAtKnown G (points := points) n).execItems
            known F nps ph first locals).1
      have prior := growth state
      rcases eq : (Source.execItems G F n nps ph first locals plan known).run state with ⟨result, after⟩
      rw [eq] at prior
      simp only [LoopExhaustionReference.run, eq]
      cases result with
      | error why => exact prior
      | ok out =>
        cases out with
        | brk next | cont next | ret next => exact prior
        | normal next =>
          have tail := prior.trans (ih n next after (path ++ [1]))
          rcases hr : LoopExhaustionReference.run G F n nps ph rest next after plan known
              (path ++ [1]) with ⟨result, finalState⟩
          rw [hr] at tail
          cases result <;> simpa only [hr] using tail

/-- The actual guard's events survive the enclosing annotation, including
when its true branch continues with effectful code. -/
theorem segment_assume_events {E R M k Γ Δ} (G : Source.Glob E) (F : Source.Fr) (n nps : Nat)
    (ph : Option (Source.Ph E)) (label : String) (guard : Source.RExpr E Γ .bool)
    (rest : LoopExhaustionReference.Items E R M k Γ Δ) (locals : Source.Locals E.layout Γ)
    (state : Source.Locals E.layout [] × Source.St E) (plan : Source.FailureExecution.RuntimePlan)
    (known : Bool) (path : List Nat) :
    ((LoopExhaustionReference.guardRun G F n guard plan known).run (locals, state.2)).2.2.events <+:
      (LoopExhaustionReference.run G F (n + 1) nps ph (.assume label guard rest)
        locals state plan known path).2.2.events := by
  rcases eq : (LoopExhaustionReference.guardRun G F n guard plan known).run
      (locals, state.2) with ⟨result, next, after⟩
  cases result with
  | error why =>
    rw [LoopExhaustionReference.assume_failure G F n nps ph label guard rest locals state
      plan known path why (next, after) eq]
    exact List.prefix_refl _
  | ok value =>
    cases value with
    | false =>
      rw [LoopExhaustionReference.assume_false G F n nps ph label guard rest locals state
        plan known path (next, after) eq]
      exact List.prefix_refl _
    | true =>
      rw [LoopExhaustionReference.assume_true G F n nps ph label guard rest locals state
        plan known path (next, after) eq]
      exact segment_events_grow G F n nps ph rest next (state.1, after) plan known (path ++ [0])

/-- The actual legacy prefix's events survive every continuation result;
restoring the output context never changes the event trace. -/
theorem segment_legacy_events {E R M k Γ Θ Δ} (G : Source.Glob E) (F : Source.Fr) (n nps : Nat)
    (ph : Option (Source.Ph E)) (first : Source.RItems E R M k Γ Θ)
    (rest : LoopExhaustionReference.Items E R M k Θ Δ) (locals : Source.Locals E.layout Γ)
    (state : Source.Locals E.layout [] × Source.St E) (plan : Source.FailureExecution.RuntimePlan)
    (known : Bool) (path : List Nat) :
    ((Source.execItems G F n nps ph first locals plan known).run state).2.2.events <+:
      (LoopExhaustionReference.run G F (n + 1) nps ph (.thenLegacy first rest)
        locals state plan known path).2.2.events := by
  rcases eq : (Source.execItems G F n nps ph first locals plan known).run state with ⟨result, after⟩
  simp only [LoopExhaustionReference.run, eq]
  cases result with
  | error why => exact List.prefix_refl _
  | ok out =>
    cases out with
    | brk next | cont next | ret next => exact List.prefix_refl _
    | normal next =>
      have tail := segment_events_grow G F n nps ph rest next after plan known (path ++ [1])
      rcases hr : LoopExhaustionReference.run G F n nps ph rest next after plan known
          (path ++ [1]) with ⟨result, finalState⟩
      rw [hr] at tail
      cases result <;> simpa only [hr] using tail

/-- One larger horizon extends the actual segment event trace. Refusal receipts
may record different horizons; no equality of those receipts is assumed. -/
theorem segment_events_step {E R M k Γ Δ} (G : Source.Glob E) (F : Source.Fr) (n nps : Nat)
    (ph : Option (Source.Ph E)) (code : LoopExhaustionReference.Items E R M k Γ Δ)
    (locals : Source.Locals E.layout Γ) (state : Source.Locals E.layout [] × Source.St E)
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool) (path : List Nat) :
    (LoopExhaustionReference.run G F n nps ph code locals state plan known path).2.2.events <+:
      (LoopExhaustionReference.run G F (n + 1) nps ph code locals state plan known path).2.2.events := by
  induction code generalizing n state path with
  | legacy items =>
    exact Source.ExecutionObservation.execute_events_mono G F n (n + 1) nps ph items locals
      state plan known (Nat.le_succ n)
  | assume label guard rest ih =>
    cases n with
    | zero => exact segment_events_grow G F 1 nps ph (.assume label guard rest) locals state plan known path
    | succ n =>
      rcases (segment_guard_approx G F n guard plan known).2.2 (locals, state.2) with low | same
      · rcases eq : (LoopExhaustionReference.guardRun G F n guard plan known).run
          (locals, state.2) with ⟨result, next, after⟩
        rw [eq] at low
        rcases low with ⟨timeout, events⟩
        cases timeout
        rw [LoopExhaustionReference.assume_failure G F n nps ph label guard rest locals state
          plan known path .timeout (next, after) eq]
        exact events.trans (segment_assume_events G F (n + 1) nps ph label guard rest locals state plan known path)
      · rcases eq : (LoopExhaustionReference.guardRun G F n guard plan known).run
          (locals, state.2) with ⟨result, next, after⟩
        have eq' := same.symm.trans eq
        cases result with
        | error why =>
          rw [LoopExhaustionReference.assume_failure G F n nps ph label guard rest locals state
            plan known path why (next, after) eq,
            LoopExhaustionReference.assume_failure G F (n + 1) nps ph label guard rest locals state
            plan known path why (next, after) eq']
          exact List.prefix_refl _
        | ok value =>
          cases value with
          | false =>
            rw [LoopExhaustionReference.assume_false G F n nps ph label guard rest locals state
              plan known path (next, after) eq,
              LoopExhaustionReference.assume_false G F (n + 1) nps ph label guard rest locals state
              plan known path (next, after) eq']
            exact List.prefix_refl _
          | true =>
            rw [LoopExhaustionReference.assume_true G F n nps ph label guard rest locals state
              plan known path (next, after) eq,
              LoopExhaustionReference.assume_true G F (n + 1) nps ph label guard rest locals state
              plan known path (next, after) eq']
            exact ih n next (state.1, after) (path ++ [0])
  | thenLegacy first rest ih =>
    cases n with
    | zero => exact segment_events_grow G F 1 nps ph (.thenLegacy first rest) locals state plan known path
    | succ n =>
      have step : Source.Approx (Source.execItems G F n nps ph first locals plan known)
          (Source.execItems G F (n + 1) nps ph first locals plan known) := by
        cases plan with
        | none => exact (Source.approxAtKnown G n).execItems known F nps ph first locals
        | some points =>
          exact (Source.FailureExecution.PlannedApprox.approxAtKnown G (points := points) n).execItems
            known F nps ph first locals
      rcases eq : (Source.execItems G F n nps ph first locals plan known).run state with ⟨result, after⟩
      rcases step.2.2 state with low | same
      · rw [eq] at low
        rcases low with ⟨timeout, events⟩
        cases timeout
        simp only [LoopExhaustionReference.run, eq]
        exact events.trans (segment_legacy_events G F (n + 1) nps ph first rest locals state plan known path)
      · have eq' := same.symm.trans eq
        simp only [LoopExhaustionReference.run, eq, eq']
        cases result with
        | error why => exact List.prefix_refl _
        | ok out =>
          cases out with
          | brk next | cont next | ret next => exact List.prefix_refl _
          | normal next =>
            have tail := ih n next after (path ++ [1])
            rcases ha : LoopExhaustionReference.run G F n nps ph rest next after plan known
                (path ++ [1]) with ⟨ra, sa⟩
            rcases hb : LoopExhaustionReference.run G F (n + 1) nps ph rest next after plan known
                (path ++ [1]) with ⟨rb, sb⟩
            rw [ha, hb] at tail
            cases ra <;> cases rb <;> simpa only [ha, hb] using tail

/-- Event monotonicity at the actual annotation-preserving Input/Env boundary,
for every pair of horizons and every runtime input. -/
theorem execute_events_mono (a : Input) (e : Env a) (n m : Nat) (le : n ≤ m) :
    (execute a e n).2.2.events <+: (execute a e m).2.2.events := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
  clear le
  induction d with
  | zero => exact List.prefix_refl _
  | succ d ih =>
    exact ih.trans (segment_events_step e.glob e.frame (n + d) e.nps e.placeholder a.items
      e.initial.1 (.nil, e.initial.2) e.plan e.calldataKnown [])

/-- The existing semantic snapshot retains ordinary results and complete states;
refusal fuel/proof remain available in the separate raw execution result. -/
abbrev SegmentSnapshot (E : Source.Env) (Γ Δ : Source.RCtx) :=
  Except (Source.Halt ⊕ LoopExhaustionReference.RefusalState E) (Source.Out E.layout Γ Δ) ×
    (Source.Locals E.layout [] × Source.St E)

/-- Snapshot normalization preserves precisely the finite-timeout classification. -/
theorem snapshot_timeout_iff {E Γ Δ} (r : LoopExhaustionReference.Result E Γ Δ) :
    (LoopExhaustionReference.snapshot r).1 = .error (.inl .timeout) ↔
      LoopExhaustionReference.TimedOut r := by
  rcases r with ⟨result, state⟩
  cases result with
  | ok out => simp [LoopExhaustionReference.snapshot, LoopExhaustionReference.TimedOut]
  | error why => cases why <;> simp [LoopExhaustionReference.snapshot, LoopExhaustionReference.TimedOut]

/-- Every actual event plus the complete non-timeout semantic snapshot. Raw
results still retain timeout state and refusal fuel/proof; this auxiliary prefix
is not itself a lossless raw-result encoding or a selected adapter policy. -/
noncomputable def segmentPrefix {E Γ Δ} (r : LoopExhaustionReference.Result E Γ Δ) :
    Roadmap.Prefix Roadmap.Event (SegmentSnapshot E Γ Δ) := by
  classical
  let observed := LoopExhaustionReference.snapshot r
  exact ⟨observed.2.2.events,
    if observed.1 = .error (.inl .timeout) then none else some observed⟩

/-- All actual ordered events survive, even when the horizon times out. -/
theorem segmentPrefix_events {E Γ Δ} (r : LoopExhaustionReference.Result E Γ Δ) :
    (segmentPrefix r).events = r.2.2.events := rfl

/-- An absent terminal means exactly this finite timeout, not divergence. -/
theorem segmentPrefix_none_iff {E Γ Δ} (r : LoopExhaustionReference.Result E Γ Δ) :
    (segmentPrefix r).final = none ↔ LoopExhaustionReference.TimedOut r := by
  classical
  simp [segmentPrefix, snapshot_timeout_iff]

/-- Every other outcome retains the entire semantic snapshot: ordinary failures,
all successful exits and the complete fuel-independent refusal record. -/
theorem segmentPrefix_final_iff {E Γ Δ} (r : LoopExhaustionReference.Result E Γ Δ)
    (observed : SegmentSnapshot E Γ Δ) :
    (segmentPrefix r).final = some observed ↔
      ¬ LoopExhaustionReference.TimedOut r ∧ LoopExhaustionReference.snapshot r = observed := by
  classical
  simp only [segmentPrefix]
  split <;> simp_all [snapshot_timeout_iff]

/-- Actual assumption refusal, and only refusal, supplies this terminal branch. -/
theorem segmentPrefix_refusal_iff {E Γ Δ} (r : LoopExhaustionReference.Result E Γ Δ) :
    (∃ receipt, (segmentPrefix r).final = some (.error (.inr receipt), r.2)) ↔
      LoopExhaustionReference.Exhausted r := by
  classical
  rcases r with ⟨result, state⟩
  cases result with
  | ok out => simp [segmentPrefix, LoopExhaustionReference.snapshot, LoopExhaustionReference.Exhausted]
  | error why =>
    cases why <;> simp [segmentPrefix, LoopExhaustionReference.snapshot, LoopExhaustionReference.Exhausted]

/-- Equal semantic snapshots determine equal prefixes without equating raw
refusal receipts, whose evaluator horizon and proof can differ. -/
theorem segmentPrefix_eq_of_snapshot_eq {E Γ Δ} {a b : LoopExhaustionReference.Result E Γ Δ}
    (same : LoopExhaustionReference.snapshot a = LoopExhaustionReference.snapshot b) :
    segmentPrefix a = segmentPrefix b := by
  unfold segmentPrefix
  rw [same]

/-- The actual annotated family is consistent under event-prefix extension and
stable terminal snapshots, for every Input and every complete Env. -/
theorem segmentPrefix_consistent (a : Input) (e : Env a) :
    Roadmap.Prefixes.Consistent (fun n => segmentPrefix (execute a e n)) := by
  intro n m le
  refine ⟨execute_events_mono a e n m le, ?_⟩
  rcases LoopExhaustionReference.run_below e.glob e.frame n m e.nps e.placeholder a.items
      e.initial.1 (.nil, e.initial.2) e.plan e.calldataKnown [] le with timeout | same
  · exact Or.inl ((segmentPrefix_none_iff _).mpr timeout)
  · exact Or.inr (segmentPrefix_eq_of_snapshot_eq same.symm)

/-- The actual public horizon and structural refusal path determine the guard
fuel. This is derived from execution, for every runtime input and annotation. -/
theorem execute_refusal_horizon (a : Input) (e : Env a) (n : Nat)
    (receipt : LoopExhaustionReference.Refusal a.env)
    (finalState : Source.Locals a.env.layout [] × Source.St a.env)
    (refused : execute a e n = (.error (.refused receipt), finalState)) :
    receipt.horizon + receipt.origin.path.length + 1 = n := by
  obtain ⟨trail, origin, fuel⟩ :=
    ((execute_refusal_iff_segmentTrace a e n receipt finalState).mp refused).path_fuel
  simp only [List.nil_append] at origin
  rw [origin]
  exact fuel

private theorem snapshot_eq_of_fuel {E Γ Δ} (n : Nat)
    (a b : LoopExhaustionReference.Result E Γ Δ)
    (fuelA : ∀ q state, a = (.error (.refused q), state) →
      q.horizon + q.origin.path.length + 1 = n)
    (fuelB : ∀ q state, b = (.error (.refused q), state) →
      q.horizon + q.origin.path.length + 1 = n)
    (same : LoopExhaustionReference.snapshot a = LoopExhaustionReference.snapshot b) : a = b := by
  rcases a with ⟨a, sa⟩
  rcases b with ⟨b, sb⟩
  cases a with
  | ok x =>
    cases b with
    | ok y => simpa only [LoopExhaustionReference.snapshot, Prod.mk.injEq, Except.ok.injEq] using same
    | error why => cases why <;> cases same
  | error why =>
    cases why with
    | source why =>
      cases b with
      | ok _ => cases same
      | error other =>
        cases other with
        | source other =>
          simpa only [LoopExhaustionReference.snapshot, Prod.mk.injEq,
            Except.error.injEq, Sum.inl.injEq, LoopExhaustionReference.Halt.source.injEq] using same
        | refused _ => cases same
    | refused qa =>
      cases b with
      | ok _ => cases same
      | error other =>
        cases other with
        | source _ => cases same
        | refused qb =>
          have fa := fuelA qa sa rfl
          have fb := fuelB qb sb rfl
          cases qa
          cases qb
          simp only [LoopExhaustionReference.snapshot, Prod.mk.injEq,
            Except.error.injEq, Sum.inr.injEq] at same
          obtain ⟨same, rfl⟩ := same
          cases same
          simp only at fa fb
          have fuel : _ := Nat.add_right_cancel (Nat.add_right_cancel (fa.trans fb.symm))
          cases fuel
          rfl

/-- At a fixed public horizon the semantic snapshot is lossless on actual
executions, even for refusal receipts. No admission or matching premise is
needed; equality at different horizons is deliberately not asserted. -/
theorem execute_snapshot_eq_iff (a : Input) (e f : Env a) (n : Nat) :
    LoopExhaustionReference.snapshot (execute a e n) =
      LoopExhaustionReference.snapshot (execute a f n) ↔ execute a e n = execute a f n := by
  constructor
  · exact snapshot_eq_of_fuel n _ _ (execute_refusal_horizon a e n)
      (execute_refusal_horizon a f n)
  · exact congrArg LoopExhaustionReference.snapshot

/-- A completed prefix at a fixed horizon recovers the complete actual result
from another execution of the same annotated input. Finite timeout is excluded
because the prefix intentionally omits its terminal state. -/
theorem execute_segmentPrefix_eq_iff (a : Input) (e f : Env a) (n : Nat)
    (done : ¬ LoopExhaustionReference.TimedOut (execute a e n)) :
    segmentPrefix (execute a e n) = segmentPrefix (execute a f n) ↔
      execute a e n = execute a f n := by
  constructor
  · intro same
    have terminal := (segmentPrefix_final_iff _ _).mpr ⟨done, rfl⟩
    rw [same] at terminal
    exact (execute_snapshot_eq_iff a e f n).mp
      ((segmentPrefix_final_iff _ _).mp terminal).2.symm
  · exact congrArg segmentPrefix

/-- Actual refusals at distinct public horizons cannot have identical raw
receipts: the stored guard fuel is fixed by that horizon and the same path.
Semantic snapshots may nevertheless be equal, as stability requires. -/
theorem execute_refused_ne_of_horizon_ne (a : Input) (e f : Env a) (n m : Nat)
    (refused : LoopExhaustionReference.Exhausted (execute a e n)) (different : n ≠ m) :
    execute a e n ≠ execute a f m := by
  intro same
  obtain ⟨receipt, found⟩ := refused
  have raw : execute a e n = (.error (.refused receipt), (execute a e n).2) :=
    Prod.ext found rfl
  have left := execute_refusal_horizon a e n receipt _ raw
  have right := execute_refusal_horizon a f m receipt _ (same.symm.trans raw)
  exact different (left.symm.trans right)

open Source.AssumptionV2 in
/-- The closed recursive family evaluates an actual guard exactly as the segment
reference when every looked-up body retains its legacy annotation. No callback
matching hypothesis is assumed. -/
theorem recursive_guard_legacy {E Γ} (G : Source.Glob E) (F : Source.Fr) (n : Nat)
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool)
    (path : List Nat) (calls : List Source.Decl) (guard : Source.RExpr E Γ .bool) :
    ((family G (Program.legacy G.prog) plan n).blockCalls known).boolean F path calls guard =
      AM.lift (LoopExhaustionReference.guardRun G F n guard plan known) := by
  have expression := (family_legacy G (Program.legacy G.prog)
    (Program.unannotated_legacy G.prog) plan n).expression F known path calls guard
  simp only [BlockCalls.boolean, Family.blockCalls, expression,
    LoopExhaustionReference.guardRun, AM.lift_bind]
  have pure_eq (v : Source.Val E.layout .bool) :
      (match v with | .bool b => (pure b : AM E Γ Bool)) =
        AM.lift (match v with | .bool b => (pure b : Source.EM E Γ Bool)) := by
    cases v with
    | bool b => rfl
    | memRef h _ => cases h
    | storRef h _ => cases h
    | cdRef h _ _ => cases h
  apply congrArg (Bind.bind (AM.lift (Source.evalE G F n guard plan known)))
  funext value
  apply congrArg (Bind.bind (AM.lift (Source.getV value)))
  funext value
  exact pure_eq value

/-- The corresponding ordered recursive item annotations. This construction
retains every guard and uses the recursive interpreter's own path convention. -/
def recursiveGuardPrefix {E R M k Γ Δ}
    (guards : List (String × Source.RExpr E Γ .bool)) (rest : Source.RItems E R M k Γ Δ) :
    Source.AssumptionV2.Items E R M k Γ Δ :=
  guards.foldr (fun entry tail => .assume ⟨entry.1, entry.2⟩ tail) (.legacy rest)

/-- Translation keeps the complete original Source syntax under erasure. -/
theorem recursiveGuardPrefix_erase {E R M k Γ Δ}
    (guards : List (String × Source.RExpr E Γ .bool)) (rest : Source.RItems E R M k Γ Δ) :
    (recursiveGuardPrefix guards rest).erase = rest := by
  induction guards with
  | nil => rfl
  | cons entry guards ih => exact ih

open Source.AssumptionV2 in
/-- Same-horizon interoperability on the shared prefix language preserves every
ordinary result and the complete outer post-state, including refusal state.
Refusal receipt identity and the different path conventions are not projected
into this statement; their correspondence is a separate obligation. -/
theorem guardPrefix_recursive_projection {E R M k Γ Δ} (G : Source.Glob E)
    (F : Source.Fr) (n nps : Nat) (ph : Option (Source.Ph E))
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool)
    (guards : List (String × Source.RExpr E Γ .bool)) (rest : Source.RItems E R M k Γ Δ)
    (locals : Source.Locals E.layout Γ) (state : Source.Locals E.layout [] × Source.St E)
    (recursivePath segmentPath bodyPath modsPath : List Nat) (calls : List Source.Decl) :
    let recursive := ((family G (Program.legacy G.prog) plan n).items F known recursivePath calls nps
      (ph.map (fun p => Continuation.ofSource p bodyPath modsPath calls))
      (recursiveGuardPrefix guards rest) locals).run state
    let segment := LoopExhaustionReference.run G F n nps ph
      (guardPrefix guards (.legacy rest)) locals state plan known segmentPath
    (AM.forget recursive, recursive.2) = (LoopExhaustionReference.forget segment, segment.2) := by
  induction guards generalizing n locals state recursivePath segmentPath with
  | nil =>
    dsimp only [recursiveGuardPrefix, guardPrefix, List.foldr_nil]
    rw [family_items_legacy_run]
    cases h : (Source.execItems G F n nps ph rest locals plan known).run state with
    | mk result after =>
      cases result <;> simp only [LoopExhaustionReference.run, h, AM.inject, AM.forget,
        LoopExhaustionReference.inject, LoopExhaustionReference.liftResult, LoopExhaustionReference.forget]
  | cons entry guards ih =>
    cases n with
    | zero => rfl
    | succ n =>
      simp only [recursiveGuardPrefix, guardPrefix, List.foldr_cons, family, Family.successor,
        ItemsStep.run, Family.itemsCalls]
      simp only [AM.run_bind]
      dsimp only [AM.sub, AM.check, ExceptT.run, ExceptT.mk, Site.guard]
      simp only [recursive_guard_legacy]
      dsimp only [AM.lift, ExceptT.mk, AM.inject]
      cases observed : (LoopExhaustionReference.guardRun G F n entry.2 plan known).run
        (locals, state.2) with
      | mk result after =>
        rcases after with ⟨next, finalState⟩
        cases result with
        | error why =>
          have rule := LoopExhaustionReference.assume_failure G F n nps ph entry.1 entry.2
            (guardPrefix guards (.legacy rest)) locals state plan known segmentPath why
            (next, finalState) observed
          dsimp only [guardPrefix] at rule
          rw [rule]
          rfl
        | ok accepted =>
          cases accepted with
          | false =>
            have rule := LoopExhaustionReference.assume_false G F n nps ph entry.1 entry.2
              (guardPrefix guards (.legacy rest)) locals state plan known segmentPath
              (next, finalState) observed
            dsimp only [guardPrefix] at rule
            rw [rule]
            rfl
          | true =>
            have rule := LoopExhaustionReference.assume_true G F n nps ph entry.1 entry.2
              (guardPrefix guards (.legacy rest)) locals state plan known segmentPath
              (next, finalState) observed
            dsimp only [guardPrefix] at rule
            rw [rule]
            exact ih n next (state.1, finalState) (recursivePath ++ [1]) (segmentPath ++ [0])

open Source.AssumptionV2 in
/-- The actual closed recursive prefix step, before any refusal projection.
The receipt retains its typed continuation, runtime metadata and both states. -/
theorem recursive_guardPrefix_step {E R M k Γ Δ} (G : Source.Glob E)
    (F : Source.Fr) (n nps : Nat) (ph : Option (Continuation E))
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool)
    (entry : String × Source.RExpr E Γ .bool) (guards : List (String × Source.RExpr E Γ .bool))
    (rest : Source.RItems E R M k Γ Δ) (locals : Source.Locals E.layout Γ)
    (state : Source.Locals E.layout [] × Source.St E) (path : List Nat) (calls : List Source.Decl) :
    ((family G (Program.legacy G.prog) plan (n + 1)).items F known path calls nps ph
      (recursiveGuardPrefix (entry :: guards) rest) locals).run state =
    match (LoopExhaustionReference.guardRun G F n entry.2 plan known).run (locals, state.2) with
    | (.error why, after) => (.error (.source why), (state.1, after.2))
    | (.ok false, after) =>
      (.error (.refused ⟨Γ, Traversal.point G plan F known nps ph path calls
        (.items ⟨entry.1, entry.2⟩ (recursiveGuardPrefix guards rest)), (locals, state.2), after⟩),
        (state.1, after.2))
    | (.ok true, after) =>
      ((family G (Program.legacy G.prog) plan n).items F known (path ++ [1]) calls nps ph
        (recursiveGuardPrefix guards rest) after.1).run (state.1, after.2) := by
  simp only [recursiveGuardPrefix, List.foldr_cons, family, Family.successor,
    ItemsStep.run, Family.itemsCalls, AM.run_bind]
  dsimp only [AM.sub, AM.check, ExceptT.run, ExceptT.mk, Site.guard]
  simp only [recursive_guard_legacy]
  dsimp only [AM.lift, ExceptT.mk, AM.inject, ExceptT.run]
  rcases LoopExhaustionReference.guardRun G F n entry.2 plan known (locals, state.2) with
    ⟨result, next, after⟩
  cases result with
  | error why => rfl
  | ok accepted => cases accepted <;> rfl

open Source.AssumptionV2 in
/-- Actual false-guard evaluation supplies the producer's typed creation leaf,
not merely a correspondence assumption about a returned refusal. -/
theorem recursive_guardPrefix_leaf {E R M k Γ Δ} (G : Source.Glob E)
    (F : Source.Fr) (n nps : Nat) (ph : Option (Continuation E))
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool)
    (entry : String × Source.RExpr E Γ .bool) (guards : List (String × Source.RExpr E Γ .bool))
    (rest : Source.RItems E R M k Γ Δ) (locals : Source.Locals E.layout Γ)
    (state : Source.Locals E.layout [] × Source.St E) (path : List Nat) (calls : List Source.Decl)
    (after : Source.EMState E Γ)
    (evaluated : (LoopExhaustionReference.guardRun G F n entry.2 plan known).run
      (locals, state.2) = (.ok false, after)) :
    Traversal.Leaf G (Program.legacy G.prog) plan
      (Traversal.Config.of (n + 1) (.items F known path calls nps ph
        (recursiveGuardPrefix (entry :: guards) rest) locals) state)
      ⟨Γ, Traversal.point G plan F known nps ph path calls
        (.items ⟨entry.1, entry.2⟩ (recursiveGuardPrefix guards rest)), (locals, state.2), after⟩ := by
  apply Traversal.Leaf.items
  rw [recursive_guard_legacy]
  exact congrArg AM.inject evaluated

open Source.AssumptionV2 in
/-- Exact receipt linkage along the shared guard prefix. Each accepted step
records actual evaluation; the leaf retains the typed remaining annotation,
full metadata and both local/global states. The two paths advance differently. -/
inductive PrefixReceiptLink {E R M k Γ Δ} (G : Source.Glob E) (F : Source.Fr)
    (nps : Nat) (ph : Option (Continuation E)) (plan : Source.FailureExecution.RuntimePlan)
    (known : Bool) (rest : Source.RItems E R M k Γ Δ) (calls : List Source.Decl) :
    Nat → List (String × Source.RExpr E Γ .bool) → Source.Locals E.layout Γ → Source.St E →
      List Nat → List Nat → LoopExhaustionReference.Refusal E → Refusal E → Prop where
  | here (n entry guards locals state after recursivePath segmentPath)
      (evaluated : (LoopExhaustionReference.guardRun G F n entry.2 plan known).run
        (locals, state) = (.ok false, after)) :
      PrefixReceiptLink G F nps ph plan known rest calls (n + 1) (entry :: guards)
        locals state recursivePath segmentPath
        ⟨Γ, ⟨segmentPath, entry.1⟩, entry.2, G, F, n, plan, known, (locals, state), after, evaluated⟩
        ⟨Γ, Traversal.point G plan F known nps ph recursivePath calls
          (.items ⟨entry.1, entry.2⟩ (recursiveGuardPrefix guards rest)), (locals, state), after⟩
  | next {n entry guards locals state after recursivePath segmentPath segment recursive}
      (evaluated : (LoopExhaustionReference.guardRun G F n entry.2 plan known).run
        (locals, state) = (.ok true, after))
      (tail : PrefixReceiptLink G F nps ph plan known rest calls n guards after.1 after.2
        (recursivePath ++ [1]) (segmentPath ++ [0]) segment recursive) :
      PrefixReceiptLink G F nps ph plan known rest calls (n + 1) (entry :: guards)
        locals state recursivePath segmentPath segment recursive

open Source.AssumptionV2 in
/-- Every actual segment-prefix refusal has an exact recursive refusal with the
same complete outer state and a typed, stateful receipt linkage. No matching
hypothesis is assumed, and arbitrary retained continuations are allowed. -/
theorem guardPrefix_refusal_link {E R M k Γ Δ} (G : Source.Glob E) (F : Source.Fr)
    (n nps : Nat) (ph : Option (Continuation E)) (plan : Source.FailureExecution.RuntimePlan)
    (known : Bool) (guards : List (String × Source.RExpr E Γ .bool))
    (rest : Source.RItems E R M k Γ Δ) (locals : Source.Locals E.layout Γ)
    (state : Source.Locals E.layout [] × Source.St E) (recursivePath segmentPath : List Nat)
    (calls : List Source.Decl) (segment : LoopExhaustionReference.Refusal E) (after)
    (refused : LoopExhaustionReference.run G F n nps (ph.map Continuation.erase)
      (guardPrefix guards (.legacy rest)) locals state plan known segmentPath =
        (.error (.refused segment), after)) :
    ∃ recursive, ((family G (Program.legacy G.prog) plan n).items F known recursivePath calls nps ph
      (recursiveGuardPrefix guards rest) locals).run state = (.error (.refused recursive), after) ∧
      PrefixReceiptLink G F nps ph plan known rest calls n guards locals state.2
        recursivePath segmentPath segment recursive := by
  induction guards generalizing n locals state recursivePath segmentPath with
  | nil =>
    cases legacy : (Source.execItems G F n nps (ph.map Continuation.erase) rest locals plan known).run state with
    | mk outcome finalState =>
      cases outcome <;> simp only [guardPrefix, List.foldr_nil, LoopExhaustionReference.run,
        legacy, LoopExhaustionReference.inject, LoopExhaustionReference.liftResult] at refused <;> cases refused
  | cons entry guards ih =>
    cases n with
    | zero => cases refused
    | succ n =>
      change LoopExhaustionReference.run G F (n + 1) nps (ph.map Continuation.erase)
        (.assume entry.1 entry.2 (guardPrefix guards (.legacy rest))) locals state plan known segmentPath = _ at refused
      cases evaluated : (LoopExhaustionReference.guardRun G F n entry.2 plan known).run
        (locals, state.2) with
      | mk outcome next =>
        cases outcome with
        | error why =>
          rw [LoopExhaustionReference.assume_failure G F n nps _ _ _ _ _ _ _ _ _ why next evaluated] at refused
          cases refused
        | ok accepted =>
          cases accepted with
          | false =>
            rw [LoopExhaustionReference.assume_false G F n nps _ _ _ _ _ _ _ _ _ next evaluated] at refused
            cases refused
            refine ⟨_, ?_, PrefixReceiptLink.here n entry guards locals state.2 next recursivePath segmentPath evaluated⟩
            rw [recursive_guardPrefix_step, evaluated]
          | true =>
            rw [LoopExhaustionReference.assume_true G F n nps _ _ _ _ _ _ _ _ _ next evaluated] at refused
            obtain ⟨recursive, execution, linked⟩ := ih n next.1 (state.1, next.2)
              (recursivePath ++ [1]) (segmentPath ++ [0]) refused
            refine ⟨recursive, ?_, PrefixReceiptLink.next evaluated linked⟩
            rw [recursive_guardPrefix_step, evaluated]
            exact execution

end Solidity.Correctness.Lowering.Total.AnnotationInputProposal

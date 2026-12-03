import Solidity.Lowering.G19.AssignmentWhileReset
import Solidity.Correctness.Lowering.Sim.Match.AssociationV2
import Solidity.Correctness.Lowering.Sim.Match.DiagramV2
import Solidity.Correctness.Lowering.Sim.Coverage.SpellingObstruction

/-!
# Unchecked caller spelling

Additive association toward `Solidity.Goals.loweringBySimulationV3`.
The checked and callee-binding branches of AssociationV2 remain unchanged.
Unchecked caller requests are spelled as explicit Source unchecked blocks;
empty raw/resolved blocks have a separate normalization branch. This does not
assert coverage or execution simulation for arbitrary production runs.
-/
namespace Solidity.Correctness.Lowering.Sim.UncheckedV2

open Solidity.Goals.Shrink.Lowering
open Solidity.Lowering.V07 (ContextMap)

/-- Read an unchecked caller in a checked Source frame by making the scope
explicit in the syntax. The original spelling precedes uncheckStmts; all
non-syntax request fields except the checkedness flag are preserved. -/
def wrapped (r : Total.Request) (raw : List RawStmt) : Total.Request :=
  { r with
    input := { r.input with
      raw := [.unchecked raw]
      scope := { r.input.scope with unchecked := false } } }

/-- The resolved statement is the block of exactly the spelled items. Unlike
frozen `Reads`, this also handles a block at a standalone production site. -/
def ReadsBlock (b : Body) (s : Total.SourceProgram) : Prop :=
  Total.SourceProgram.ofStmt b.input.resolved =
    Total.SourceProgram.ofStmt (Source.RStmt.block s.items)

/-- Wrapping operators must come from the actual unchecked syntax transform.
Merely setting the caller flag does not turn a raw checked operator into a
wrapping one. The empty case is a syntactic normalization, not an arbitrary environment
or semantic oracle. Storage typing is retained separately by the association. -/
def Spelling (b : Body) (u : Emitted) : Prop :=
  b.input.scope.unchecked = true ∧
  ((∃ raw s, uncheckStmts raw = .ok b.input.raw ∧
      Total.Spells (wrapped (request b u) raw) s ∧ ReadsBlock b s) ∨
    ((request b u).callee = none ∧ b.input.returnSlots = none ∧
      b.input.scope.overflow = none ∧ b.input.raw = [] ∧
      b.input.resolved = .block .nil))

/-- Extend V2 without changing either of its branches. New spelling retains
placement, local liftability and storage typing, independently of production. -/
def AssocV3 (b : Body) (u : Emitted) (m : ContextMap b.ctx u.Γ) : Prop :=
  AssociationV2.AssocV2 b u m ∨
    (u.Γ = (request b u).context.ctx ∧
      u.output.names = (request b u).context.names ∧ Aligned m ∧
      StorageTyped b.E u.C ∧ Spelling b u)

theorem of_assocV2 {b : Body} {u : Emitted} {m : ContextMap b.ctx u.Γ}
    (h : AssociationV2.AssocV2 b u m) : AssocV3 b u m := Or.inl h

theorem AssocV3.aligned {b : Body} {u : Emitted} {m : ContextMap b.ctx u.Γ}
    (h : AssocV3 b u m) : Aligned m := by
  rcases h with old | new
  · exact old.2.2.1
  · exact new.2.2.1

theorem AssocV3.storageTyped {b : Body} {u : Emitted} {m : ContextMap b.ctx u.Γ}
    (h : AssocV3 b u m) : StorageTyped b.E u.C := by
  rcases h with old | new
  · exact old.storageTyped
  · exact new.2.2.2.1

/-- The exact frozen obstruction fixture, with no change of Source body. -/
theorem unchecked_associated :
    AssocV3 Coverage.uncheckedBody Coverage.uncheckedEmitted ContextMap.empty := by
  refine Or.inr ⟨rfl, rfl, Aligned.nil, ?_, rfl, Or.inr ?_⟩
  · intro x T mem
    cases mem
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The exact obstruction fixture is produced without a kernel-totality hypothesis. -/
theorem unchecked_production : @Coverage.ProductionV2 productionNames Coverage.uncheckedBody Coverage.uncheckedEmitted := by
  letI : FreshNames := productionNames
  refine ⟨⟨rfl, ?_⟩, ⟨?_, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩
  · simp only [Coverage.uncheckedBody, Coverage.body, Coverage.uncheckedEmitted, lowerAt, lowerLoops, lowerList]; rfl
  · change (((elabStmtsP Coverage.uncheckedEmitted.C []).run _).run _).run _ = _; rw [elabStmtsP_nil]; rfl
end UncheckedV2

/-- The diagram for ls3b-coverage-v3 and ls3-lowering-compose. Only association
changes: fuel transport, value relation and global relation are frozen v1's. -/
def diagramV3 : Solidity.Goals.Shrink.Lowering.Diagram :=
  { diagram with Assoc := UncheckedV2.AssocV3 }

namespace UncheckedV2

open Solidity.Goals.Shrink.Lowering
open Solidity.Lowering.V07 (ContextMap)

/-- Every Source state has an initially matching target, with no run premise. -/
theorem initial_matching (b : Body) (u : Emitted) (m : ContextMap b.ctx u.Γ)
    (h : diagramV3.Assoc b u m) (src : Source.EMState b.E b.ctx) :
    ∃ tgt : State u.C u.Γ,
      m.Related (fun τ v => diagramV3.valRel τ v) src.1 tgt.env ∧
        diagramV3.globRel src.2 tgt := by
  have h : AssocV3 b u m := h
  obtain ⟨env, related⟩ := h.aligned.locals b.E.layout u.C [] src.1
  obtain ⟨storage, funds, glob⟩ := globRel_total h.storageTyped src.2 env
  exact ⟨_, related, glob⟩

/-- Total matching at the unchanged transactional FrameRel frames. -/
theorem frame_matching [FreshNames] : diagramV3.FrameTotal := by
  intro b u m _ _ assoc G F static checked src
  have h : AssocV3 b u m := assoc
  obtain ⟨env, related⟩ := h.aligned.locals b.E.layout u.C [] src.1
  obtain ⟨⟨storage, H, heap, env', funds, tx⟩, rfl, same, glob, frame⟩ :=
    globRel_frame h.storageTyped src.2 env G F static checked
  cases same
  exact ⟨_, related, glob, frame⟩

/-- Normalizing an empty unchecked block preserves its completed execution.
The extra horizon accounts for entering the explicit unchecked wrapper. -/
theorem empty_normalization {E : Source.Env} {R : List Source.STy}
    {M loop : Bool} {Γ : Source.RCtx} (G : Source.Glob E) (F : Source.Fr)
    (n nps : Nat) (ph : Option (Source.Ph E)) (ls : Source.Locals E.layout Γ) :
    Source.execS G F (n + 3) nps ph
      (Source.RStmt.block (.unchecked .nil .nil) : Source.RStmt E R M ⟨loop, false⟩ Γ Γ) ls =
    Source.execS G F (n + 2) nps ph
      (Source.RStmt.block .nil : Source.RStmt E R M ⟨loop, false⟩ Γ Γ) ls := by
  simp only [Source.execS, Source.execItems, pure_bind,
    Solidity.Lowering.G19.AssignmentWhileReset.restore_self, Source.EM.lift,
    Source.Out.close]

/-- An unchecked wrapper changes only the interior frame and one execution horizon.
This is equality of complete actions: arbitrary effects, local restoration failures,
abrupt exits, failure plans and calldata knowledge are retained without a run premise. -/
theorem unchecked_block_action {E : Source.Env} {R : List Source.STy}
    {M loop : Bool} {Γ Δ : Source.RCtx} (G : Source.Glob E) (F : Source.Fr)
    (n nps : Nat) (ph : Option (Source.Ph E))
    (items : Source.RItems E R M ⟨loop, true⟩ Γ Δ) (ls : Source.Locals E.layout Γ)
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool) :
    Source.execS G F (n + 3) nps ph (.block (.unchecked items .nil)) ls plan known =
      Source.execS G {F with checked := false} (n + 2) nps ph (.block items) ls plan known := by
  funext state
  change (Source.execS G F (n + 3) nps ph (.block (.unchecked items .nil)) ls plan known).run state =
    (Source.execS G {F with checked := false} (n + 2) nps ph (.block items) ls plan known).run state
  rw [Source.execS, Source.Hoare.run_bind, Source.execItems, Source.Hoare.run_bind,
    Source.execS, Source.Hoare.run_bind]
  rcases ran : (Source.execItems G {F with checked := false} (n + 1) nps ph
    items ls plan known).run state with ⟨result, after⟩
  cases result with
  | error err => rfl
  | ok out =>
    cases out with
    | normal locals =>
      cases restored : locals.restore Γ with
      | error err => simp only [Source.Out.close, Source.EM.lift, restored]; rfl
      | ok closed =>
        simp only [Source.Out.close, Source.EM.lift, restored, Source.execItems,
          Solidity.Lowering.G19.AssignmentWhileReset.restore_self, pure_bind]
        rfl
    | brk locals => rfl
    | cont locals => rfl
    | ret locals => rfl

/-- Scope exit precedes the suffix, which resumes in the original caller frame.
All abrupt exits and errors bypass the suffix; the complete state and failure
parameters are retained, including when restoring the local scope fails. -/
theorem unchecked_suffix_action {E : Source.Env} {R : List Source.STy}
    {M loop : Bool} {Γ Δ Θ : Source.RCtx} (G : Source.Glob E) (F : Source.Fr)
    (n nps : Nat) (ph : Option (Source.Ph E))
    (items : Source.RItems E R M ⟨loop, true⟩ Γ Δ)
    (rest : Source.RItems E R M ⟨loop, false⟩ Γ Θ) (ls : Source.Locals E.layout Γ)
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool) :
    Source.execItems G F (n + 1) nps ph (.unchecked items rest) ls plan known = (do
      match ← Source.execS G {F with checked := false} (n + 1) nps ph (.block items) ls plan known with
      | .normal next => Source.execItems G F n nps ph rest next plan known
      | .brk next => pure (.brk next)
      | .cont next => pure (.cont next)
      | .ret next => pure (.ret next)) := by
  rw [Source.execItems, Source.execS, bind_assoc]
  apply congrArg (fun continuation : Source.Out E.layout Γ Δ →
      Source.EM E [] (Source.Out E.layout Γ Θ) =>
    Source.execItems G {F with checked := false} n nps ph items ls plan known >>= continuation)
  funext out
  cases out with
  | normal locals =>
    cases restored : locals.restore Γ <;>
      simp only [Source.Out.close, Source.EM.lift, restored, pure_bind] <;> rfl
  | brk locals => rfl
  | cont locals => rfl
  | ret locals => rfl


/-- The wrapper and the unchecked-frame body have exactly the same completed
results across all horizons, including full failure state and abrupt exits.
Timeout is only horizon exhaustion; this makes no semantic divergence claim. -/
theorem unchecked_completed_iff {E : Source.Env} {R : List Source.STy}
    {M loop : Bool} {Γ Δ : Source.RCtx} (G : Source.Glob E) (F : Source.Fr)
    (nps : Nat) (ph : Option (Source.Ph E))
    (items : Source.RItems E R M ⟨loop, true⟩ Γ Δ) (ls : Source.Locals E.layout Γ)
    (state : Source.Locals E.layout [] × Source.St E)
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool)
    (result : Except Source.Halt (Source.Out E.layout Γ Γ) ×
      (Source.Locals E.layout [] × Source.St E))
    (done : result.1 ≠ .error .timeout) :
    (∃ n, (Source.execS G F n nps ph (.block (.unchecked items .nil)) ls plan known).run state = result) ↔
    (∃ n, (Source.execS G {F with checked := false} n nps ph (.block items) ls plan known).run state = result) := by
  constructor
  · rintro ⟨n, ran⟩
    cases n with
    | zero => exact False.elim (done (congrArg Prod.fst ran).symm)
    | succ n =>
      cases n with
      | zero => exact False.elim (done (congrArg Prod.fst ran).symm)
      | succ n =>
        cases n with
        | zero => exact False.elim (done (congrArg Prod.fst ran).symm)
        | succ n =>
          exact ⟨n + 2, by rw [unchecked_block_action] at ran; exact ran⟩
  · rintro ⟨n, ran⟩
    cases n with
    | zero => exact False.elim (done (congrArg Prod.fst ran).symm)
    | succ n =>
      cases n with
      | zero => exact False.elim (done (congrArg Prod.fst ran).symm)
      | succ n => exact ⟨n + 3, by rw [unchecked_block_action]; exact ran⟩


/-- Having no completed horizon is invariant under the unchecked wrapper.
This retains every failure and stuck result as completion, without equating
finite-horizon timeout with divergence of an external execution. -/
theorem unchecked_all_timeout_iff {E : Source.Env} {R : List Source.STy}
    {M loop : Bool} {Γ Δ : Source.RCtx} (G : Source.Glob E) (F : Source.Fr)
    (nps : Nat) (ph : Option (Source.Ph E))
    (items : Source.RItems E R M ⟨loop, true⟩ Γ Δ) (ls : Source.Locals E.layout Γ)
    (state : Source.Locals E.layout [] × Source.St E)
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool) :
    (∀ n, ((Source.execS G F n nps ph (.block (.unchecked items .nil)) ls plan known).run state).1 = .error .timeout) ↔
    (∀ n, ((Source.execS G {F with checked := false} n nps ph (.block items) ls plan known).run state).1 = .error .timeout) := by
  constructor
  · intro all n
    apply Classical.byContradiction
    intro completed
    obtain ⟨j, same⟩ := (unchecked_completed_iff G F nps ph items ls state plan known _ completed).mpr ⟨n, rfl⟩
    exact completed (by rw [← same]; exact all j)
  · intro all n
    apply Classical.byContradiction
    intro completed
    obtain ⟨j, same⟩ := (unchecked_completed_iff G F nps ph items ls state plan known _ completed).mp ⟨n, rfl⟩
    exact completed (by rw [← same]; exact all j)


/-- The full V3 per-run consumer obligation, under the registered production
names. This retains both association branches and every forward/backward run
clause. It is an obligation, not an assertion that the producer cases are proved. -/
def RunsV3 : Prop :=
  letI : FreshNames := productionNames
  ∀ (b : Body) (u : Emitted) (m : ContextMap b.ctx u.Γ),
    Production b u → Accepted u → AssocV3 b u m → RunSim₂ b u m

/-- The additive consumer is exactly the frame-aware simulation contract.
Only this adapter is proved here: supplying `RunsV3`, coverage and session
lifting remains separate, including actual callback and suffix provenance. -/
theorem runsV3_iff_simulates :
    RunsV3 ↔ (letI : FreshNames := productionNames; diagramV3.SimulatesV2) := by
  letI : FreshNames := productionNames
  constructor
  · intro runs
    refine ⟨?_, ?_, diagram_relations.2.2, runs⟩
    · intro Dl C H v b related
      exact diagram_relations.1 (C := C) (H := H) v b related
    · intro Dl C H t v x related
      exact diagram_relations.2.1 (C := C) (H := H) t v x related
  · intro simulates
    exact simulates.2.2.2

private theorem literal_value (C : Contract) (Γ : NCtx) (k : PrimTy) (z : Int)
    (numeric : k = .int ∨ k = .uint) {p : PrimTy} {v : Val C Γ.ctx p}
    (typed : (litAt C Γ k z >>= fun s => Except.ok (TExpr.val k (.simple s))) =
      .ok (.val p v)) :
    ∃ w : p.Denote, PrimTy.num? w = some z ∧
      ∀ state : State C Γ.ctx, v.evalT state = .ok w := by
  rcases numeric with rfl | rfl
  · unfold litAt at typed
    split at typed
    · rename_i range
      cases typed
      exact ⟨⟨z, range⟩, rfl, fun _ => rfl⟩
    · cases typed
  · unfold litAt at typed
    split at typed
    · rename_i range
      cases typed
      exact ⟨⟨z, range⟩, rfl, fun _ => rfl⟩
    · cases typed

/-- Successful constant folding followed by actual synthesis denotes the exact
rational quotient in every target state. Both stage receipts are retained;
this does not identify a production callback or discharge Source admission. -/
theorem folded_rational_value (C : Contract) [FreshNames] (Γ : NCtx)
    (e folded : RawExpr) {an ad : Int} {p : PrimTy} {v : Val C Γ.ctx p}
    (raw : e.constRat? = some (an, ad)) (foldedRun : e.foldConst = .ok folded)
    (typed : synth C Γ folded = .ok (.val p v)) :
    ∃ w : p.Denote, PrimTy.num? w = some (an / ad) ∧
      ∀ state : State C Γ.ctx, v.evalT state = .ok w := by
  simp only [RawExpr.foldConst, raw] at foldedRun
  split at foldedRun
  · cases foldedRun
  · split at foldedRun
    · rename_i negative
      cases foldedRun
      rw [synth] at typed
      obtain ⟨w, observed, run⟩ := literal_value C Γ .int
        (-(an / ad).natAbs) (Or.inl rfl) typed
      refine ⟨w, ?_, run⟩
      rw [← Int.eq_neg_natAbs_of_nonpos (Int.le_of_lt negative)] at observed
      exact observed
    · rename_i nonnegative
      cases foldedRun
      rw [synth] at typed
      obtain ⟨w, observed, run⟩ := literal_value C Γ .uint
        (an / ad).toNat (Or.inr rfl) typed
      refine ⟨w, ?_, run⟩
      rw [Int.toNat_of_nonneg (Int.le_of_not_gt nonnegative)] at observed
      exact observed

end UncheckedV2
end Solidity.Correctness.Lowering.Sim

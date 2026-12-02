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

end UncheckedV2
end Solidity.Correctness.Lowering.Sim

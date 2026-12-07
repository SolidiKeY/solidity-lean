import Solidity.Correctness.Lowering.Sim.Match.CheckedOverflowV4
import Solidity.Correctness.Lowering.Sim.Match.ConstructorV4
import Solidity.Correctness.Lowering.Sim.Match.OrdinaryCalleeV4

/-! Additive association only. Execution simulation and accepted-input coverage
remain obligations of the producers and consumers of `loweringBySimulationV3`. -/
namespace Solidity.Correctness.Lowering.Sim

open Solidity.Goals.Shrink.Lowering
open Solidity.Lowering.V07 (ContextMap)

namespace DiagramV4

/-- Union of the exact published producer interfaces, including every V3 case. -/
def Assoc (b : Body) (u : Emitted) (m : ContextMap b.ctx u.Γ) : Prop :=
  CheckedOverflowV4.AssocV4 b u m ∨ ConstructorV4.AssocV4 b u m

/-- Exact elimination exposes the old branch, checked loop and constructor witness. -/
theorem assoc_iff {b u m} : Assoc b u m ↔
    UncheckedV2.AssocV3 b u m ∨
    (b.site = .loop ∧ u.Γ = (request b u).context.ctx ∧
      u.output.names = (request b u).context.names ∧ Aligned m ∧ StorageTyped b.E u.C ∧
      ∃ s, CheckedOverflowV4.produce (request b u) = some s ∧
        CheckedOverflowV4.Spelling (request b u) s ∧ CheckedOverflowV4.Reads b s) ∨
    Nonempty (ConstructorV4.Witness b u m) := by
  constructor
  · rintro ((old | checked) | (old | ctor))
    · exact Or.inl old
    · exact Or.inr (Or.inl checked)
    · exact Or.inl old
    · exact Or.inr (Or.inr ctor)
  · rintro (old | checked | ctor)
    · exact Or.inl (Or.inl old)
    · exact Or.inl (Or.inr checked)
    · exact Or.inr (Or.inr ctor)

theorem of_assocV3 {b u m} (h : UncheckedV2.AssocV3 b u m) : Assoc b u m :=
  Or.inl (Or.inl h)

theorem of_checked {b u m} (h : CheckedOverflowV4.AssocV4 b u m) : Assoc b u m :=
  Or.inl h

theorem of_constructor {b u m} (h : ConstructorV4.AssocV4 b u m) : Assoc b u m :=
  Or.inr h

/-- Constructor captures retain precisely their producer alignment contract. -/
theorem Assoc.captureAligned {b u m} (h : Assoc b u m) :
    ConstructorV4.CaptureAligned m := by
  rcases h with checked | old | ctor
  · exact ConstructorV4.captureAligned_of_aligned checked.aligned
  · exact ConstructorV4.captureAligned_of_aligned old.aligned
  · obtain ⟨w⟩ := ctor
    exact w.aligned

theorem Assoc.storageTyped {b u m} (h : Assoc b u m) : StorageTyped b.E u.C := by
  rcases h with checked | old | ctor
  · exact checked.storageTyped
  · exact old.storageTyped
  · obtain ⟨w⟩ := ctor
    exact w.typed

/-- At loops the constructor interface adds no association. -/
theorem loop_iff {b u m} (loop : b.site = .loop) :
    Assoc b u m ↔ CheckedOverflowV4.AssocV4 b u m := by
  constructor
  · rintro (checked | ctor)
    · exact checked
    · exact Or.inl ((ConstructorV4.loop_iff loop).mp ctor)
  · exact of_checked

end DiagramV4

/-- Exact additive successor: only association changes from frozen V3. -/
def diagramV4 : Diagram := { diagramV3 with Assoc := DiagramV4.Assoc }

namespace DiagramV4

/-- Initial total matching requires no global alignment assumption. -/
theorem initial_matching (b : Body) (u : Emitted) (m : ContextMap b.ctx u.Γ)
    (h : diagramV4.Assoc b u m) (src : Source.EMState b.E b.ctx) :
    ∃ tgt : State u.C u.Γ,
      m.Related (fun τ v => diagramV4.valRel τ v) src.1 tgt.env ∧
        diagramV4.globRel src.2 tgt := by
  have h : Assoc b u m := h
  obtain ⟨env, related⟩ := h.captureAligned.locals b.E.layout u.C [] src.1
  obtain ⟨storage, funds, glob⟩ := globRel_total h.storageTyped src.2 env
  exact ⟨_, related, glob⟩

/-- Matching at exactly the original non-static, checked transactional frames. -/
theorem frame_matching [FreshNames] : diagramV4.FrameTotal := by
  intro b u m _ _ assoc G F static checked src
  have h : Assoc b u m := assoc
  obtain ⟨env, related⟩ := h.captureAligned.locals b.E.layout u.C [] src.1
  obtain ⟨⟨storage, H, heap, env', funds, tx⟩, rfl, same, glob, frame⟩ :=
    globRel_frame h.storageTyped src.2 env G F static checked
  cases same
  exact ⟨_, related, glob, frame⟩

/-- Same-input checked association retains every original production receipt. -/
theorem checked_associated (b : Body) (u : Emitted) (loop : b.site = .loop)
    (production : @ProductionV2 productionNames b u) (accepted : Accepted u)
    (s : Total.SourceProgram) (produced : CheckedOverflowV4.produce (request b u) = some s) :
    ∃ b' : Body, b'.SameInput b ∧ @ProductionV2 productionNames b' u ∧
      Accepted u ∧ ∃ m, diagramV4.Assoc b' u m := by
  obtain ⟨b', same, receipt, accepted, m, assoc⟩ := CheckedOverflowV4.associated
    b u loop production.1 production.2.1 production.2.2 accepted s produced
  exact ⟨b', same, receipt, accepted, m, of_checked assoc⟩

/-- A constructor witness retains its actual receipt, alignment and slot placement. -/
theorem constructor_associated (original : Body) {b u m}
    (same : b.SameInput original) (w : ConstructorV4.Witness b u m)
    (accepted : Accepted u) :
    ∃ b' : Body, b'.SameInput original ∧ @ProductionV2 productionNames b' u ∧
      Accepted u ∧ ∃ m', diagramV4.Assoc b' u m' :=
  ⟨b, same, w.receipt, accepted, m, of_constructor (Or.inr ⟨w⟩)⟩


/-- Exact receipt of the width-preserving checked producer, with its placement. -/
def WidthAssoc (b : Body) (u : Emitted) (m : ContextMap b.ctx u.Γ) : Prop :=
  b.site = .loop ∧ u.Γ = (request b u).context.ctx ∧
    u.output.names = (request b u).context.names ∧ Aligned m ∧ StorageTyped b.E u.C ∧
    ∃ s, CheckedOverflowV4.produceWidths (request b u) = some s ∧
      CheckedOverflowV4.Reads b s

/-- Add width-preserving receipts without changing any published V4 branch. -/
def AssocWidths (b : Body) (u : Emitted) (m : ContextMap b.ctx u.Γ) : Prop :=
  Assoc b u m ∨ WidthAssoc b u m

theorem assocWidths_iff {b u m} : AssocWidths b u m ↔
    CheckedOverflowV4.AssocV4 b u m ∨ ConstructorV4.AssocV4 b u m ∨
      WidthAssoc b u m := by
  simp only [AssocWidths, Assoc, or_assoc]

theorem of_assocV4 {b u m} (h : Assoc b u m) : AssocWidths b u m := Or.inl h

theorem AssocWidths.captureAligned {b u m} (h : AssocWidths b u m) :
    ConstructorV4.CaptureAligned m := by
  rcases h with old | width
  · exact old.captureAligned
  · exact ConstructorV4.captureAligned_of_aligned width.2.2.2.1

theorem AssocWidths.storageTyped {b u m} (h : AssocWidths b u m) :
    StorageTyped b.E u.C := by
  rcases h with old | width
  · exact old.storageTyped
  · exact width.2.2.2.2.1

/-- Loops retain the old checked interface and the exact new width receipt. -/
theorem loopWidths_iff {b u m} (loop : b.site = .loop) :
    AssocWidths b u m ↔ CheckedOverflowV4.AssocV4 b u m ∨ WidthAssoc b u m := by
  simp only [AssocWidths, loop_iff loop]

end DiagramV4

/-- Width-preserving additive successor; all V3 non-association fields stay fixed. -/
def diagramV4Widths : Diagram := { diagramV4 with Assoc := DiagramV4.AssocWidths }

namespace DiagramV4

theorem initial_matchingWidths (b : Body) (u : Emitted) (m : ContextMap b.ctx u.Γ)
    (h : diagramV4Widths.Assoc b u m) (src : Source.EMState b.E b.ctx) :
    ∃ tgt : State u.C u.Γ,
      m.Related (fun τ v => diagramV4Widths.valRel τ v) src.1 tgt.env ∧
        diagramV4Widths.globRel src.2 tgt := by
  have h : AssocWidths b u m := h
  obtain ⟨env, related⟩ := h.captureAligned.locals b.E.layout u.C [] src.1
  obtain ⟨storage, funds, glob⟩ := globRel_total h.storageTyped src.2 env
  exact ⟨_, related, glob⟩

/-- Exactly the original frame conditions, including for constructor captures. -/
theorem frame_matchingWidths [FreshNames] : diagramV4Widths.FrameTotal := by
  intro b u m _ _ assoc G F static checked src
  have h : AssocWidths b u m := assoc
  obtain ⟨env, related⟩ := h.captureAligned.locals b.E.layout u.C [] src.1
  obtain ⟨⟨storage, H, heap, env', funds, tx⟩, rfl, same, glob, frame⟩ :=
    globRel_frame h.storageTyped src.2 env G F static checked
  cases same
  exact ⟨_, related, glob, frame⟩

/-- Consume the producer's exact receipt, preserving the original input contract. -/
theorem width_associated (b : Body) (u : Emitted) (loop : b.site = .loop)
    (production : @ProductionV2 productionNames b u) (accepted : Accepted u)
    (s : Total.SourceProgram)
    (produced : CheckedOverflowV4.produceWidths (request b u) = some s) :
    ∃ b' : Body, b'.SameInput b ∧ @ProductionV2 productionNames b' u ∧
      Accepted u ∧ ∃ m, diagramV4Widths.Assoc b' u m := by
  obtain ⟨b', same, receipt, accepted, m, loop, placed, names, aligned, typed, hp, reads⟩ :=
    CheckedOverflowV4.width_produced_body b u loop production accepted s produced
  exact ⟨b', same, receipt, accepted, m,
    Or.inr ⟨loop, placed, names, aligned, typed, s, hp, reads⟩⟩

/-- Retain every width-diagram branch and the exact ordinary producer interface. -/
def AssocOrdinary (b : Body) (u : Emitted) (m : ContextMap b.ctx u.Γ) : Prop :=
  AssocWidths b u m ∨ OrdinaryCalleeV4.AssocV4 b u m

/-- Exact elimination adds only an ordinary witness to the previous diagram. -/
theorem assocOrdinary_iff {b u m} : AssocOrdinary b u m ↔
    AssocWidths b u m ∨ Nonempty (OrdinaryCalleeV4.Witness b u m) := by
  constructor
  · rintro (old | ctor | ordinary)
    · exact Or.inl old
    · exact Or.inl (of_assocV4 (of_constructor ctor))
    · exact Or.inr ordinary
  · rintro (old | ordinary)
    · exact Or.inl old
    · exact Or.inr (Or.inr ordinary)

/-- Every prior branch injects unchanged. -/
theorem of_widths {b u m} (h : AssocWidths b u m) : AssocOrdinary b u m := Or.inl h

/-- Consume the producer's association with all its original hypotheses. -/
theorem of_ordinary {b u m} (h : OrdinaryCalleeV4.AssocV4 b u m) :
    AssocOrdinary b u m := Or.inr h

/-- Ordinary captures keep their thinning, without a new global alignment premise. -/
theorem AssocOrdinary.captureAligned {b u m} (h : AssocOrdinary b u m) :
    ConstructorV4.CaptureAligned m := h.elim (fun h => h.captureAligned) (fun h => h.captureAligned)

/-- Storage typing is supplied by each original branch. -/
theorem AssocOrdinary.storageTyped {b u m} (h : AssocOrdinary b u m) :
    StorageTyped b.E u.C := h.elim (fun h => h.storageTyped) (fun h => h.storageTyped)

/-- Ordinary witnesses add no loop cases and remove none. -/
theorem loopOrdinary_iff {b u m} (loop : b.site = .loop) :
    AssocOrdinary b u m ↔ AssocWidths b u m := by
  constructor
  · rintro (old | ordinary)
    · exact old
    · exact of_assocV4 (of_assocV3 ((OrdinaryCalleeV4.loop_iff loop).mp ordinary))
  · exact of_widths

end DiagramV4

/-- Ordinary additive successor; every non-association field remains frozen V3. -/
def diagramV4Ordinary : Diagram := { diagramV4Widths with Assoc := DiagramV4.AssocOrdinary }

namespace DiagramV4

/-- Initial matching reuses the producer's capture-aware construction. -/
theorem initial_matchingOrdinary {b u m} (h : AssocOrdinary b u m)
    (src : Source.EMState b.E b.ctx) :
    ∃ tgt : State u.C u.Γ, m.Related (fun τ v => diagramV4Ordinary.valRel τ v)
      src.1 tgt.env ∧ diagramV4Ordinary.globRel src.2 tgt :=
  OrdinaryCalleeV4.initial_matching_of_alignment h.captureAligned h.storageTyped src

/-- Transactional frames retain exactly the original static and checked conditions. -/
theorem frame_matchingOrdinary [FreshNames] : diagramV4Ordinary.FrameTotal := by
  intro b u m _ _ assoc G F static checked src
  have h : AssocOrdinary b u m := assoc
  exact OrdinaryCalleeV4.frame_matching_of_alignment h.captureAligned h.storageTyped
    G F static checked src

/-- Preserve SameInput, the complete actual production receipt and acceptance. -/
theorem ordinary_associated (original : Body) {b u m}
    (same : b.SameInput original) (w : OrdinaryCalleeV4.Witness b u m)
    (accepted : Accepted u) :
    ∃ b' : Body, b'.SameInput original ∧ @ProductionV2 productionNames b' u ∧
      Accepted u ∧ ∃ m', diagramV4Ordinary.Assoc b' u m' :=
  ⟨b, same, w.receipt, accepted, m, of_ordinary (Or.inr ⟨w⟩)⟩

/-- Structural mixed-tail arithmetic derives producer success before entering the
shared diagram. Actual lowering/elaboration and acceptance remain required. -/
theorem mixed_width_arithmetic_associated (b : Body) (u : Emitted)
    (loop : b.site = .loop)
    (family : CheckedOverflowV4.MixedWidthArithmeticHeadInput (request b u))
    (production : @ProductionV2 productionNames b u) (accepted : Accepted u) :
    ∃ b' : Body, b'.SameInput b ∧ @ProductionV2 productionNames b' u ∧
      Accepted u ∧ ∃ m, diagramV4Ordinary.Assoc b' u m := by
  obtain ⟨s, produced⟩ := family.produced
  obtain ⟨b', same, receipt, accepted, m, assoc⟩ :=
    width_associated b u loop production accepted s produced
  exact ⟨b', same, receipt, accepted, m, of_widths assoc⟩

end DiagramV4
end Solidity.Correctness.Lowering.Sim

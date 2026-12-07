import Solidity.Examples.Lowering.Sim.OrdinaryCalleeV4
import Solidity.Correctness.Lowering.Sim.Match.DiagramV4
import Solidity.Examples.Lowering.Sim.CheckedOverflowV4
import Solidity.Examples.Lowering.Sim.ConstructorV4
import Solidity.Correctness.Lowering.Sim.CoverageV3.Loop

namespace Solidity.Examples.Lowering.Sim.DiagramV4
open Solidity.Correctness.Lowering
open Solidity.Correctness.Lowering.Sim
open Solidity.Goals.Shrink.Lowering
open Solidity.Lowering.V07 (ContextMap)
local instance : FreshNames := productionNames

/-- Loop fixture 1a8107d954d3 retains its exact production input and output. -/
theorem checked_site_identity :
    CheckedOverflowV4.emptyBody = CoverageV3.Loop.overflowBody ∧
    CheckedOverflowV4.emptyEmitted = CoverageV3.Loop.overflowEmitted := ⟨rfl, rfl⟩

/-- Constructor fixture 579bd4adf3ad retains its exact production input/output. -/
theorem constructor_site_identity :
    ConstructorV4.constructorBody = CoverageV3.Callee.constructorBody ∧
    ConstructorV4.constructorEmitted = CoverageV3.Callee.constructorEmitted := ⟨rfl, rfl⟩

/-- The actual old unchecked production survives without changing its body. -/
theorem old_control :
    @ProductionV2 productionNames Coverage.uncheckedBody Coverage.uncheckedEmitted ∧
    Accepted Coverage.uncheckedEmitted ∧
    diagramV4.Assoc Coverage.uncheckedBody Coverage.uncheckedEmitted ContextMap.empty :=
  ⟨UncheckedV2.unchecked_production, .nil,
    Sim.DiagramV4.of_assocV3 UncheckedV2.unchecked_associated⟩

/-- The actual checked loop has same-input association with its receipts intact. -/
theorem checked_control : ∃ b, b.SameInput CheckedOverflowV4.emptyBody ∧
    @ProductionV2 productionNames b CheckedOverflowV4.emptyEmitted ∧
    Accepted CheckedOverflowV4.emptyEmitted ∧
    ∃ m, diagramV4.Assoc b CheckedOverflowV4.emptyEmitted m := by
  exact Sim.DiagramV4.checked_associated _ _ rfl CheckedOverflowV4.empty_production
    CheckedOverflowV4.empty_accepted _ CheckedOverflowV4.empty_produced

/-- This checked site genuinely requires an additive branch. -/
theorem checked_not_old (b : Body) (same : b.SameInput CheckedOverflowV4.emptyBody)
    (m : ContextMap b.ctx CheckedOverflowV4.emptyEmitted.Γ) :
    ¬ diagramV3.Assoc b CheckedOverflowV4.emptyEmitted m :=
  CoverageV3.Loop.overflow_unassociated b same m

/-- The genuine constructor witness carries its actual production receipt. -/
theorem constructor_control : ∃ b, b.SameInput ConstructorV4.constructorBody ∧
    @ProductionV2 productionNames b ConstructorV4.constructorEmitted ∧
    Accepted ConstructorV4.constructorEmitted ∧
    ∃ m, diagramV4.Assoc b ConstructorV4.constructorEmitted m := by
  obtain ⟨b, same, m, ⟨w⟩⟩ := ConstructorV4.constructor_witness
  exact Sim.DiagramV4.constructor_associated _ same w ConstructorV4.constructor_accepted

/-- This constructor site also genuinely requires an additive branch. -/
theorem constructor_not_old (b : Body) (same : b.SameInput ConstructorV4.constructorBody)
    (m : ContextMap b.ctx ConstructorV4.constructorEmitted.Γ) :
    ¬ diagramV3.Assoc b ConstructorV4.constructorEmitted m :=
  ConstructorV4.constructor_no_sameInput b same m

/-- At the actual constructor site, exact elimination must return its witness. -/
theorem constructor_branch {b : Body} (same : b.SameInput ConstructorV4.constructorBody)
    {m : ContextMap b.ctx ConstructorV4.constructorEmitted.Γ}
    (h : diagramV4.Assoc b ConstructorV4.constructorEmitted m) :
    Nonempty (Sim.ConstructorV4.Witness b ConstructorV4.constructorEmitted m) := by
  rcases (Sim.DiagramV4.assoc_iff).mp h with old | checked | ctor
  · exact False.elim (constructor_not_old b same m old)
  · have loop := checked.1
    rw [same.1] at loop
    cases loop
  · exact ctor

/-- The actual checked-loop site cannot acquire a constructor branch. -/
theorem checked_branch {b : Body} (same : b.SameInput CheckedOverflowV4.emptyBody)
    {m : ContextMap b.ctx CheckedOverflowV4.emptyEmitted.Γ}
    (h : diagramV4.Assoc b CheckedOverflowV4.emptyEmitted m) :
    Sim.CheckedOverflowV4.AssocV4 b CheckedOverflowV4.emptyEmitted m :=
  (Sim.DiagramV4.loop_iff same.1).mp h

/-- The actual checked production matches every Source initial state. -/
theorem checked_initial : ∃ b : Body, b.SameInput CheckedOverflowV4.emptyBody ∧
    ∃ m : ContextMap b.ctx CheckedOverflowV4.emptyEmitted.Γ,
      ∀ src : Source.EMState b.E b.ctx,
        ∃ tgt : State CheckedOverflowV4.emptyEmitted.C CheckedOverflowV4.emptyEmitted.Γ,
          m.Related (fun τ v => diagramV4.valRel τ v) src.1 tgt.env ∧
            diagramV4.globRel src.2 tgt := by
  obtain ⟨b, same, _, _, m, assoc⟩ := checked_control
  exact ⟨b, same, m, Sim.DiagramV4.initial_matching b _ m assoc⟩

/-- Restoring V3 association recovers the complete original diagram record. -/
example : { diagramV4 with Assoc := diagramV3.Assoc } = diagramV3 := rfl

/-- Frozen V3 fuel transport is definitionally unchanged. -/
example : diagramV4.fuel = diagramV3.fuel := rfl
/-- Frozen V3 value relation is definitionally unchanged. -/
example : @diagramV4.valRel = @diagramV3.valRel := rfl
/-- Frozen V3 global relation is definitionally unchanged. -/
example : @diagramV4.globRel = @diagramV3.globRel := rfl
/-- Exactly the original transactional frame-total contract is inhabited. -/
example : diagramV4.FrameTotal := Sim.DiagramV4.frame_matching

/-- Constructor association retains capture alignment, without an Aligned premise. -/
example {b u m} (w : Sim.ConstructorV4.Witness b u m) :
    Sim.ConstructorV4.CaptureAligned m :=
  (Sim.DiagramV4.of_constructor (Or.inr ⟨w⟩)).captureAligned


/-- Actual old, checked and constructor controls all inject unchanged. -/
theorem widths_old_control :
    diagramV4Widths.Assoc Coverage.uncheckedBody Coverage.uncheckedEmitted ContextMap.empty :=
  Sim.DiagramV4.of_assocV4 old_control.2.2

theorem widths_checked_control : ∃ b, b.SameInput CheckedOverflowV4.emptyBody ∧
    @ProductionV2 productionNames b CheckedOverflowV4.emptyEmitted ∧
    Accepted CheckedOverflowV4.emptyEmitted ∧
    ∃ m, diagramV4Widths.Assoc b CheckedOverflowV4.emptyEmitted m := by
  obtain ⟨b, same, receipt, accepted, m, assoc⟩ := checked_control
  exact ⟨b, same, receipt, accepted, m, Sim.DiagramV4.of_assocV4 assoc⟩

theorem widths_constructor_control : ∃ b, b.SameInput ConstructorV4.constructorBody ∧
    @ProductionV2 productionNames b ConstructorV4.constructorEmitted ∧
    Accepted ConstructorV4.constructorEmitted ∧
    ∃ m, diagramV4Widths.Assoc b ConstructorV4.constructorEmitted m := by
  obtain ⟨b, same, receipt, accepted, m, assoc⟩ := constructor_control
  exact ⟨b, same, receipt, accepted, m, Sim.DiagramV4.of_assocV4 assoc⟩

/-- The accepted empty uint8-local input survives with arbitrary caller state. -/
theorem widths_narrow_control (next : Nat) (memo : CallMemo) (sc : ElabScope) :
    let Γ : ECtx := [("x", .val .uint 8 [])]
    let b := CheckedOverflowV4.callerBody Γ next memo sc
    let u := CheckedOverflowV4.callerEmitted { vars := [] } Γ next memo sc
    ∃ b', b'.SameInput b ∧ @ProductionV2 productionNames b' u ∧ Accepted u ∧
      ∃ m, diagramV4Widths.Assoc b' u m := by
  obtain ⟨s, produced⟩ := CheckedOverflowV4.integer_caller_width_produced
    [("x", Source.IntTy.u8)] next memo sc
  exact Sim.DiagramV4.width_associated _ _ rfl
    (CheckedOverflowV4.caller_production _ _ _ _ _)
    (CheckedOverflowV4.caller_accepted _ _ _ _ _) s produced

example : { diagramV4Widths with Assoc := diagramV3.Assoc } = diagramV3 := rfl
example : diagramV4Widths.FrameTotal := Sim.DiagramV4.frame_matchingWidths
example {b u m} (w : Sim.ConstructorV4.Witness b u m) :
    Sim.ConstructorV4.CaptureAligned m :=
  (Sim.DiagramV4.of_assocV4 (Sim.DiagramV4.of_constructor (Or.inr ⟨w⟩))).captureAligned


/-- Width receipts cannot replace the constructor's exact capture witness. -/
theorem widths_constructor_branch {b : Body}
    (same : b.SameInput ConstructorV4.constructorBody)
    {m : ContextMap b.ctx ConstructorV4.constructorEmitted.Γ}
    (h : diagramV4Widths.Assoc b ConstructorV4.constructorEmitted m) :
    Nonempty (Sim.ConstructorV4.Witness b ConstructorV4.constructorEmitted m) := by
  rcases (Sim.DiagramV4.assocWidths_iff).mp h with checked | ctor | width
  · exact constructor_branch same (Or.inl checked)
  · exact constructor_branch same (Or.inr ctor)
  · have loop := width.1
    rw [same.1] at loop
    cases loop

/-- Actual loop associations eliminate to exactly the two checked interfaces. -/
example {b : Body} (same : b.SameInput CheckedOverflowV4.emptyBody)
    {m : ContextMap b.ctx CheckedOverflowV4.emptyEmitted.Γ}
    (h : diagramV4Widths.Assoc b CheckedOverflowV4.emptyEmitted m) :
    Sim.CheckedOverflowV4.AssocV4 b CheckedOverflowV4.emptyEmitted m ∨
      Sim.DiagramV4.WidthAssoc b CheckedOverflowV4.emptyEmitted m :=
  (Sim.DiagramV4.loopWidths_iff same.1).mp h

/-- Every Source state of the actual narrow caller has initial matching. -/
theorem widths_narrow_initial (next : Nat) (memo : CallMemo) (sc : ElabScope) :
    let Γ : ECtx := [("x", .val .uint 8 [])]
    let b := CheckedOverflowV4.callerBody Γ next memo sc
    let u := CheckedOverflowV4.callerEmitted { vars := [] } Γ next memo sc
    ∃ b' : Body, b'.SameInput b ∧ ∃ m : ContextMap b'.ctx u.Γ,
      ∀ src : Source.EMState b'.E b'.ctx, ∃ tgt : State u.C u.Γ,
        m.Related (fun τ v => diagramV4Widths.valRel τ v) src.1 tgt.env ∧
          diagramV4Widths.globRel src.2 tgt := by
  obtain ⟨b, same, _, _, m, assoc⟩ := widths_narrow_control next memo sc
  exact ⟨b, same, m, Sim.DiagramV4.initial_matchingWidths b _ m assoc⟩

/-- The actual empty-table ordinary fixture retains its original kernel premise. -/
theorem ordinary_control (hk : Solidity.Goals.elabKernelTotal) :
    ∃ b : Body, b.SameInput CoverageV3.Callee.ordinaryBody ∧
      ∃ m, diagramV4Ordinary.Assoc b CoverageV3.Callee.constructorEmitted m := by
  obtain ⟨b, same, m, assoc⟩ := OrdinaryCalleeV4.empty_associated hk
  exact ⟨b, same, m, Sim.DiagramV4.of_ordinary assoc⟩

/-- Actual ordinary association supplies initial matching for every Source state. -/
theorem ordinary_initial (hk : Solidity.Goals.elabKernelTotal) :
    ∃ b : Body, b.SameInput CoverageV3.Callee.ordinaryBody ∧
      ∃ m : ContextMap b.ctx CoverageV3.Callee.constructorEmitted.Γ,
        ∀ src : Source.EMState b.E b.ctx, ∃ tgt : State CoverageV3.Callee.constructorEmitted.C
          CoverageV3.Callee.constructorEmitted.Γ,
          m.Related (fun τ v => diagramV4Ordinary.valRel τ v) src.1 tgt.env ∧
            diagramV4Ordinary.globRel src.2 tgt := by
  obtain ⟨b, same, m, assoc⟩ := ordinary_control hk
  exact ⟨b, same, m, Sim.DiagramV4.initial_matchingOrdinary assoc⟩

/-- The actual accepted narrow caller still carries all original receipts. -/
theorem ordinary_narrow_control (next : Nat) (memo : CallMemo) (sc : ElabScope) :
    let Γ : ECtx := [("x", .val .uint 8 [])]
    let b := CheckedOverflowV4.callerBody Γ next memo sc
    let u := CheckedOverflowV4.callerEmitted { vars := [] } Γ next memo sc
    ∃ b', b'.SameInput b ∧ @ProductionV2 productionNames b' u ∧ Accepted u ∧
      ∃ m, diagramV4Ordinary.Assoc b' u m := by
  obtain ⟨b, same, receipt, accepted, m, assoc⟩ := widths_narrow_control next memo sc
  exact ⟨b, same, receipt, accepted, m, Sim.DiagramV4.of_widths assoc⟩

/-- The actual constructor still carries its receipt through the ordinary extension. -/
theorem ordinary_constructor_control : ∃ b, b.SameInput ConstructorV4.constructorBody ∧
    @ProductionV2 productionNames b ConstructorV4.constructorEmitted ∧
    Accepted ConstructorV4.constructorEmitted ∧
    ∃ m, diagramV4Ordinary.Assoc b ConstructorV4.constructorEmitted m := by
  obtain ⟨b, same, receipt, accepted, m, assoc⟩ := widths_constructor_control
  exact ⟨b, same, receipt, accepted, m, Sim.DiagramV4.of_widths assoc⟩

example : { diagramV4Ordinary with Assoc := diagramV3.Assoc } = diagramV3 := rfl
example : diagramV4Ordinary.FrameTotal := Sim.DiagramV4.frame_matchingOrdinary
example {b u m} (h : diagramV4Ordinary.Assoc b u m) (hl : b.site = .loop) :
    diagramV4Widths.Assoc b u m := (Sim.DiagramV4.loopOrdinary_iff hl).mp h
example {b u m} (w : Sim.OrdinaryCalleeV4.Witness b u m) (accepted : Accepted u) :
    ∃ b', b'.SameInput b ∧ @ProductionV2 productionNames b' u ∧ Accepted u ∧
      ∃ m', diagramV4Ordinary.Assoc b' u m' :=
  Sim.DiagramV4.ordinary_associated b ⟨rfl, rfl, rfl, rfl, rfl⟩ w accepted
example {b u m} (h : diagramV4Ordinary.Assoc b u m) :
    Sim.DiagramV4.AssocWidths b u m ∨ Nonempty (Sim.OrdinaryCalleeV4.Witness b u m) :=
  (Sim.DiagramV4.assocOrdinary_iff).mp h

/-- Every Source state of the structurally derived mixed-tail witness has an
initial match; actual production and acceptance are retained, not inferred. -/
theorem mixed_width_arithmetic_initial (b : Body) (u : Emitted)
    (loop : b.site = .loop)
    (family : Sim.CheckedOverflowV4.MixedWidthArithmeticHeadInput (request b u))
    (production : @ProductionV2 productionNames b u) (accepted : Accepted u) :
    ∃ b' : Body, b'.SameInput b ∧ @ProductionV2 productionNames b' u ∧
      Accepted u ∧ ∃ m : ContextMap b'.ctx u.Γ,
        diagramV4Ordinary.Assoc b' u m ∧
        ∀ src : Source.EMState b'.E b'.ctx, ∃ tgt : State u.C u.Γ,
          m.Related (fun τ v => diagramV4Ordinary.valRel τ v) src.1 tgt.env ∧
            diagramV4Ordinary.globRel src.2 tgt := by
  obtain ⟨b', same, receipt, accepted, m, assoc⟩ :=
    Sim.DiagramV4.mixed_width_arithmetic_associated b u loop family production accepted
  exact ⟨b', same, receipt, accepted, m, assoc,
    Sim.DiagramV4.initial_matchingOrdinary assoc⟩

#print axioms Sim.DiagramV4.mixed_width_arithmetic_associated
#print axioms mixed_width_arithmetic_initial

end Solidity.Examples.Lowering.Sim.DiagramV4

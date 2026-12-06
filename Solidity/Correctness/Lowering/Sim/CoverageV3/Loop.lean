import Solidity.Correctness.Lowering.Sim.Match.UncheckedV2
import Solidity.Goals.LoweringDiagramV3

/-!
# Standalone loop coverage obstruction

The exact `Solidity.Goals.loweringBySimulationV3` coverage boundary admits
an empty checked production with an explicit overflow policy. The frozen
`diagramV3` association rejects that policy in both branches. SameInput
preserves it, so changing the resolved source cannot supply coverage.
-/
namespace Solidity.Correctness.Lowering.Sim.CoverageV3.Loop

open Solidity.Goals.Shrink.Lowering
open Solidity.Lowering.V07 (ContextMap)

/-- Empty loop input with an explicit checked overflow policy. -/
def overflowBody : Body :=
  { Coverage.body with input := { Coverage.body.input with
      scope := { funs := [], overflow := some .checking } } }

/-- The actual empty result, placed at the empty caller context and names. -/
def overflowEmitted : Emitted :=
  { Coverage.uncheckedEmitted with output := { Coverage.uncheckedEmitted.output with
      elabScope := { funs := [], overflow := some .checking } } }

/-- Use only the permitted kernel hypothesis's defining empty-block equation. -/
theorem overflow_production (hk : Solidity.Goals.elabKernelTotal) :
    @ProductionV2 productionNames overflowBody overflowEmitted := by
  letI : FreshNames := productionNames
  have hn := (hk.1 overflowEmitted.C).2.1
  rcases hn with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hn, _⟩
  have he : elabStmtsP overflowEmitted.C [] = pure [] := by
    rw [← hn]
    exact (hk.1 overflowEmitted.C).1.1
  refine ⟨?_, ⟨?_, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩
  · exact ⟨rfl, by
      simp only [overflowBody, Coverage.body, overflowEmitted,
        Coverage.uncheckedEmitted, lowerAt, lowerLoops, lowerList]
      rfl⟩
  · change (((elabStmtsP overflowEmitted.C []).run _).run _).run _ = _
    rw [he]
    rfl

theorem overflow_accepted : Accepted overflowEmitted := .nil

/-- Neither branch associates any replacement preserving the production input. -/
theorem overflow_unassociated (b' : Body) (same : b'.SameInput overflowBody)
    (m : ContextMap b'.ctx overflowEmitted.Γ) :
    ¬ diagramV3.Assoc b' overflowEmitted m := by
  intro assoc
  change UncheckedV2.AssocV3 b' overflowEmitted m at assoc
  rcases assoc with old | new
  · have loop : b'.site = .loop := same.1
    have frozen := (AssociationV2.compatibility.2 b' overflowEmitted m loop).mp old
    obtain ⟨s, spells, _⟩ := frozen.2.2.2
    have plain := spells.1
    unfold Total.Decode.plain request at plain
    rw [same.1, same.2.2.1, same.2.2.2.1] at plain
    cases plain
  · have unchecked := new.2.2.2.2.1
    rw [same.2.2.2.1] at unchecked
    cases unchecked

/-- Refutes precisely the loop restriction of the goal-side TotalV2. -/
theorem not_loop_total (hk : Solidity.Goals.elabKernelTotal) :
    ¬ (∀ (b : Body) (u : Emitted), b.site = .loop →
      @ProductionV2 productionNames b u → Accepted u →
      ∃ b' : Body, b'.SameInput b ∧ ∃ m, diagramV3.Assoc b' u m) := by
  intro total
  obtain ⟨b', same, m, assoc⟩ :=
    total overflowBody overflowEmitted rfl (overflow_production hk) overflow_accepted
  exact overflow_unassociated b' same m assoc

/-- The failure is at the exact registered caller-placement boundary. -/
theorem not_total (hk : Solidity.Goals.elabKernelTotal) :
    ¬ @Diagram.TotalV2 productionNames diagramV3 := by
  intro total
  exact not_loop_total hk (fun b u _ => total b u)

end Solidity.Correctness.Lowering.Sim.CoverageV3.Loop

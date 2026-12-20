import Solidity.Correctness.Lowering.Sim.CoverageV3.Callee
import Solidity.Correctness.Lowering.Sim.Match.DiagramV4

/-!
# Ordinary-callee obstruction to V4 coverage

`diagramV4` adds checked loops and constructor witnesses to frozen `diagramV3`,
but no ordinary-callee branch. Its retained V3 callee branch still requires the
declaration in the emitted contract's function table. The accepted empty
ordinary callee of `CoverageV3.Callee.ordinary_production` has an empty table,
so `TotalV2` fails for `diagramV4` even under kernel totality. No input is
excluded and no association or producer equation is assumed.
-/
namespace Solidity.Correctness.Lowering.Sim.CoverageV4.Callee

open Solidity.Goals.Shrink.Lowering
open Solidity.Lowering.V07 (ContextMap)

/-- No `diagramV4` branch associates an ordinary callee with an empty function table. -/
theorem ordinary_empty_unassociated (b : Body) (u : Emitted)
    (d : FunDecl) (ρ : List (String × String)) (selfFrame : Bool)
    (Γf : ECtx) (funs : List (Name × FunDecl)) (k₀ : Nat)
    (site : b.site = .callee d ρ false selfFrame Γf funs k₀)
    (empty : u.C.funs = []) (m : ContextMap b.ctx u.Γ) :
    ¬ diagramV4.Assoc b u m := by
  intro assoc
  rcases DiagramV4.assoc_iff.mp assoc with old | ⟨loop, _⟩ | ⟨⟨w⟩⟩
  · exact CoverageV3.Callee.empty_functions_unassociated b u d ρ false selfFrame Γf funs k₀
      site empty m old
  · rw [site] at loop
    cases loop
  · have selected := w.selected
    have ctor := w.constructor
    simp only [site, siteCallee, Option.some.injEq] at selected
    rw [← selected] at ctor
    cases ctor

/-- SameInput keeps the ordinary site, so no replacement input is associated. -/
theorem ordinary_no_sameInput (b' : Body) (same : b'.SameInput CoverageV3.Callee.ordinaryBody)
    (m : ContextMap b'.ctx CoverageV3.Callee.constructorEmitted.Γ) :
    ¬ diagramV4.Assoc b' CoverageV3.Callee.constructorEmitted m :=
  ordinary_empty_unassociated b' _ _ _ _ _ _ _ same.1 rfl m

/-- The fixed `diagramV4` fails goal-side `TotalV2`, even under kernel totality.
This is a counterexample, not a proof of the requested coverage. -/
theorem not_totalV2_v4 (hk : Solidity.Goals.elabKernelTotal) :
    ¬ @Diagram.TotalV2 productionNames diagramV4 := by
  intro total
  obtain ⟨b', same, m, assoc⟩ := total CoverageV3.Callee.ordinaryBody
    CoverageV3.Callee.constructorEmitted (CoverageV3.Callee.ordinary_production hk)
    CoverageV3.Callee.constructor_accepted
  exact ordinary_no_sameInput b' same m assoc

end Solidity.Correctness.Lowering.Sim.CoverageV4.Callee

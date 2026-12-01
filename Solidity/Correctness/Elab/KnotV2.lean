import Solidity.Correctness.Elab.KnotLaws.Fix
import Solidity.Correctness.Elab.KnotLaws.Induction
import Solidity.Correctness.Elab.KnotLaws.Names

namespace Solidity.ElabKnotLaws

variable [FreshNames] {α : Type} [WellFoundedRelation α]
  [DecidableRel (WellFoundedRelation.rel (α := α))]
  (μ : ElabV2.Call → ElabScope → α) (C : Contract)

/-- The measured laws used by the public-name swap. The defining equations and bundled naming law use
the existing stability premise. The standalone induction theorem holds for every measure. -/
theorem measuredLaws
    (stable : ElabV2.Stable μ (knotF C) (knotWith μ C)) :
    Goals.ElabKernelFix C (elabRecV2 μ C ()) ∧
      ElabKernelNamesV2 μ C ∧
      Goals.ElabKernelInduction C (elabRecV2 μ C ()) :=
  ⟨fix μ C stable, elabKernelNamesV2 μ C stable,
    Correctness.Elab.KnotLaws.elabRecV2_induction μ C⟩

end Solidity.ElabKnotLaws

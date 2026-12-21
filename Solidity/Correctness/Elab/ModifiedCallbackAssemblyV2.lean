import Solidity.Correctness.Elab.ModifiedCallbackFunctionalV2
import Solidity.Correctness.Elab.KnotStable.HoistCallAssembly
import Solidity.Correctness.Elab.KnotStable.StmtArmConditional
import Solidity.Correctness.Elab.KnotStable.CallArmConditional

/-! Whole-knot assembly at any knot `K`, from the landed knot-generic arm
cuts: hoist (`hoist_cut_agreement`), statement outside the guarded leaf
(`selected_cut`) and call (`call_cut_agree`). Only their own decrease premises
remain, stated at `K` and the weighted rank, unweakened. -/
namespace Solidity.ModifiedCallbackClosureV2.Assembly
open ElabAgree

variable {C : Contract} [FreshNames] {α : Type} [WellFoundedRelation α]
  [DecidableRel (WellFoundedRelation.rel (α := α))]

/-- Stability of the modified functional at any knot from the three arms'
decrease premises; the guarded statement needs none. -/
theorem stable_of_decreases (p : ElabV2.Call → ElabScope → α)
    (K : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (hoist : ∀ e sc st memo, HoistConditional.HoistEntryBelow (ElabV3.weightedRank C p)
      (ElabV3.weightedRank C p (.hoist e) sc) K e sc st memo)
    (stmt : ∀ s sc Γ n memo, ¬ Guarded s sc Γ →
      StmtArmConditional.SelectedDecreasesAt C (ElabV3.weightedRank C p) K s sc (Γ,n) memo)
    (call : ∀ f args res w t c rn sf sc, ElabKnotLaws.CallArm.ReachedDecreases C p K sc
      f args res w t c rn sf) :
    ElabV2.Stable (ElabV3.weightedRank C p) (modifiedKnotF C) K :=
  modified_stable_of_arms C _ K
    (fun e sc => funext fun st => funext fun memo =>
      HoistConditional.hoist_cut_agreement _ K e sc st memo (hoist e sc st memo))
    (fun s sc Γ n memo g =>
      (StmtArmConditional.selected_cut C _ K s sc (Γ,n) memo (stmt s sc Γ n memo g)).symm)
    (fun f args res w t c rn sf sc => funext fun st => funext fun memo =>
      (ElabKnotLaws.CallArm.call_cut_agree C p K sc f args res w t c rn sf
        (call f args res w t c rn sf sc) st memo).symm)

end Solidity.ModifiedCallbackClosureV2.Assembly

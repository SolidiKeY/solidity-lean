import Solidity.Correctness.Elab.KnotStable.Assembly
import Solidity.Examples.ElabTotal.StmtArmConditional

/-! Controls of the knot-stability assembly: its conclusions have exactly the
shapes their consumers take, its three fields are exactly the arms' premises, and
its hypothesis excludes a potential that does not pay for nested blocks. -/
namespace Solidity.Examples.ElabTotal.KnotStableAssembly
open Semantics ElabV2 ElabAgree ElabKnotLaws

variable {α : Type} [WellFoundedRelation α]
  [DecidableRel (WellFoundedRelation.rel (α := α))]

/-- The structure has the three arm premises as fields and nothing else. -/
example [FreshNames] (C : Contract) (p : Call → ElabScope → α) :
    RankDecreases C p ↔
      (∀ e sc st memo, HoistConditional.HoistEntryBelow (ElabV3.weightedRank C p)
        (ElabV3.weightedRank C p (.hoist e) sc)
        (knotWith (ElabV3.weightedRank C p) C) e sc st memo) ∧
      StmtArmConditional.StmtSelectedDecreases C p ∧
      (∀ f args res w t c rn sf sc, CallArm.ReachedDecreases C p
        (knotWith (ElabV3.weightedRank C p) C) sc f args res w t c rn sf) :=
  ⟨fun ⟨h, s, c⟩ => ⟨h, s, c⟩, fun ⟨h, s, c⟩ => ⟨h, s, c⟩⟩

/-- `measuredLaws` takes the stability conclusion as it stands. -/
example [FreshNames] (C : Contract) (p : Call → ElabScope → α) (d : RankDecreases C p) :
    Goals.ElabKernelFix C (elabRecV2 (ElabV3.weightedRank C p) C ()) ∧
      ElabKernelNamesV2 (ElabV3.weightedRank C p) C ∧
      Goals.ElabKernelInduction C (elabRecV2 (ElabV3.weightedRank C p) C ()) :=
  measuredLaws (ElabV3.weightedRank C p) C d.stable

/-- So does the fixed-point equation of the measured knot. -/
example [FreshNames] (C : Contract) (p : Call → ElabScope → α) (d : RankDecreases C p) :
    knotWith (ElabV3.weightedRank C p) C = knotF C (knotWith (ElabV3.weightedRank C p) C) :=
  fix_fixed d.stable

/-- The `stable` premise of `kernelTotalOfMeasured`, at its own binders. -/
example (p : Contract → Call → ElabScope → α)
    (decreases : ∀ [FreshNames] (C : Contract), RankDecreases C (p C)) :
    let μ := fun C => ElabV3.weightedRank C (p C)
    ∀ [FreshNames] (C : Contract), Stable (μ C) (knotF C) (knotWith (μ C) C) :=
  fun C => (decreases C).stable

/-- The conditional conclusion is the public goal itself; its hypotheses are the
decreases and the two production-swap equalities, and nothing else. -/
example : ∀ (p : Contract → Call → ElabScope → α),
    (∀ [FreshNames] (C : Contract), RankDecreases C (p C)) →
    (∀ [FreshNames] (C : Contract),
      elabRec C () = elabRecV2 (ElabV3.weightedRank C (p C)) C ()) →
    (∀ [FreshNames] (C : Contract) f args res resW targets ctor resNew selfFrame,
      elabCallRet C f args res resW targets ctor resNew selfFrame =
        elabCallRetV2 (ElabV3.weightedRank C (p C)) C
          f args res resW targets ctor resNew selfFrame) →
    Goals.elabKernelTotal :=
  elabKernelTotal_of_decreases

/-- The hypothesis is a real obligation: the constant potential does not meet it. -/
example [FreshNames] (C : Contract) : ¬ RankDecreases C (fun _ _ => (0 : Nat)) :=
  fun d => StmtArmConditional.flat_refuted C d.stmt

/-- info: 'Solidity.ElabKnotLaws.RankDecreases.stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RankDecreases.stable
/-- info: 'Solidity.ElabKnotLaws.elabKernelTotal_of_decreases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms elabKernelTotal_of_decreases

end Solidity.Examples.ElabTotal.KnotStableAssembly

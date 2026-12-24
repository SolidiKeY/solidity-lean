import Solidity.Correctness.Elab.KnotStable.Assembly
import Solidity.Correctness.Elab.KnotStable.CallDecreases.Dispatching

/-! `RankDecreases` with the guarded Call condition, and what it assembles.

**This module does not prove `Goals.elabKernelTotal`.** `elabKernelTotal_of_decreasesV2`
keeps the hypotheses of `elabKernelTotal_of_decreases` open: the hoist, statement
and (now guarded) Call decreases at one concrete rank, and the two
production-swap equalities. -/
namespace Solidity.ElabKnotLaws
open ElabV2 ElabAgree

variable {α : Type} [WellFoundedRelation α]
  [DecidableRel (WellFoundedRelation.rel (α := α))]

/-- `RankDecreases`, with the Call decreases asked only of the parents that
satisfy `CallArm.Dispatches`. -/
structure RankDecreasesV2 [FreshNames] (C : Contract) (p : Call → ElabScope → α) : Prop where
  /-- Hoist: as in `RankDecreases`. -/
  hoist : ∀ e sc st memo,
    HoistConditional.HoistEntryBelow (ElabV3.weightedRank C p)
      (ElabV3.weightedRank C p (.hoist e) sc) (knotWith (ElabV3.weightedRank C p) C) e sc st memo
  /-- Statement: as in `RankDecreases`. -/
  stmt : StmtArmConditional.StmtSelectedDecreases C p
  /-- Call: the callback sites of a parent call that may dispatch lie below it. -/
  call : ∀ f args res w targets ctor resNew selfFrame sc,
    CallArm.ReachedDecreasesV2 C p (knotWith (ElabV3.weightedRank C p) C) sc
      f args res w targets ctor resNew selfFrame

/-- The unguarded decreases imply the guarded ones. -/
theorem RankDecreases.toV2 [FreshNames] {C : Contract} {p : Call → ElabScope → α}
    (d : RankDecreases C p) : RankDecreasesV2 C p :=
  ⟨d.hoist, d.stmt, fun f args res w t c rn sf sc => (d.call f args res w t c rn sf sc).toV2⟩

/-- Stability of the production functional at the measured knot, from the
guarded decreases. -/
theorem RankDecreasesV2.stable [FreshNames] {C : Contract} {p : Call → ElabScope → α}
    (d : RankDecreasesV2 C p) :
    Stable (ElabV3.weightedRank C p) (knotF C) (knotWith (ElabV3.weightedRank C p) C) :=
  stableOfArms C _
    (fun e sc => funext fun st => funext fun memo =>
      HoistConditional.hoist_cut_agreement _ _ e sc st memo (d.hoist e sc st memo))
    (StmtArmConditional.stmtArm C p d.stmt)
    (fun f args res w t c rn sf sc => funext fun st => funext fun memo =>
      (CallArm.call_cut_agreeV2 C p _ sc f args res w t c rn sf
        (d.call f args res w t c rn sf sc) st memo).symm)

/-- The guarded decreases from the hoist and statement decreases and the
reserve `CallBounds` of the parents that satisfy `CallArm.Dispatches`. -/
theorem RankDecreasesV2.of_bounds [FreshNames] {C : Contract} {p : Call → ElabScope → Nat}
    (hoist : ∀ e sc st memo,
      HoistConditional.HoistEntryBelow (ElabV3.weightedRank C p)
        (ElabV3.weightedRank C p (.hoist e) sc) (knotWith (ElabV3.weightedRank C p) C)
        e sc st memo)
    (stmt : StmtArmConditional.StmtSelectedDecreases C p)
    (call : ∀ f args res w t c rn sf sc, CallArm.Dispatches sc f c →
      CallArm.CallBounds C p sc f args res w rn (p (.callRet f args res w t c rn sf) sc)) :
    RankDecreasesV2 C p :=
  ⟨hoist, stmt, fun f args res w t c rn sf sc =>
    CallArm.reachedDecreasesV2 C (call f args res w t c rn sf sc)⟩

/-- The public goal **conditionally**; this does not prove it. The guarded rank
decreases and the two production-swap equalities are hypotheses, all open here. -/
theorem elabKernelTotal_of_decreasesV2 (p : Contract → Call → ElabScope → α)
    (decreases : ∀ [FreshNames] (C : Contract), RankDecreasesV2 C (p C))
    (record : ∀ [FreshNames] (C : Contract),
      elabRec C () = elabRecV2 (ElabV3.weightedRank C (p C)) C ())
    (call : ∀ [FreshNames] (C : Contract) f args res resW targets ctor resNew selfFrame,
      elabCallRet C f args res resW targets ctor resNew selfFrame =
        elabCallRetV2 (ElabV3.weightedRank C (p C)) C
          f args res resW targets ctor resNew selfFrame) :
    Goals.elabKernelTotal :=
  kernelTotalOfMeasured (fun C => ElabV3.weightedRank C (p C))
    (fun C => (decreases C).stable) record call

/-- info: 'Solidity.ElabKnotLaws.RankDecreasesV2.of_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RankDecreasesV2.of_bounds

/-- info: 'Solidity.ElabKnotLaws.elabKernelTotal_of_decreasesV2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms elabKernelTotal_of_decreasesV2

end Solidity.ElabKnotLaws

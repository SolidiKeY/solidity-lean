import Solidity.Correctness.Elab.KnotStable.HoistCallAssembly
import Solidity.Correctness.Elab.KnotStable.StmtArmConditional
import Solidity.Correctness.Elab.KnotStable.CallArmConditional

/-! The three conditional arms of `ElabV2.Stable` assembled at one rank and one
knot: `ElabV3.weightedRank C p`, for an arbitrary well-founded potential `p`, and
the measured knot `knotWith (weightedRank C p) C`.

**This module does not prove `Goals.elabKernelTotal`.** `elabKernelTotal_of_decreases`
is conditional on hypotheses that are all still open:
* `RankDecreases` at every `FreshNames` instance and contract, to be discharged by
  a concrete `rankV3` potential (`et3r-call-decrease-bounds` supplies the call part);
* the equalities `record` and `call` of `ElabKnotLaws.kernelTotalOfMeasured`, to be
  discharged by the production swap in `Solidity/Syntax/Elab/Stmt.lean`. -/
namespace Solidity.ElabKnotLaws
open ElabV2 ElabAgree

variable {α : Type} [WellFoundedRelation α]
  [DecidableRel (WellFoundedRelation.rel (α := α))]

/-- Everything stability asks of the potential `p`: the strict decreases of the
weighted rank that the three arms take, all at the measured knot. -/
structure RankDecreases [FreshNames] (C : Contract) (p : Call → ElabScope → α) : Prop where
  /-- Hoist: the reached callback sites lie below the entry's own rank. -/
  hoist : ∀ e sc st memo,
    HoistConditional.HoistEntryBelow (ElabV3.weightedRank C p)
      (ElabV3.weightedRank C p (.hoist e) sc) (knotWith (ElabV3.weightedRank C p) C) e sc st memo
  /-- Statement: the sites of one selected certificate lie below the entry. -/
  stmt : StmtArmConditional.StmtSelectedDecreases C p
  /-- Call: the callback sites reached by the dispatches lie below the parent call. -/
  call : ∀ f args res w targets ctor resNew selfFrame sc,
    CallArm.ReachedDecreases C p (knotWith (ElabV3.weightedRank C p) C) sc
      f args res w targets ctor resNew selfFrame

/-- Stability of the production functional at the measured knot, from the rank
decreases alone. -/
theorem RankDecreases.stable [FreshNames] {C : Contract} {p : Call → ElabScope → α}
    (d : RankDecreases C p) :
    Stable (ElabV3.weightedRank C p) (knotF C) (knotWith (ElabV3.weightedRank C p) C) :=
  CallArm.stable C p
    (fun e sc => funext fun st => funext fun memo =>
      HoistConditional.hoist_cut_agreement _ _ e sc st memo (d.hoist e sc st memo))
    (StmtArmConditional.stmtArm C p d.stmt) d.call

/-- The public goal **conditionally**: from the rank decreases and the two
production-swap equalities, none of which is proved here. The goal itself stays
open until all three hypotheses are discharged. -/
theorem elabKernelTotal_of_decreases (p : Contract → Call → ElabScope → α)
    (decreases : ∀ [FreshNames] (C : Contract), RankDecreases C (p C))
    (record : ∀ [FreshNames] (C : Contract),
      elabRec C () = elabRecV2 (ElabV3.weightedRank C (p C)) C ())
    (call : ∀ [FreshNames] (C : Contract) f args res resW targets ctor resNew selfFrame,
      elabCallRet C f args res resW targets ctor resNew selfFrame =
        elabCallRetV2 (ElabV3.weightedRank C (p C)) C
          f args res resW targets ctor resNew selfFrame) :
    Goals.elabKernelTotal :=
  kernelTotalOfMeasured (fun C => ElabV3.weightedRank C (p C))
    (fun C => (decreases C).stable) record call

end Solidity.ElabKnotLaws

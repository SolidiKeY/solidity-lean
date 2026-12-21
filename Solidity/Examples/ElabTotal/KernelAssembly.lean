import Solidity.Syntax.Elab.KnotV2
import Solidity.Correctness.Elab.Total
import Solidity.Correctness.Elab.StmtCongruence

namespace Solidity.Examples.ElabTotal.KernelAssembly
open Solidity Semantics ElabKnotLaws

variable {α : Type} [WellFoundedRelation α]
  [DecidableRel (WellFoundedRelation.rel (α := α))]

/-- The measured assembly recovers the call equation with every public argument. -/
example (μ : Contract → ElabV2.Call → ElabScope → α)
    (stable : ∀ [FreshNames] C, ElabV2.Stable (μ C) (knotF C) (knotWith (μ C) C))
    (record : ∀ [FreshNames] C, elabRec C () = elabRecV2 (μ C) C ())
    (call : ∀ [FreshNames] C f args res resW targets ctor resNew selfFrame,
      elabCallRet C f args res resW targets ctor resNew selfFrame =
        elabCallRetV2 (μ C) C f args res resW targets ctor resNew selfFrame)
    [FreshNames] (C : Contract) :
    ∀ f args res resW targets ctor resNew selfFrame,
      elabCallRet C f args res resW targets ctor resNew selfFrame =
        elabCallRetWith C (elabRec C ()) f args res resW targets ctor resNew selfFrame := by
  have names := ((kernelTotalOfMeasured μ stable record call).1 C).2.1
  unfold Goals.ElabKernelNames at names
  dsimp only at names
  obtain ⟨_, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, callEquation⟩ := names
  exact callEquation

/-- The three arm proofs give the fixed-point equation for the measured knot. -/
example [FreshNames] (C : Contract) (μ : ElabV2.Call → ElabScope → α)
    (hoistArm : ∀ e sc,
      (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
        (knotF C (knotWith μ C) (.hoist e)).run sc)
    (stmtArm : ∀ s sc,
      (knotF C (ElabV2.cut μ (μ (.stmt s) sc) (knotWith μ C)) (.stmt s)).run sc =
        (knotF C (knotWith μ C) (.stmt s)).run sc)
    (callArm : ∀ f args res w t c rn sf sc,
      (knotF C (ElabV2.cut μ (μ (.callRet f args res w t c rn sf) sc) (knotWith μ C))
          (.callRet f args res w t c rn sf)).run sc =
        (knotF C (knotWith μ C) (.callRet f args res w t c rn sf)).run sc)
    : knotWith μ C = knotF C (knotWith μ C) :=
  ElabV2.fix_fixed (stableOfArms C μ hoistArm stmtArm callArm)

end Solidity.Examples.ElabTotal.KernelAssembly

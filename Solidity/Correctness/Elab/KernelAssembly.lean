import Solidity.Correctness.Elab.KnotV2

namespace Solidity.ElabKnotLaws
open Semantics

attribute [local irreducible] fnDispatchWith fnMemoryDispatchWith
  callValueWith elabCallWith elabMemCallWith elabStorageCallWith elabCallReceiverWith
  elabCallReceiverPushWith trySelfBodyWith elabValueCallWith elabCtorWith

private theorem publicNamesOfCallEquation [FreshNames] (C : Contract)
    (call : ∀ f args res resW targets ctor resNew selfFrame,
      elabCallRet C f args res resW targets ctor resNew selfFrame =
        elabCallRetWith C (elabRec C ()) f args res resW targets ctor resNew selfFrame) :
    Goals.ElabKernelNames C := by
  unfold Goals.ElabKernelNames
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, call⟩
  all_goals first | rfl | (intros; rfl)

variable {α : Type} [WellFoundedRelation α]
  [DecidableRel (WellFoundedRelation.rel (α := α))]

/-- The measured laws give the public goal after stability and the exact two
public-name equalities supplied by the production swap. -/
theorem kernelTotalOfMeasured (μ : Contract → ElabV2.Call → ElabScope → α)
    (stable : ∀ [FreshNames] (C : Contract), ElabV2.Stable (μ C) (knotF C) (knotWith (μ C) C))
    (record : ∀ [FreshNames] (C : Contract), elabRec C () = elabRecV2 (μ C) C ())
    (call : ∀ [FreshNames] (C : Contract) f args res resW targets ctor resNew selfFrame,
      elabCallRet C f args res resW targets ctor resNew selfFrame =
        elabCallRetV2 (μ C) C f args res resW targets ctor resNew selfFrame) :
    Goals.elabKernelTotal := by
  refine ⟨?_, elabKernel_helpers⟩
  intro names C
  have laws := measuredLaws (μ C) C (stable C)
  have publicNames : Goals.ElabKernelNames C := publicNamesOfCallEquation C (by
    intro f args res resW targets ctor resNew selfFrame
    rw [call C, record C]
    exact elabCallRetV2_eq (μ C) C (stable C) f args res resW targets ctor resNew selfFrame)
  rw [record C]
  exact ⟨laws.1, publicNames, laws.2.2⟩

/-- Assemble the three production arm proofs without importing a particular
rank or changing the stability predicate. -/
theorem stableOfArms [FreshNames] (C : Contract) (μ : ElabV2.Call → ElabScope → α)
    (hoistArm : ∀ e sc,
      (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
        (knotF C (knotWith μ C) (.hoist e)).run sc)
    (stmtArm : ∀ s sc,
      (knotF C (ElabV2.cut μ (μ (.stmt s) sc) (knotWith μ C)) (.stmt s)).run sc =
        (knotF C (knotWith μ C) (.stmt s)).run sc)
    (callArm : ∀ f args res w t c rn sf sc,
      (knotF C (ElabV2.cut μ (μ (.callRet f args res w t c rn sf) sc) (knotWith μ C))
          (.callRet f args res w t c rn sf)).run sc =
        (knotF C (knotWith μ C) (.callRet f args res w t c rn sf)).run sc) :
    ElabV2.Stable μ (knotF C) (knotWith μ C) := by
  intro i sc
  cases i with
  | hoist e => exact hoistArm e sc
  | stmt s => exact stmtArm s sc
  | callRet f args res w t c rn sf => exact callArm f args res w t c rn sf sc

end Solidity.ElabKnotLaws

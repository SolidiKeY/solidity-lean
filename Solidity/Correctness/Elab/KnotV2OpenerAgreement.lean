import Solidity.Correctness.Elab.KnotV2SliceDecode
import Solidity.Correctness.Elab.KnotStable.RankClosed.SliceRawOpenTransfer

/-! The raw-opening success comparison supplies agreement for all successful production openings. -/
namespace Solidity.Correctness.Elab.KnotV2OpenerAgreement

open Solidity.Semantics Solidity.SliceOpenDepth
open Solidity.Correctness.Lowering.Sim
open Solidity.Correctness.Elab.KnotV2Assembled
open Solidity.ElabKnotLaws.RankClosed.SliceRawOpenTransfer

/-- Agreement at raw openings extends to explicit descriptors. -/
theorem openerAgrees (raw : RawOpenAgrees) : KnotV2SliceDecode.OpenerAgrees := by
  intro t e v pre opened
  rcases Solidity.ElabCallHeight.inlineSliceOpen_cases t e v pre opened with ⟨rfl, rfl⟩ | ⟨b, i, j, rfl⟩
  · cases v
    rfl
  · exact raw t b i j v pre opened

/-- Conditional V2 binding, awaiting the production version 1 theorem and equalities. -/
theorem elabKernelTotalV2_of_raw {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : Contract → ElabV2.Call → ElabScope → α) (total : Goals.elabKernelTotal)
    (raw : RawOpenAgrees)
    (record : ∀ [FreshNames] (C : Contract), elabRec C () = elabRecV2 (μ C) C ())
    (call : ∀ [FreshNames] (C : Contract), @elabCallRet C _ = @elabCallRetV2 _ _ _ _ (μ C) C) :
    Goals.elabKernelTotalV2 :=
  KnotV2SliceDecode.elabKernelTotalV2_of_measured μ total (openerAgrees raw) record call

end Solidity.Correctness.Elab.KnotV2OpenerAgreement

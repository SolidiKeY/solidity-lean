import Solidity.Correctness.Elab.KnotV2SliceDecode
import Solidity.Correctness.Elab.KnotStable.RankClosed.SliceRawOpenTransfer

/-! The raw-opening success comparison supplies agreement for all successful production openings. -/
namespace Solidity.Correctness.Elab.KnotV2OpenerAgreement

open Solidity.Semantics Solidity.SliceOpenDepth
open Solidity.ElabKnotLaws.RankClosed.SliceRawOpenTransfer

/-- Agreement at raw openings extends to explicit descriptors. -/
theorem openerAgrees (raw : RawOpenAgrees) : KnotV2SliceDecode.OpenerAgrees := by
  intro t e v pre opened
  rcases Solidity.ElabCallHeight.inlineSliceOpen_cases t e v pre opened with ⟨rfl, rfl⟩ | ⟨b, i, j, rfl⟩
  · cases v
    rfl
  · exact raw t b i j v pre opened

end Solidity.Correctness.Elab.KnotV2OpenerAgreement

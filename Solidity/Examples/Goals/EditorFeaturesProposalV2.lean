import Solidity.Goals.EditorFeaturesProposalV2

/-! Synthetic controls only; no actual execution, approval or native acceptance. The sample
rules are version 1's and are controlled there; these controls concern the accepted list. -/

namespace Solidity.Examples.Goals.EditorFeaturesProposalV2

open Solidity.Goals.EditorFeaturesProposalV2
open Solidity.Goals.EditorFeaturesProposal
  (Feature features p95Limit Duration Samples OriginalInput Cell AccountingRecord)

private abbrev v1Inputs := Solidity.Goals.EditorFeaturesProposal.originalInputs
private abbrev v1Revision := Solidity.Goals.EditorFeaturesProposal.corpusRevision

private def ms (n : Int) : Duration := .finite n 1
private def uniform (n : Int) (f : Feature) : Samples :=
  ⟨List.replicate 20 (ms n), ms n, ms n, 20, p95Limit f⟩
private def rowsOf (cs : List Cell) : List (Cell × Samples) := cs.map fun c => (c, uniform 1 c.2)
private def complete : AccountingRecord := ⟨rowsOf cells, ms 1⟩
/-- The complete record with the input of its first cell replaced. -/
private def withFirst (change : OriginalInput → OriginalInput) : AccountingRecord :=
  ⟨rowsOf ((cells.take 1).map (fun c => (change c.1, c.2)) ++ cells.drop 1), ms 1⟩
/-- The complete record with every sample of one feature at `n` ms. -/
private def withFeature (f : Feature) (n : Int) : AccountingRecord :=
  ⟨cells.map fun c => (c, uniform (if c.2 = f then n else 1) c.2), ms 1⟩

-- The list: 152 distinct inputs at one revision, 1216 distinct cells, LeafKit excluded.
#guard originalInputs.length = 152
#guard (originalInputs.map OriginalInput.key).eraseDups.length = 152
#guard originalInputs.all fun i => i.revision == corpusRevision && i.sha256.length == 64
#guard cells.length = 1216
#guard cells.eraseDups.length = 1216
#guard excludedInput.key = "Solidity/Examples/Benchmark/Algorithms/LeafKit.lean"
#guard !(originalInputs.map OriginalInput.key).contains excludedInput.key

-- Against version 1: the same modules but LeafKit, another revision, five changed digests.
#guard corpusRevision != v1Revision
#guard originalInputs.map OriginalInput.key =
  (v1Inputs.map OriginalInput.key).filter (· != excludedInput.key)
#guard (originalInputs.filter fun i => !v1Inputs.any fun j => j.key == i.key && j.sha256 == i.sha256).map
    OriginalInput.key =
  ["Defi/ERC4626", "Swc/WalletOk", "Swc/WalletRefundNoSub", "Tokens/ERC20", "Tokens/SolmateERC20"].map
    fun name => "Solidity/Examples/Benchmark/" ++ name ++ ".lean"

-- A complete record is accepted; the limits are strict.
#guard checkAccounting complete
#guard checkAccounting { complete with elapsed := ms 119999 }
#guard !checkAccounting { complete with elapsed := ms 120000 }
#guard features.all fun f => checkAccounting (withFeature f (p95Limit f - 1))
#guard features.all fun f => !checkAccounting (withFeature f (p95Limit f))

-- The unchanged replacement is accepted, so each refusal below is due to its change.
#guard checkAccounting (withFirst id)
#guard !checkAccounting (withFirst fun i => { i with revision := v1Revision })
#guard !checkAccounting (withFirst fun i => { i with sha256 := "00" })
#guard !checkAccounting (withFirst fun i => { i with key := "fixture-substitution.sol" })
#guard !checkAccounting (withFirst fun _ => excludedInput)

-- Missing, extra, repeated and reordered cells are refused, and so is a record of version 1.
#guard !checkAccounting ⟨[], ms 0⟩
#guard !checkAccounting ⟨rowsOf cells.tail, ms 1⟩
#guard !checkAccounting ⟨rowsOf cells.dropLast, ms 1⟩
#guard !checkAccounting ⟨rowsOf (cells ++ [(excludedInput, .hover)]), ms 1⟩
#guard !checkAccounting ⟨rowsOf (cells.take 1 ++ cells), ms 1⟩
#guard !checkAccounting ⟨rowsOf cells.reverse, ms 1⟩
#guard !checkAccounting ⟨rowsOf Solidity.Goals.EditorFeaturesProposal.cells, ms 1⟩

end Solidity.Examples.Goals.EditorFeaturesProposalV2

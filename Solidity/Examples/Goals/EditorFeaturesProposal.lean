import Solidity.Goals.EditorFeaturesProposal

/-! Structural controls only: no execution, latency measurements or approvals.
Synthetic records below test the checker, never supply runtime evidence.
These evaluated controls do not prove general checker soundness. -/

namespace Solidity.Examples.Goals.EditorFeaturesProposal
open Solidity.Goals.EditorFeaturesProposal

private def ms (n : Int) : Duration := .finite n 1
private def firstInput : OriginalInput := originalInputs.headD ⟨"", "", ""⟩
private def record (f : Feature) (v : List Duration × Duration × Duration) : Samples :=
  ⟨v.1, v.2.1, v.2.2, 20, p95Limit f⟩
private def uniform (n : Int) (f : Feature := .hover) : Samples :=
  record f ⟨List.replicate 20 (ms n), ms n, ms n⟩

/- All eight measurements remain represented. -/
#guard features.length = 8

/- Full denominator: 153 fixed original inputs, each with eight features. -/
#guard cells.length = 1224

/- Positive accounting control strictly inside both per-feature bounds. -/
#guard features.all (fun f => checkSamples f (uniform 299 f)) = true

/- Seven language/editor thresholds reject equality. -/
#guard (features.filter (fun f => f != .verifyFunction)).all
    (fun f => !checkSamples f (uniform 300 f)) = true

/- Verify-function overhead has its own strict threshold. -/
#guard checkSamples .verifyFunction (uniform 999 .verifyFunction) = true
#guard checkSamples .verifyFunction (uniform 1000 .verifyFunction) = false

/- Whole-run equality fails independently of any per-feature summary. -/
#guard below (ms 119999) 120000 = true
#guard below (ms 120000) 120000 = false

/- IEEE binary64: strict threshold, adjacent representable number and signed zero. -/
#guard below (decodeBinary64 0x4072bfffffffffff) 300 = true
#guard below (decodeBinary64 0x4072c00000000000) 300 = false
#guard sameDuration (decodeBinary64 0x8000000000000000) (ms 0) = false
#guard below (decodeBinary64 0x8000000000000000) 300 = true
#guard validDuration (decodeBinary64 1) = true -- smallest positive subnormal
#guard validDuration (decodeBinary64 0x8000000000000001) = false
#guard validDuration (decodeBinary64 0x7fefffffffffffff) = true -- maximum finite
#guard ([0x7ff0000000000000, 0xfff0000000000000, 0x7ff8000000000001] :
    List UInt64).all (fun bits => !validDuration (decodeBinary64 bits)) = true
#guard checkSamples .hover (samplesFromBinary64
    (List.replicate 20 0x4072bfffffffffff) 0x4072bfffffffffff 0x4072bfffffffffff 20 300) = true
#guard checkSamples .hover (samplesFromBinary64
    (List.replicate 20 0x4072c00000000000) 0x4072c00000000000 0x4072c00000000000 20 300) = false

/- Exact summary identity preserves signed zero, even though both compare as zero. -/
#guard checkSamples .hover (record .hover ⟨List.replicate 20 .negativeZero, .negativeZero, .negativeZero⟩) = true
#guard checkSamples .hover (record .hover ⟨List.replicate 20 .negativeZero, ms 0, ms 0⟩) = false
#guard checkSamples .hover (record .hover ⟨List.replicate 10 .negativeZero ++ List.replicate 10 (ms 0),
    .negativeZero, ms 0⟩) = true
#guard checkSamples .hover (record .hover ⟨List.replicate 10 (ms 0) ++ List.replicate 10 .negativeZero,
    ms 0, .negativeZero⟩) = true

/- All original keys are distinct; a missing physical fixture cannot shrink this list. -/
#guard originalInputs.length = 153
#guard (originalInputs.map OriginalInput.key).eraseDups.length = 153

/- Exact fractions just below the threshold pass without rounding. -/
#guard below (.finite 599 2) 300 = true
#guard below (.finite 600 2) 300 = false

/- Neither 19 nor 21 samples can masquerade as the twenty-sample denominator. -/
#guard checkSamples .hover (record .hover ⟨List.replicate 19 (ms 1), ms 1, ms 1⟩) = false
#guard checkSamples .hover (record .hover ⟨List.replicate 21 (ms 1), ms 1, ms 1⟩) = false

/- Reported counts and budgets are observations, not trusted or filled-in claims. -/
#guard checkSamples .hover { uniform 1 with reportedSamples := 19 } = false
#guard checkSamples .hover { uniform 1 with reportedSamples := 21 } = false
#guard checkSamples .hover { uniform 1 with budgetMs := 301 } = false
#guard checkSamples .verifyFunction { uniform 1 .verifyFunction with budgetMs := 999 } = false

/- Nonfinite, negative and undefined rational values are refused. -/
#guard ([.nan, .positiveInfinity, .negativeInfinity, ms (-1), .finite 0 0] :
    List Duration).all (fun d => !validDuration d) = true

/- One invalid raw sample is not hidden by otherwise finite summaries. -/
#guard checkSamples .hover (record .hover ⟨.nan :: List.replicate 19 (ms 1), ms 1, ms 1⟩) =
    false

/- Incorrect summaries cannot be substituted for the raw distribution. -/
#guard checkSamples .hover (record .hover ⟨List.replicate 20 (ms 1), ms 0, ms 1⟩) = false
#guard checkSamples .hover (record .hover ⟨List.replicate 20 (ms 1), ms 1, ms 0⟩) = false

/- Nearest-rank p95 is the nineteenth value, not the maximum. -/
#guard checkSamples .hover
    (record .hover ⟨List.replicate 19 (ms 1) ++ [ms 1000], ms 1, ms 1⟩) = true

/- The nineteenth value at the threshold fails even with eighteen fast values. -/
#guard checkSamples .hover
    (record .hover ⟨List.replicate 18 (ms 1) ++ [ms 300, ms 1000], ms 1, ms 300⟩) = false

/- Exact rational equivalence is accepted, without changing the observation. -/
#guard checkSamples .hover
    (record .hover ⟨List.replicate 20 (.finite 2 2), ms 1, ms 1⟩) = true

/- Synthetic full accounting positive control; not an identity-authentication or
execution witness: supplied identities carry neither source bytes nor events. -/
#guard checkAccounting ⟨cells.map (fun c => (c, uniform 1 c.2)), ms 1⟩ = true

/- Removing one required cell fails despite all remaining samples being valid. -/
#guard checkAccounting ⟨cells.tail.map (fun c => (c, uniform 1 c.2)), ms 1⟩ = false

/- The whole-run strict boundary is checked through the full-record entry point. -/
#guard checkAccounting ⟨cells.map (fun c => (c, uniform 1 c.2)), ms 120000⟩ = false

/- A surplus cell cannot pass an otherwise complete record. -/
#guard checkAccounting
    ⟨((firstInput, .hover), uniform 1) :: cells.map (fun c => (c, uniform 1 c.2)), ms 1⟩ = false

/- Sorting and both nearest-rank indices matter on nonuniform reversed input. -/
private def reversedSamples : List Duration :=
  ((List.range 20).reverse).map (fun n => ms (Int.ofNat n))
#guard checkSamples .hover (record .hover ⟨reversedSamples, ms 9, ms 18⟩) = true
#guard checkSamples .hover (record .hover ⟨reversedSamples, ms 10, ms 18⟩) = false
#guard checkSamples .hover (record .hover ⟨reversedSamples, ms 9, ms 19⟩) = false

/- A changed source digest or substituted key cannot pass a complete record. -/
#guard checkAccounting
    ⟨(({firstInput with sha256 := "00"}, .hover), uniform 1) ::
      cells.tail.map (fun c => (c, uniform 1 c.2)), ms 1⟩ = false
#guard checkAccounting
    ⟨(({firstInput with key := "fixture-substitution.sol"}, .hover), uniform 1) ::
      cells.tail.map (fun c => (c, uniform 1 c.2)), ms 1⟩ = false
#guard checkAccounting
    ⟨(({firstInput with revision := "another-revision"}, .hover), uniform 1) ::
      cells.tail.map (fun c => (c, uniform 1 c.2)), ms 1⟩ = false

/- An empty run is not an acceptance witness. -/
#guard checkAccounting ⟨[], ms 0⟩ = false

/- A measured subset cannot replace the original full denominator. -/
#guard checkAccounting ⟨[((firstInput, .hover), uniform 1)], ms 1⟩ = false

/- Duplicate cell records do not make a full run. -/
#guard checkAccounting
    ⟨List.replicate 1224 ((firstInput, .hover), uniform 1), ms 1⟩ = false

/- H6498 design review controls to implement after concrete execution semantics:
Accept a source-replayed current-owner response; refuse the same payload after
edit, close/reopen, dependency change, cancellation or backend restart, including
restoration; allow fresh new-version responses. Refuse missing warmup, substituted source,
wrong timer endpoint, unexecuted operation and injected-to-native promotion.
These are required semantic controls, not implemented tests or runtime evidence. -/
end Solidity.Examples.Goals.EditorFeaturesProposal

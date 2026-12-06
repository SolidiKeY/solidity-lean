import Solidity.Goals.EditorFeaturesProposal
/-! Synthetic controls only; no actual execution, approval or native acceptance. -/
namespace Solidity.Examples.Goals.EditorFeaturesProposal
open Solidity.Goals.EditorFeaturesProposal
private def ms (n : Int) : Duration := .finite n 1
private def firstInput : OriginalInput := originalInputs.headD ⟨"", "", ""⟩
private def record (f : Feature) (v : List Duration × Duration × Duration) : Samples :=
  ⟨v.1, v.2.1, v.2.2, 20, p95Limit f⟩
private def uniform (n : Int) (f : Feature := .hover) : Samples :=
  record f ⟨List.replicate 20 (ms n), ms n, ms n⟩
#guard features.length = 8
#guard cells.length = 1224
#guard features.all (fun f => checkSamples f (uniform 299 f)) = true
#guard (features.filter (fun f => f != .verifyFunction)).all
    (fun f => !checkSamples f (uniform 300 f)) = true
#guard checkSamples .verifyFunction (uniform 999 .verifyFunction) = true
#guard checkSamples .verifyFunction (uniform 1000 .verifyFunction) = false
#guard below (ms 119999) 120000 = true
#guard below (ms 120000) 120000 = false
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
#guard checkSamples .hover (record .hover ⟨List.replicate 20 .negativeZero, .negativeZero, .negativeZero⟩) = true
#guard checkSamples .hover (record .hover ⟨List.replicate 20 .negativeZero, ms 0, ms 0⟩) = false
#guard checkSamples .hover (record .hover ⟨List.replicate 10 .negativeZero ++ List.replicate 10 (ms 0),
    .negativeZero, ms 0⟩) = true
#guard checkSamples .hover (record .hover ⟨List.replicate 10 (ms 0) ++ List.replicate 10 .negativeZero,
    ms 0, .negativeZero⟩) = true
#guard originalInputs.length = 153
#guard (originalInputs.map OriginalInput.key).eraseDups.length = 153
#guard below (.finite 599 2) 300 = true
#guard below (.finite 600 2) 300 = false
#guard checkSamples .hover (record .hover ⟨List.replicate 19 (ms 1), ms 1, ms 1⟩) = false
#guard checkSamples .hover (record .hover ⟨List.replicate 21 (ms 1), ms 1, ms 1⟩) = false
#guard checkSamples .hover { uniform 1 with reportedSamples := 19 } = false
#guard checkSamples .hover { uniform 1 with reportedSamples := 21 } = false
#guard checkSamples .hover { uniform 1 with budgetMs := 301 } = false
#guard checkSamples .verifyFunction { uniform 1 .verifyFunction with budgetMs := 999 } = false
#guard ([.nan, .positiveInfinity, .negativeInfinity, ms (-1), .finite 0 0] :
    List Duration).all (fun d => !validDuration d) = true
#guard checkSamples .hover (record .hover ⟨.nan :: List.replicate 19 (ms 1), ms 1, ms 1⟩) =
    false
#guard checkSamples .hover (record .hover ⟨List.replicate 20 (ms 1), ms 0, ms 1⟩) = false
#guard checkSamples .hover (record .hover ⟨List.replicate 20 (ms 1), ms 1, ms 0⟩) = false
#guard checkSamples .hover
    (record .hover ⟨List.replicate 19 (ms 1) ++ [ms 1000], ms 1, ms 1⟩) = true
#guard checkSamples .hover
    (record .hover ⟨List.replicate 18 (ms 1) ++ [ms 300, ms 1000], ms 1, ms 300⟩) = false
#guard checkSamples .hover
    (record .hover ⟨List.replicate 20 (.finite 2 2), ms 1, ms 1⟩) = true
#guard checkAccounting ⟨cells.map (fun c => (c, uniform 1 c.2)), ms 1⟩ = true
#guard checkAccounting ⟨cells.tail.map (fun c => (c, uniform 1 c.2)), ms 1⟩ = false
#guard checkAccounting ⟨cells.map (fun c => (c, uniform 1 c.2)), ms 120000⟩ = false
#guard checkAccounting
    ⟨((firstInput, .hover), uniform 1) :: cells.map (fun c => (c, uniform 1 c.2)), ms 1⟩ = false
private def reversedSamples : List Duration :=
  ((List.range 20).reverse).map (fun n => ms (Int.ofNat n))
#guard checkSamples .hover (record .hover ⟨reversedSamples, ms 9, ms 18⟩) = true
#guard checkSamples .hover (record .hover ⟨reversedSamples, ms 10, ms 18⟩) = false
#guard checkSamples .hover (record .hover ⟨reversedSamples, ms 9, ms 19⟩) = false
#guard checkAccounting
    ⟨(({firstInput with sha256 := "00"}, .hover), uniform 1) ::
      cells.tail.map (fun c => (c, uniform 1 c.2)), ms 1⟩ = false
#guard checkAccounting
    ⟨(({firstInput with key := "fixture-substitution.sol"}, .hover), uniform 1) ::
      cells.tail.map (fun c => (c, uniform 1 c.2)), ms 1⟩ = false
#guard checkAccounting
    ⟨(({firstInput with revision := "another-revision"}, .hover), uniform 1) ::
      cells.tail.map (fun c => (c, uniform 1 c.2)), ms 1⟩ = false
#guard checkAccounting ⟨[], ms 0⟩ = false
#guard checkAccounting ⟨[((firstInput, .hover), uniform 1)], ms 1⟩ = false
#guard checkAccounting
    ⟨List.replicate 1224 ((firstInput, .hover), uniform 1), ms 1⟩ = false
private def current : Owner := ⟨"file:///A.sol", 2, 4, "source", 7, 9, [("file:///B.sol", 3, "dep")], 5, 0, 1⟩
private def live : OwnershipState := ⟨current, true⟩
private def invalidations : List Invalidation :=
  [.edit "changed", .close, .reopen, .dependency [("file:///B.sol", 4, "dep2")], .cancel, .restart]
#guard ownerMatches live current
#guard invalidations.all (fun e => !ownerMatches (invalidate live e) current)
#guard invalidations.all (fun e => let s := invalidate live e; ownerMatches s s.owner == s.live)
#guard !ownerMatches (invalidate (invalidate live (.edit "changed")) (.edit "source")) current
#guard !ownerMatches (invalidate (invalidate live .close) .reopen) current
#guard !ownerMatches live { current with uri := "file:///Other.sol" }
#guard !ownerMatches live { current with declaration := 8 }
#guard !ownerMatches live { current with span := 10 }
private def capture : CaptureShape := ⟨"source bundle", "runtime bytes", 11, 12, 13, "response", current, .recorded⟩
#guard captureShapeMatches capture capture
#guard !captureShapeMatches capture { capture with channel := .injected }
#guard !captureShapeMatches capture { capture with sourceBytes := "substituted" }
#guard !captureShapeMatches capture { capture with processBirth := 14 }
#guard !captureShapeMatches capture { capture with clockBits := 15 }
#guard !captureShapeMatches capture { capture with owner := (invalidate live .restart).owner }
#guard !captureShapeMatches { capture with channel := .injected } { capture with channel := .injected }
#guard !captureShapeMatches capture { capture with runtimeBytes := "substituted" }
#guard !captureShapeMatches capture { capture with eventIndex := 16 }
#guard !captureShapeMatches capture { capture with payload := "substituted" }
end Solidity.Examples.Goals.EditorFeaturesProposal

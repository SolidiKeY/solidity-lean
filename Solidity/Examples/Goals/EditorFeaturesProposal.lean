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
/-! Supplied-record layer controls. Every record is SYNTHETIC: the guards show which
supplied records the checkers admit or refuse, nothing about actual compiler, LSP, view
or latency execution, and no general checker soundness. -/
private def sha (c : Char) : String := String.mk (List.replicate 64 c)
private def w0 : Owner := ⟨"file:///w.sol", 1, 1, sha 'a', 7, 9, [("file:///d.sol", 4, sha 'd')], 1, 1, 1⟩
private def bump (o : Owner) (i : Invalidation) : Owner := (invalidate ⟨o, true⟩ i).owner
private def hov (o : Owner) (id : Nat := 0) : Event := .published id .hover o (ms 1)
private def ask : Event := .requested 0 .hover
/- A current-owner response is admitted; a session left open is not. -/
#guard lifecycleOk w0 [ask, hov w0, .change .close] && !lifecycleOk w0 [ask, hov w0]
/- Edit, dependency change, cancellation and restart retire the pending request under
both the old and the new owner; a fresh request under the new owner is answered. -/
#guard ([.edit (sha 'c'), .dependency [], .cancel, .restart] : List Invalidation).all fun i =>
  !lifecycleOk w0 [ask, .change i, hov w0, .change .close] &&
  !lifecycleOk w0 [ask, .change i, hov (bump w0 i), .change .close] &&
  lifecycleOk w0 [.change i, ask, hov (bump w0 i), .change .close]
/- Restoring the earlier bytes does not restore the earlier owner. -/
#guard !lifecycleOk w0 [.change (.edit (sha 'c')), .change (.edit (sha 'a')), ask, hov w0, .change .close]
/- Close/reopen retires the request; changes need a live document, reopen a closed one. -/
#guard !lifecycleOk w0 [ask, .change .close, .change .reopen, hov (bump w0 .reopen), .change .close]
#guard lifecycleOk w0 [.change .close, .change .reopen, ask, hov (bump w0 .reopen), .change .close]
#guard !lifecycleOk w0 [.change .close, .change .restart] && !lifecycleOk w0 [.change .reopen, .change .close]
/- Unrequested, wrong-feature and doubly answered publications and reused ids fail. -/
#guard !lifecycleOk w0 [hov w0, .change .close]
#guard !lifecycleOk w0 [.requested 0 .completion, hov w0, .change .close]
#guard !lifecycleOk w0 [ask, hov w0, hov w0, .change .close]
#guard !lifecycleOk w0 [ask, hov w0, ask, .change .close]
/- Whole-run record: per input, one warmup and twenty trials of all eight features, each
later trial starting with an edit, as the existing harness appends text per trial. -/
private def wTrace (o : Owner) (trials : Nat := 21) (d : Duration := ms 1) (edit := true) : List Event :=
  ((List.range trials).flatMap fun n =>
    let v := { o with version := o.version + n, bytes := if n = 0 then o.bytes else sha 'c' }
    (if edit && n > 0 then [.change (.edit (sha 'c'))] else []) ++ features.zipIdx.flatMap fun (f, k) =>
      [.requested (8 * n + k) f, .published (8 * n + k) f (if edit then v else o) d]) ++ [.change .close]
private def wSession (i : OriginalInput) (u : String := i.key) : Session :=
  let o := { w0 with uri := u }
  ⟨⟨i, u, o.bytes, o.dependencies⟩, .originalExecution, o, wTrace o⟩
private def full : List (Cell × Samples) := cells.map fun c => (c, uniform 1 c.2)
private def good : RunEvidence := ⟨⟨full, ms 1⟩, originalInputs.map (wSession ·)⟩
private def w1 : Owner := { w0 with uri := firstInput.key }
/-- Replace the first session of the synthetic run. -/
private def withFirst (f : Session → Session) : RunEvidence :=
  { good with sessions := f (wSession firstInput) :: good.sessions.tail }
/- The synthetic record is accepted. Hence `∃ e, accepts e = true` would be provable from
invented data, which is why the closed statement reads the (empty) slot instead. -/
#guard accepts good && accepts (withFirst id)
/- The closed statement is false while no run is captured: no completion claim. -/
example : ¬ proposedEditorFeatures := by simp [proposedEditorFeatures, capturedRun]
/- Preparation, transport and injected records are never promoted. -/
#guard ([.preparation, .transport, .injected] : List Claim).all fun c =>
  !accepts (withFirst ({ · with claim := c }))
/- Missing warmup, an extra trial, durations differing from the accounting, an unclosed
session, diagnostics without edits, and publications under a changed snapshot fail. -/
#guard ([wTrace w1 20, wTrace w1 22, wTrace w1 21 (ms 2), (wTrace w1).dropLast, wTrace w1 (edit := false),
    .change (.dependency []) :: wTrace (bump w1 (.dependency []))] : List (List Event)).all fun t =>
  !accepts (withFirst ({ · with trace := t }))
/- A start on another document's URI, bytes or snapshot is refused. -/
#guard ([{ w1 with uri := "file:///other.sol" }, { w1 with bytes := sha 'c' }, { w1 with dependencies := [] }] :
    List Owner).all fun o => !accepts (withFirst ({ · with initial := o, trace := wTrace o }))
/- Identity shape: malformed hashes and a duplicate snapshot path. -/
#guard checkIdentity (wSession firstInput).identity &&
  ([({ · with workloadSha256 := sha 'A' }), ({ · with closure := [("x", 1, "ab")] }),
    ({ · with closure := [("x", 1, sha 'a'), ("x", 2, sha 'b')] })] : List (Identity → Identity)).all
  fun f => !checkIdentity (f (wSession firstInput).identity)
#guard !isSha256 (sha 'A') && !isSha256 "ab" && !isSha256 (sha 'g') && isSha256 (sha '0')
/- Sessions must cover all 153 inputs once, in order, on pairwise different documents. -/
#guard ([good.sessions.tail, good.sessions.reverse, wSession firstInput :: good.sessions,
    originalInputs.map (wSession · "file:///w.sol")] : List (List Session)).all fun l =>
  !accepts { good with sessions := l }
/- Incomplete accounting, the 120 s boundary, a slow cell, and a whole-run time below a
recorded sample (even -0) are refused. -/
#guard ([⟨full.tail, ms 1⟩, ⟨full, ms 120000⟩, ⟨full, .negativeZero⟩, ⟨full, .finite 1 2⟩,
    ⟨((firstInput, .hover), uniform 300) :: full.tail, ms 400⟩] : List AccountingRecord).all fun a =>
  !accepts { good with accounting := a }
#guard !accepts ⟨⟨[], ms 0⟩, []⟩
end Solidity.Examples.Goals.EditorFeaturesProposal

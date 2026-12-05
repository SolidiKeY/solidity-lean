import Solidity.Goals.EditorFeaturesProposal

/-! Structural controls only. Every record below is SYNTHETIC: it exercises the
checkers and is no measurement, approval or runtime evidence. The controls establish
which supplied records the provisional checkers admit or refuse, nothing about actual
compiler, LSP, view or latency execution, and no general checker soundness. -/

namespace Solidity.Examples.Goals.EditorFeaturesProposal
open Solidity.Goals.EditorFeaturesProposal

private def ms (n : Int) : Duration := .finite n 1
private def firstInput : OriginalInput := originalInputs.headD ⟨"", "", ""⟩
private def record (f : Feature) (v : List Duration × Duration × Duration) : Samples :=
  ⟨v.1, v.2.1, v.2.2, 20, p95Limit f⟩
private def uniform (n : Int) (f : Feature := .hover) : Samples :=
  record f ⟨List.replicate 20 (ms n), ms n, ms n⟩
private def full : List (Cell × Samples) := cells.map fun c => (c, uniform 1 c.2)

/- Full denominator: eight features, 153 distinct original keys, 1224 cells. -/
#guard features.length = 8 && cells.length = 1224 && originalInputs.length = 153
#guard (originalInputs.map OriginalInput.key).eraseDups.length = 153
/- Strict thresholds: 300 ms for seven features, 1000 ms for verify, 120 s whole run. -/
#guard features.all (fun f => checkSamples f (uniform 299 f))
#guard (features.filter (· != .verifyFunction)).all (fun f => !checkSamples f (uniform 300 f))
#guard checkSamples .verifyFunction (uniform 999 .verifyFunction) &&
  !checkSamples .verifyFunction (uniform 1000 .verifyFunction)
#guard below (ms 119999) 120000 && !below (ms 120000) 120000
#guard below (.finite 599 2) 300 && !below (.finite 600 2) 300
/- IEEE binary64: adjacent representable numbers at the threshold, signed zero,
subnormal, maximum finite, negative and nonfinite values. -/
#guard below (decodeBinary64 0x4072bfffffffffff) 300 && !below (decodeBinary64 0x4072c00000000000) 300
#guard !sameDuration (decodeBinary64 0x8000000000000000) (ms 0)
#guard below (decodeBinary64 0x8000000000000000) 300
#guard validDuration (decodeBinary64 1) && validDuration (decodeBinary64 0x7fefffffffffffff)
#guard !validDuration (decodeBinary64 0x8000000000000001)
#guard ([0x7ff0000000000000, 0xfff0000000000000, 0x7ff8000000000001] :
    List UInt64).all (fun bits => !validDuration (decodeBinary64 bits))
#guard checkSamples .hover (samplesFromBinary64
    (List.replicate 20 0x4072bfffffffffff) 0x4072bfffffffffff 0x4072bfffffffffff 20 300)
#guard !checkSamples .hover (samplesFromBinary64
    (List.replicate 20 0x4072c00000000000) 0x4072c00000000000 0x4072c00000000000 20 300)
#guard ([.nan, .positiveInfinity, .negativeInfinity, ms (-1), .finite 0 0] :
    List Duration).all (fun d => !validDuration d)
/- Summary identity keeps signed zero, though both compare as zero. -/
#guard checkSamples .hover (record .hover ⟨List.replicate 20 .negativeZero, .negativeZero, .negativeZero⟩)
#guard !checkSamples .hover (record .hover ⟨List.replicate 20 .negativeZero, ms 0, ms 0⟩)
#guard checkSamples .hover (record .hover
    ⟨List.replicate 10 .negativeZero ++ List.replicate 10 (ms 0), .negativeZero, ms 0⟩)
#guard checkSamples .hover (record .hover
    ⟨List.replicate 10 (ms 0) ++ List.replicate 10 .negativeZero, ms 0, .negativeZero⟩)
/- Exactly twenty samples; reported count and budget are checked, not trusted. -/
#guard ([19, 21] : List Nat).all fun n =>
  !checkSamples .hover (record .hover ⟨List.replicate n (ms 1), ms 1, ms 1⟩) &&
  !checkSamples .hover { uniform 1 with reportedSamples := n }
#guard !checkSamples .hover { uniform 1 with budgetMs := 301 }
#guard !checkSamples .verifyFunction { uniform 1 .verifyFunction with budgetMs := 999 }
/- Invalid raw samples and wrong summaries are refused; p95 is the nineteenth sorted
value, not the maximum; equal rationals are accepted. -/
#guard !checkSamples .hover (record .hover ⟨.nan :: List.replicate 19 (ms 1), ms 1, ms 1⟩)
#guard !checkSamples .hover (record .hover ⟨List.replicate 20 (ms 1), ms 0, ms 1⟩) &&
  !checkSamples .hover (record .hover ⟨List.replicate 20 (ms 1), ms 1, ms 0⟩)
#guard checkSamples .hover (record .hover ⟨List.replicate 19 (ms 1) ++ [ms 1000], ms 1, ms 1⟩)
#guard !checkSamples .hover (record .hover ⟨List.replicate 18 (ms 1) ++ [ms 300, ms 1000], ms 1, ms 300⟩)
#guard checkSamples .hover (record .hover ⟨List.replicate 20 (.finite 2 2), ms 1, ms 1⟩)
private def reversedSamples : List Duration :=
  ((List.range 20).reverse).map (fun n => ms (Int.ofNat n))
#guard checkSamples .hover (record .hover ⟨reversedSamples, ms 9, ms 18⟩)
#guard !checkSamples .hover (record .hover ⟨reversedSamples, ms 10, ms 18⟩) &&
  !checkSamples .hover (record .hover ⟨reversedSamples, ms 9, ms 19⟩)
/- Whole-run accounting: the synthetic full record passes; a missing, surplus,
duplicated, substituted or subset cell, an empty run and the 120 s boundary fail. -/
#guard checkAccounting ⟨full, ms 1⟩ && !checkAccounting ⟨full.tail, ms 1⟩ && !checkAccounting ⟨full, ms 120000⟩
/- One slow cell, and a whole-run time below a recorded sample (even -0), are refused. -/
#guard !checkAccounting ⟨((firstInput, .hover), uniform 300) :: full.tail, ms 400⟩
#guard !checkAccounting ⟨full, .negativeZero⟩ && !checkAccounting ⟨full, .finite 1 2⟩
#guard !checkAccounting ⟨((firstInput, .hover), uniform 1) :: full, ms 1⟩
#guard ([{ firstInput with sha256 := "00" }, { firstInput with key := "fixture-substitution.sol" },
    { firstInput with revision := "another-revision" }] : List OriginalInput).all fun i =>
  !checkAccounting ⟨((i, .hover), uniform 1) :: full.tail, ms 1⟩
#guard !checkAccounting ⟨[], ms 0⟩ && !checkAccounting ⟨[((firstInput, .hover), uniform 1)], ms 1⟩
#guard !checkAccounting ⟨List.replicate 1224 ((firstInput, .hover), uniform 1), ms 1⟩

/- Lifecycle and invalidation. `own` is a synthetic authority. -/
private def sha (c : Char) : String := String.mk (List.replicate 64 c)
private def own : Owner := ⟨"file:///w.sol", 1, 1, sha 'a', sha 'b', 1⟩
private def v2 : Owner := { own with version := 2, bytes := sha 'c' }
private def hov (o : Owner) (id : Nat := 0) : Event := .published id .hover o (ms 1)
/- A current-owner response is admitted; a session left open is not. -/
#guard lifecycleOk [.opened own, .requested 0 .hover, hov own, .closed]
#guard !lifecycleOk [.opened own, .requested 0 .hover, hov own]
/- An edit retires the pending request under both the old and the new authority;
a fresh request under the new version is answered normally. -/
#guard !lifecycleOk [.opened own, .requested 0 .hover, .edited v2, hov own, .closed]
#guard !lifecycleOk [.opened own, .requested 0 .hover, .edited v2, hov v2, .closed]
#guard lifecycleOk [.opened own, .edited v2, .requested 0 .hover, hov v2, .closed]
/- Restoring the exact earlier bytes needs a new version; then it is a new authority. -/
#guard !lifecycleOk [.opened own, .edited v2, .edited own, .closed]
#guard lifecycleOk [.opened own, .edited v2, .edited { own with version := 3 }, .closed]
/- Dependency change, backend restart, cancellation and close/reopen retire requests. -/
#guard !lifecycleOk [.opened own, .requested 0 .hover,
    .depsChanged { own with deps := sha 'd' }, hov { own with deps := sha 'd' }, .closed]
#guard !lifecycleOk [.opened own, .requested 0 .hover,
    .restarted { own with backend := 2 }, hov { own with backend := 2 }, .closed]
#guard !lifecycleOk [.opened own, .restarted own, .closed] &&
  !lifecycleOk [.opened own, .depsChanged own, .closed]
#guard !lifecycleOk [.opened own, .requested 0 .hover, .cancelled 0, hov own, .closed]
#guard !lifecycleOk [.opened own, .requested 0 .hover, .closed, .opened { own with incarnation := 2 },
    hov { own with incarnation := 2 }, .closed]
#guard !lifecycleOk [.opened own, .closed, .opened own, .closed]
#guard lifecycleOk [.opened own, .requested 0 .hover, .closed, .opened { own with incarnation := 2 },
    .requested 1 .hover, hov { own with incarnation := 2 } 1, .closed]
/- Unrequested, wrong-feature and doubly answered publications and reused ids fail. -/
#guard !lifecycleOk [.opened own, hov own, .closed]
#guard !lifecycleOk [.opened own, .requested 0 .completion, hov own, .closed]
#guard !lifecycleOk [.opened own, .requested 0 .hover, hov own, hov own, .closed]
#guard !lifecycleOk [.opened own, .requested 0 .hover, hov own, .requested 0 .hover, .closed]

/- Whole-run evidence: per input, one warmup and twenty trials of all eight features,
each trial ending with an edit, as the existing harness appends text per trial. -/
private def trace (trials : Nat := 21) (d : Duration := ms 1) (edit := true) (o := own) : List Event :=
  .opened o :: ((List.range trials).flatMap fun n =>
    let v := { o with version := n + 1, bytes := if n = 0 then o.bytes else sha 'c' }
    (if edit && n > 0 then [.edited v] else []) ++ features.zipIdx.flatMap fun (f, k) =>
      [.requested (8 * n + k) f, .published (8 * n + k) f (if edit then v else o) d]) ++ [.closed]
private def ident (i : OriginalInput) (u := "file:///w.sol") : Identity :=
  ⟨i, u, sha 'a', [(u, sha 'a')], sha 'b'⟩
private def session (i : OriginalInput) : Session :=
  ⟨ident i i.key, .originalExecution, trace (o := { own with uri := i.key })⟩
private def good : RunEvidence := ⟨⟨full, ms 1⟩, originalInputs.map session⟩
/-- Replace the first session of the synthetic run. -/
private def withFirst (f : Session → Session) : RunEvidence :=
  { good with sessions := f (session firstInput) :: good.sessions.tail }
private def own1 : Owner := { own with uri := firstInput.key }
/- The synthetic run is accepted. Hence `∃ e, accepts e = true` would be provable from
invented data, which is why the candidate reads the (empty) evidence slot instead. -/
#guard accepts good && accepts (withFirst id)
/- The candidate is closed, and false while no run is captured: no completion claim. -/
example : ¬ proposedEditorFeatures := by simp [proposedEditorFeatures, capturedRun]
/- Preparation, transport and injected evidence are never promoted. -/
#guard ([.preparation, .transport, .injected] : List Claim).all fun c =>
  !accepts (withFirst ({ · with claim := c }))
/- Missing warmup, an extra trial, durations differing from the accounting, an
unclosed session, diagnostics without edits, another document's URI or bytes at open,
a reopen onto other bytes, and publications under a changed closure are refused. -/
#guard ([trace 20 (o := own1), trace 22 (o := own1), trace 21 (ms 2) (o := own1),
    (trace (o := own1)).dropLast, trace (edit := false) (o := own1), trace,
    trace (o := { own1 with bytes := sha 'c' }), trace (o := { own1 with deps := sha 'd' }),
    [.opened own1, .closed] ++ trace (o := { own1 with incarnation := 2, bytes := sha 'c' })] :
    List (List Event)).all fun t => !accepts (withFirst ({ · with trace := t }))
/- Identity shape: malformed hashes, a closure without the workload, a duplicate path. -/
#guard checkIdentity (ident firstInput) && ([({ · with workloadSha256 := sha 'A' }),
    ({ · with closureSha256 := "ab" }), ({ · with closure := [("file:///w.sol", sha 'a'), ("x", sha 'g')] }),
    ({ · with closure := [] }), ({ · with closure := [("file:///w.sol", sha 'a'), ("file:///w.sol", sha 'e')] })] :
    List (Identity → Identity)).all fun f => !checkIdentity (f (ident firstInput))
#guard !isSha256 (sha 'A') && !isSha256 "ab" && !isSha256 (sha 'g') && isSha256 (sha '0')
/- Two inputs measured on one workload document are refused. -/
#guard !accepts { good with sessions := good.sessions.map fun s =>
  ⟨ident s.identity.input, s.claim, trace⟩ }
/- Sessions must cover all 153 inputs once, in order; accounting must be complete. -/
#guard ([good.sessions.tail, good.sessions.reverse, session firstInput :: good.sessions] :
    List (List Session)).all fun l => !accepts { good with sessions := l }
#guard !accepts { good with accounting := ⟨full.tail, ms 1⟩ } &&
  !accepts { good with accounting := ⟨full, ms 120000⟩ }
#guard !accepts ⟨⟨[], ms 0⟩, []⟩

end Solidity.Examples.Goals.EditorFeaturesProposal

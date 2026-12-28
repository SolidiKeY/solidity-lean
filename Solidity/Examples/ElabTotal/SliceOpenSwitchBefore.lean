import Solidity.Correctness.Elab.KnotStable.RankClosed.SliceOpenBoundsV2

/-!
Compare the empty-view inline entries. `check` runs the cases against two supplied
implementations so the switch can pass the retained legacy body explicitly. It
compares constructor representations of the complete view and ordered prelude,
and the exact error string. For `SliceOpenBoundsV2.malformedStart`, `check`
requires `MalformedAgreement` for those same two entries and executes its
legacy callback premise. This records the full result without expanding the
4,294,968,357 copies that exhaust the interpreter stack on the full run.

`checkDepth` forces the recursive-base cutoff, and the node guard checks
the depth-zero refusal at one callback. For an admitted `#sliceRaw` the
initial depth is `openNest 1 b i j + 1`. The hypotheses of `Agree.openWith` then
give the strict slack in `openF_agree` for recursive bases and in `nodeF_agree`
for bounds. In `nodeF_agree`, conditional recursion spends one unit, and
`slicePackV2_packs` bounds packing with no views. The proof never uses a
depth-zero callback on this path. With no views, the read arms pack slices
without calling the view callback. Descriptors and rejected shapes bypass the
callbacks altogether. `inlineSliceOpenV2_depth` captures the resulting equality
at any depth at or above `nest 1 e` for the total entry's initial state.
`totalMalformed` gives the exact output at the separate `RawExpr.mapM` fuel
cut. `legacyMalformed` gives the same output conditional on the repeating
legacy callback step, which `check` runs once.
-/

namespace Solidity.Examples.ElabTotal.SliceOpenSwitchBefore

open SliceOpenDepth
open ElabKnotLaws.RankClosed
open ElabSliceOpen (openWith)
open RawExpr (name num)

private abbrev Result := Except String (SliceView × List RawStmt)

/-- The type of either public entry, including the retained legacy body after the switch. -/
abbrev InlineOpener := String → RawExpr → Result

private def observe : Result → Except String String
  | .ok (v, pre) => .ok (reprStr (v.base, v.off, v.fin, pre))
  | .error msg => .error msg

private def raw (b i j : RawExpr) : RawExpr := .call "#sliceRaw" [b, i, j]
private def slice (b i j : RawExpr) : RawExpr := .call "#slice" [b, i, j]
private def desc (b i j : RawExpr) : RawExpr := .call "#sliceDesc" [b, i, j]
private def toEnd : RawExpr := .call "#sliceEnd" []
private def data : RawExpr := name "data"
private def valueSlice : RawExpr := slice data (num 4) toEnd
private def len : RawExpr := .field valueSlice "length"
private def element : RawExpr := .index valueSlice len
private def decode : RawExpr := .call "abi.decode" [valueSlice, .tuple [name "uint"]]
private def nestedBase : RawExpr := raw (slice (raw data (num 1) (name "n"))
  (num 2) toEnd) (name "i") (name "j")
private def descriptor : RawExpr := desc (name "base") (name "offset") (name "finish")
private def belowBase : RawExpr := raw (raw data (num 1) (num 3)) (num 0) (num 1)

private def belowBaseResult : Result :=
  let base := "#slice$#slice$t$outer$view$base"
  .ok ({ base, off := num 1, fin := num 2 },
    [.declMemory (.named "#sliceBase") base (some data),
     .require (.binop .le (num 3) (.field (name base) "length")),
     .require (.binop .le (num 1) (num 2))])

private def successes : List (String × RawExpr) :=
  [("mixed nested bases", nestedBase),
   ("recursive base cutoff input", belowBase),
   ("descriptor base", raw descriptor (num 1) (name "n")),
   ("reversed bounds", raw data (num 3) (num 1)),
   ("length and element bounds", raw data element len),
   ("slice copy as call argument", raw data (.call "f" [slice valueSlice len toEnd]) toEnd),
   ("ABI decode in both bounds", raw data decode (.binop .add decode len)),
   ("conditional bounds", raw data
     (.ternary (.binop .and (.binop .lt len (num 4)) (.binop .or (name "c") (name "d")))
       (.ternary (name "d") element decode) len)
     (.ternary (name "c") decode len)),
   ("malformed raw base", raw (.call "#sliceRaw" [data]) (num 0) toEnd),
   ("descriptor passthrough", descriptor)]

private def refusals : List (String × RawExpr) :=
  [("assignment into slice", raw data (.assign element (num 1)) toEnd),
   ("compound assignment into slice", raw data (num 0) (.opAssign .add element (num 1))),
   ("conditional increment into slice",
     raw data (.ternary (name "c") (.incDec .postInc element) len) toEnd)]

private def rejected : List (String × RawExpr) :=
  [("bare name", data),
   ("unpacked entry", valueSlice),
   ("malformed unpacked entry", malformed),
   ("malformed raw entry", .call "#sliceRaw" [data]),
   ("malformed descriptor arity", .call "#sliceDesc" [data, num 0]),
   ("malformed descriptor base", desc (num 0) (num 0) (num 1))]

private def checkOutput (label : String) (e : RawExpr) (expected actual : Result) : IO Unit := do
  let expected := observe expected
  let actual := observe actual
  let agrees := match expected, actual with
    | .ok lhs, .ok rhs | .error lhs, .error rhs => lhs == rhs
    | _, _ => false
  unless agrees do
    throw <| IO.userError s!"{label}, t = \"t\", input: {reprStr e}\nexpected: {reprStr expected}\nactual: {reprStr actual}"

private def writeRefusal : String :=
  "a calldata slice written or rebound through a calldata local: refused (docs/semantic-gaps.md, \"Bytes and strings\")"

private def includes (text needle : String) : Bool := (text.splitOn needle).length > 1

/-! The malformed start repeats one map step more than four billion times.
These equalities retain the exact output without expanding the copies. -/

private abbrev initialFlags : Bool × Bool := (false, false)
private abbrev initialState : SliceSt := ([], [], 0, #[])
private abbrev copyCount : Nat := RawExpr.mapMSlack + malformed.fuel

#guard copyCount == 4294968357

private def malformedResult (bound : RawExpr) : Result :=
  let offset := name "#slice$t$view$s"
  .ok ({ base := "b", off := offset, fin := num 0 },
    [.decl (.named "uint") "#slice$t$view$s" (some bound),
     .require (.binop .le offset (num 0))])

private theorem malformedBody (opn : Opener) (node : RawExpr → SliceM RawExpr)
    {f : String} {args : List RawExpr}
    (h : malformed.mapM node initialFlags initialState =
      ((.call f args, initialFlags), initialState)) :
    inlineBody (openWith opn node) "t" SliceOpenBoundsV2.malformedStart =
      malformedResult (.call f args) := by
  change (do
    let (v, (_, _, _, pre)) := ((openWith opn node "t" (desc (name "b") (num 0) (num 0))
      malformed toEnd).run' initialFlags).run initialState
    let some v := v | throw "an inline calldata slice cannot be opened"
    pure (v, pre.toList) : Result) = _
  unfold openWith desc toEnd
  simp only [StateT.run', StateT.run, StateT.bind, bind, StateT.map, Functor.map,
    pure, StateT.pure, h, modifyThe, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
    StateT.lift, monadLift, MonadLift.monadLift, SliceView.len, sliceSub, if_true, Except.pure]
  rfl

/-- At the repeating node, the legacy and total maps take the same step. -/
private theorem malformedMap
    (step : sliceNode malformed initialFlags initialState =
      ((.call "#sliceCopy" [malformed], initialFlags), initialState)) : ∀ n,
    RawExpr.mapMFuel sliceNode n malformed initialFlags initialState =
      RawExpr.mapMFuel (nodeF slicePackV2 2) n malformed initialFlags initialState
  | 0 => rfl
  | n + 1 => by
    have sameStep : nodeF slicePackV2 2 malformed initialFlags initialState =
        sliceNode malformed initialFlags initialState := step.symm
    simp only [RawExpr.mapMFuel_succ, bind, StateT.bind, sameStep, step,
      List.mapM_cons, List.mapM_nil, malformedMap step n]

/-- Exact legacy result given its repeating callback step at this input and state. -/
theorem legacyMalformed
    (step : sliceNode malformed initialFlags initialState =
      ((.call "#sliceCopy" [malformed], initialFlags), initialState)) :
    inlineBody (openWith sliceOpen sliceNode) "t" SliceOpenBoundsV2.malformedStart =
      malformedResult (copies copyCount) :=
  malformedBody _ _ ((malformedMap step copyCount).trans
    (malformed_copies 1 initialFlags initialState rfl copyCount))

/-- Exact total result, including both ordered statements and the map fuel cut. -/
theorem totalMalformed :
    inlineSliceOpenV2 "t" SliceOpenBoundsV2.malformedStart =
      malformedResult (copies copyCount) := by
  have depth : nest 1 SliceOpenBoundsV2.malformedStart = 2 := by decide
  unfold inlineSliceOpenV2
  rw [depth]
  exact malformedBody _ _ (malformed_copies 1 initialFlags initialState rfl copyCount)

/-- At the single state visited on each repeat, the legacy callback wraps the
malformed slice and preserves the flags and state. -/
def LegacyMalformedStep : Prop :=
  sliceNode malformed initialFlags initialState =
    ((.call "#sliceCopy" [malformed], initialFlags), initialState)

/-- Both supplied entries have the pinned view and ordered prelude on the
exact malformed start, given the repeating legacy callback step. -/
def MalformedAgreement (legacy total : InlineOpener) : Prop :=
  LegacyMalformedStep →
    legacy "t" SliceOpenBoundsV2.malformedStart = malformedResult (copies copyCount) ∧
    total "t" SliceOpenBoundsV2.malformedStart = malformedResult (copies copyCount)

/-- Certify the malformed fixture once the supplied entries expose the legacy
body and the landed total body at that exact input. -/
theorem malformedAgreement (legacy total : InlineOpener)
    (legacyBody : legacy "t" SliceOpenBoundsV2.malformedStart =
      inlineBody (openWith sliceOpen sliceNode) "t" SliceOpenBoundsV2.malformedStart)
    (totalBody : total "t" SliceOpenBoundsV2.malformedStart =
      inlineSliceOpenV2 "t" SliceOpenBoundsV2.malformedStart) :
    MalformedAgreement legacy total :=
  fun step => ⟨legacyBody.trans (legacyMalformed step), totalBody.trans totalMalformed⟩

private def checkMalformedStep : IO Unit := do
  let ((e, flags), (views, origins, counter, pre)) :=
    sliceNode malformed initialFlags initialState
  unless reprStr e == reprStr (.call "#sliceCopy" [malformed] : RawExpr) &&
      flags == initialFlags && views.isEmpty && origins.isEmpty && counter == 0 && pre.isEmpty do
    throw <| IO.userError s!"malformedStart legacy callback: {reprStr e} at {reprStr flags}"

/-- Compare both entries on the executable fixtures and check the repeating
step used in their exact symbolic comparison of `malformedStart`. -/
def check (legacy total : InlineOpener) (_ : MalformedAgreement legacy total) : IO Unit := do
  checkMalformedStep
  for (label, e) in successes ++ refusals ++ rejected do
    checkOutput label e (legacy "t" e) (total "t" e)
  for (label, e) in successes ++ refusals do
    let out := observe (total "t" e)
    let .ok rendered := out | throw <| IO.userError s!"{label}: {reprStr out}"
    let refused := (refusals.any (fun entry => entry.1 == label))
    unless includes rendered sliceRefusedName == refused &&
        (!refused || includes rendered (reprStr writeRefusal)) do
      throw <| IO.userError s!"{label}: {rendered}"
  for (label, e) in rejected do
    checkOutput label e (.error "internal: a slice descriptor") (total "t" e)
  checkOutput "descriptor passthrough" descriptor
    (.ok ({ base := "base", off := name "offset", fin := name "finish" }, []))
    (total "t" descriptor)

/-- Force a recursive-base cutoff and compare the initial depth with two larger depths. -/
def checkDepth (total : InlineOpener) : IO Unit := do
  checkOutput "depth zero, recursive base" belowBase
    (.error "an inline calldata slice cannot be opened") (inlineOpenF 0 "t" belowBase)
  checkOutput "initial depth, recursive base" belowBase belowBaseResult (total "t" belowBase)
  for (label, e) in successes ++ refusals ++ rejected do
    let initial := total "t" e
    for extra in [1, 3] do
      checkOutput (s!"{label}, depth {nest 1 e + extra}") e initial
        (inlineOpenF (nest 1 e + extra) "t" e)

-- Check the cutoff callback directly. Mapping it would wrap the message
-- child in a new refusal at every step until the separate map fuel cut.
#guard match nodeF slicePackV2 0 (num 0) initialFlags initialState with
  | ((e, (false, false)), ([], [], 0, pre)) =>
    reprStr e == reprStr (sliceRefuse "nested past the elaborator's depth") && pre.isEmpty
  | _ => false

#eval check inlineSliceOpen inlineSliceOpenV2
  (malformedAgreement inlineSliceOpen inlineSliceOpenV2 rfl rfl)
#eval checkDepth inlineSliceOpenV2

/-- info: 'Solidity.SliceOpenDepth.inlineSliceOpenV2_depth' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms inlineSliceOpenV2_depth
/-- info: 'Solidity.Examples.ElabTotal.SliceOpenSwitchBefore.legacyMalformed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms legacyMalformed
/-- info: 'Solidity.Examples.ElabTotal.SliceOpenSwitchBefore.totalMalformed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms totalMalformed
/-- info: 'Solidity.Examples.ElabTotal.SliceOpenSwitchBefore.malformedAgreement' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms malformedAgreement

end Solidity.Examples.ElabTotal.SliceOpenSwitchBefore

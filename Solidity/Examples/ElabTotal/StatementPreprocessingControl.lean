import Solidity.Correctness.Elab.KnotEdges

namespace Solidity.Examples.ElabTotal.StatementPreprocessingControl

open Semantics ElabLoopMeasure

private def widths : Contract := {
  vars := [("wide", .prim .uint), ("small", .prim .uint)]
  widths := [("wide#bytes", 2), ("small#bytes", 1)]
}

private def assignment : RawStmt := .assign (.name "wide") (.name "small")

private def widened : RawStmt := .assign (.name "wide") (widenBytes 1 2 (.name "small"))

private theorem assignment_run : bytesStmt widths [] assignment = .ok widened := by
  simp only [assignment, bytesStmt, RawStmt.mapExprsM, (bytesPure_other widths []).2.1,
    pure, Except.pure, bind, Except.bind] <;> rfl

/-- The extra assignment conversion pads the operand without changing statement control. -/
example : widened.control = assignment.control :=
  bytesStmt_control widths [] assignment widened assignment_run

private def loopStmt : RawStmt := .forLoop {} [assignment] (some (.bool true)) [] [.eval []]

private theorem loop_run : bytesStmt widths [] loopStmt = .ok loopStmt := by
  simp only [loopStmt, bytesStmt, RawStmt.mapExprsM, RawLoopSpec.mapM,
    (bytesPure_other widths []).2.2.1, Option.mapM, pure, Except.pure, bind, Except.bind] <;> rfl

/-- Byte preprocessing leaves nested statements alone, including the initializer
that the callee-side measure counts twice. -/
example : stmtCount loopStmt = 1 ∧ CalleeKernel.stmtWeight loopStmt = 4 := by
  have count := bytesStmt_count widths [] loopStmt loopStmt loop_run
  have weight := bytesStmt_weight widths [] loopStmt loopStmt loop_run
  refine ⟨count.trans ?_, weight.trans ?_⟩ <;> rfl

/-- The extra conversion stays within the node budget on a real bytes1-to-bytes2 assignment. -/
example : (widenBytes 1 2 (.name "small")).nodes ≤ 4 * 1 + 3 := by
  refine RawStmt.bytesStmt_own_nodes widths [] assignment widened assignment_run _ ?_ 1 ?_
    (ElabV3.bytesPure_nodes widths []) (ElabV3.toBytesAt?_nodes widths [])
  · simp [widened, RawStmt.exprs]
  · intro x hx
    simp only [assignment, RawStmt.exprs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide

/-- The actual byte and narrow passes retain the `for` initializer and body,
and the bound applies to the whole resulting statement. -/
example : ∃ mid out, bytesStmt widths [] loopStmt = .ok mid ∧
    mid.mapExprsM (narrowPure widths true []) = .ok out ∧
    out.blocks = [[assignment], [.eval []], []] ∧
    ElabV2.stmtHeight out ≤ 176 * ElabV2.stmtHeight loopStmt + 119 := by
  have narrow : loopStmt.mapExprsM (narrowPure widths true []) = .ok loopStmt := by
    simp only [loopStmt, RawStmt.mapExprsM, RawLoopSpec.mapM,
      (narrowPure_other widths true []).2.2.1, Option.mapM, pure, Except.pure, bind, Except.bind] <;> rfl
  have byteBlocks := RawStmt.bytesStmt_blocks widths [] loopStmt loopStmt loop_run
  have narrowBlocks := RawStmt.mapExprsM_blocks (narrowPure widths true []) loopStmt loopStmt narrow
  exact ⟨loopStmt, loopStmt, loop_run, narrow, (narrowBlocks.trans byteBlocks).trans rfl,
    ElabAgree.bytesStmt_narrow_stmtHeight widths [] [] true loopStmt loopStmt loopStmt loop_run narrow⟩

section CustomError

local instance : FreshNames := .ofPrefixes "tmp" "ref" "idx" "mref"

private def errorWidths : Contract := {
  widths with errors := [("Wide", {
    params := [("x", .prim .uint)], widths := [("x#bytes", 2)], body := []
  })]
}

private def errorArgumentRun : ElabM (List RawExpr) := do
  let args := [RawExpr.name "small"]
  let some d := lookupBy "Wide" errorWidths.errors | pure args
  unless d.params.length == args.length do
    throw s!"`Wide` takes {d.params.length} arguments, given {args.length}"
  let Γ ← ctx
  (d.params.zip args).mapM fun ((n, _), a) =>
    ElabM.lift (toBytesAt? errorWidths Γ (lookupBy (n ++ "#bytes") d.widths) a a)

/-- A declared custom error widens its bytes1 input to bytes2 under a
non-default fresh-name spelling and preserves the elaboration state. -/
example (sc : ElabScope) (counter : Nat) (memo : CallMemo) :
    errorArgumentRun sc ([], counter) memo =
      .ok (([widenBytes 1 2 (.name "small")], ([], counter)), memo) ∧
    ElabCallHeight.heights [widenBytes 1 2 (.name "small")] ≤
      ElabCallHeight.heights [.name "small"] + 10 := by
  have run : errorArgumentRun sc ([], counter) memo =
      .ok (([widenBytes 1 2 (.name "small")], ([], counter)), memo) := rfl
  exact ⟨run, ElabControlProof.errorArgs_height errorWidths "Wide" [.name "small"]
    sc ([], counter) memo _ ([], counter) memo run⟩

end CustomError

section FunctionCall

local instance : FreshNames := .ofPrefixes "tmp" "ref" "idx" "mref"

private def functionContract : Contract :=
  { widths with funs := [("handler", { params := [("x", .prim .uint)], body := [] })] }

/-- A nonempty call through an external member rewrites the receiver.
Both height bounds apply to the observed rewritten statement. -/
example :
    let args := [RawExpr.field (.name "this") "handler", .num 7]
    let outArgs := [RawExpr.field (.env .selfAddress) "handler", .num 7]
    fnPure functionContract [] (.call callValueName args) = .ok (.call callValueName outArgs) ∧
      ElabCallHeight.heights (RawStmt.call (.name callValueName) outArgs).exprs ≤
        12 * ElabCallHeight.heights (RawStmt.call (.name callValueName) args).exprs + 108 ∧
      ElabV2.stmtHeight (.call (.name callValueName) outArgs) ≤
        12 * ElabV2.stmtHeight (.call (.name callValueName) args) + 9 := by
  intro args outArgs
  have receiver : extMember? functionContract [] (.field (.name "this") "handler") =
      some (.env .selfAddress, "handler") := rfl
  have run : fnPure functionContract [] (.call callValueName args) =
      .ok (.call callValueName outArgs) := by
    change fnPure functionContract [] (.call callValueName [.field (.name "this") "handler", .num 7]) = _
    rw [fnPure_callValue functionContract [] callValueName _ _ (by decide) (by decide) (by decide)]
    simp only [receiver, (fnPure_other functionContract []).2.2.2, (fnPure_other functionContract []).1,
      List.mapM_cons, List.mapM_nil, pure_bind] <;> rfl
  refine ⟨run, ElabAgree.fnPure_statement_call_height_fresh functionContract [] callValueName args _ run,
    ElabAgree.fnStmt_entry_stmtHeight_fresh functionContract [] _ _ ?_⟩
  change (do let e ← fnPure functionContract [] (.call callValueName args)
             pure (RawStmt.call (.name callValueName) (match e with | .call _ as => as | _ => args))) = _
  rw [run] <;> rfl

end FunctionCall

private def quantifiedGuard : RawExpr := .binop .eqB (.name "i") (.name "i")

private def annotatedLoop : RawStmt :=
  .whileLoop {qinv := [.all .uint "i" (.expr quantifiedGuard)]} (.bool true) []

private theorem quantifiedGuard_mem : quantifiedGuard ∈ annotatedLoop.exprs := by
  simp [annotatedLoop, RawStmt.exprs, RawLoopSpec.exprs, RawInv.exprs]

/-- The traversal visits the loop condition and retains the quantified invariant verbatim. -/
example : ElabCallHeight.height quantifiedGuard ≤ 11 * ElabV2.stmtHeight annotatedLoop := by
  apply RawStmt.narrowPure_own_height widths true [] annotatedLoop annotatedLoop
    ?_ quantifiedGuard quantifiedGuard_mem
  simp only [annotatedLoop, RawStmt.mapExprsM, RawLoopSpec.mapM,
    (narrowPure_other widths true []).2.2.1, Option.mapM, pure, Except.pure, bind, Except.bind] <;> rfl


private def namedFuns : List (Name × FunDecl) :=
  [("pick", { params := [("x", .prim .uint), ("x", .prim .uint), ("y", .prim .uint)], body := [] })]

private def namedInput : RawExpr :=
  .named "pick" ["x", "x", "y"] [.num 7]

private def namedOutput : RawExpr :=
  .call "pick" [.num 7, .num 7, .num 0]

/-- The actual pass fills the declaration's arity, copying the first actual
and supplying zero for the missing value. The input labels account for both. -/
example : namedInput.orderNamed namedFuns = .ok namedOutput ∧
    namedInput.nodes < namedOutput.nodes ∧ RawExpr.WidthLE 3 namedOutput ∧
    namedOutput.nodes ≤ 4 ^ ElabCallHeight.height namedInput := by
  have input : RawExpr.WidthLE 3 namedInput := by
    refine .intro (by decide) ?_
    intro a ha
    simp only [namedInput, RawExpr.parts, List.mem_singleton] at ha
    subst a
    exact .intro (by decide) (by simp [RawExpr.parts])
  have run : namedInput.orderNamed namedFuns = .ok namedOutput := rfl
  have stmtRun : (RawStmt.eval [namedInput]).mapExprsM (RawExpr.orderNamed namedFuns) =
      .ok (.eval [namedOutput]) := rfl
  have output := RawStmt.orderNamed_own_widthLE namedFuns
    (by simpa only [RawStmt.exprs, List.mem_singleton, forall_eq] using input)
    stmtRun namedOutput (by simp [RawStmt.exprs])
  exact ⟨run, by decide, output, Nat.le_trans output.nodes_le
    (Nat.pow_le_pow_right (by decide) (ElabV3.orderNamed_height _ _ _ run))⟩


private def namedLoopBody : List RawStmt := [.whileLoop {} (.bool true) [.eval [.num 9]]]

/-- Named normalization rewrites the outer condition and keeps both nested
blocks. The rank bound is on the full result statement. -/
example :
    let s := RawStmt.whileLoop {} namedInput namedLoopBody
    let out := RawStmt.whileLoop {} namedOutput namedLoopBody
    out.blocks = s.blocks ∧ ElabV2.stmtHeight out ≤ ElabV2.stmtHeight s + 9 := by
  intro s out
  have run : s.mapExprsM (RawExpr.orderNamed namedFuns) = .ok out := rfl
  refine ⟨RawStmt.mapExprsM_blocks _ s out run, ?_⟩
  have height := RawStmt.mapExprsM_stmtHeight (RawExpr.orderNamed namedFuns) s out run 1 0 (by decide)
    (fun x y h => by simpa using ElabV3.orderNamed_height namedFuns x y h)
  simpa using height

section UncheckedPush

local instance : FreshNames := .ofPrefixes "tmp" "ref" "idx" "mref"

private def pushContract : Contract := {
  vars := [("small", .ref (.array (.prim .uint)))], widths := [("small[]", 8)]
}

private def smallPath : TExpr pushContract [] :=
  .path (.ref (.array (.prim .uint))) (.loc (.root "small" rfl))

/-- The selected `uint8[]` subtraction arm pushes `255` and leaves the
state and memo intact. Its exact continuation receives the same raw list. -/
example (sc : ElabScope) (counter : Nat) (memo : CallMemo) :
    let b := RawExpr.name "small"
    let xs := [RawStmt.call (.field b "push") [.num 255]]
    let emit : List RawStmt → ElabM (List RawStmt) := fun ss => pure (ss ++ ss)
    let push := ElabAgree.uncheckedPushList pushContract .sub b (.num 1)
    push sc ([], counter) memo = .ok ((xs, ([], counter)), memo) ∧
      ElabAgree.UncheckedPushPayload b (.num 1) xs ∧
      (push >>= emit) sc ([], counter) memo = .ok ((xs ++ xs, ([], counter)), memo) := by
  intro b xs emit push
  let atState (m : ElabM (List RawStmt)) := m sc ([], counter) memo
  have found : synth pushContract [] b = .ok smallPath := by
    change synth pushContract [] (.name "small") = _
    rw [synth]
    rfl
  have runSynth : synthM pushContract b sc ([], counter) memo =
      .ok ((⟨[], smallPath⟩, ([], counter)), memo) := by
    change ((ElabM.lift (synth pushContract [] b) >>= fun t =>
      (pure ⟨[], t⟩ : ElabM ((Γ : NCtx) × TExpr pushContract Γ.ctx))) sc ([], counter) memo) = _
    rw [found]
    rfl
  have bindSynth (next : ((Γ : NCtx) × TExpr pushContract Γ.ctx) → ElabM (List RawStmt)) :
      atState (synthM pushContract b >>= next) = atState (next ⟨[], smallPath⟩) := by
    change (do let ((v, st), m) ← synthM pushContract b sc ([], counter) memo
               next v sc st m) = _
    rw [runSynth]
    rfl
  have bindCtx (next : ECtx → ElabM (List RawStmt)) :
      atState (ctx >>= next) = atState (next []) := rfl
  have width : widthIn pushContract [] (.index b (.num 0)) = 8 := by decide
  have applyArm (sink : List RawStmt → ElabM (List RawStmt)) :
      atState (push >>= sink) = atState (sink xs) := by
    have arm := ElabAgree.uncheckedPushList_bind pushContract .sub b (.num 1) sink
    refine (congrArg atState arm).trans ?_
    rw [bindSynth]
    simp only [smallPath, PrimTy.isNumeric, if_true, pure_bind, bind_pure]
    rw [bindCtx, width]
    rfl
  have run : push sc ([], counter) memo = .ok ((xs, ([], counter)), memo) := by
    simpa only [atState, bind_pure] using applyArm pure
  exact ⟨run, ElabAgree.uncheckedPushList_observed pushContract .sub b (.num 1)
    sc ([], counter) memo xs ([], counter) memo run, (applyArm emit).trans rfl⟩

end UncheckedPush

end Solidity.Examples.ElabTotal.StatementPreprocessingControl

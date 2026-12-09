import Solidity.Correctness.Lowering.Sim.Match.AssociationV2.Provenance
import Solidity.Syntax.Elab.Stmt

/-! Kernel provenance consumers and finite compiled cache/caller controls. -/
namespace Solidity.Examples.Lowering.Sim.AssociationV2.Provenance

open Solidity.Correctness.Lowering.Sim.AssociationV2.Provenance
open Solidity.Correctness.Lowering.Total.Pipeline.Allocation
open Solidity.ElabCallTrace

/-- A repeated call uses the first duplicate key, allocates from index 3,
then restores the caller's counter 10 without altering the memo. -/
example (sc : ElabScope) (Γ : ECtx) :
    let memo : CallMemo := { starts := [(calleeKey "f" false sc, 3),
      (calleeKey "f" false sc, 99)] }
    (do
      let entry ← CallMemo.enter true "f" false
      let name ← freshCapture "probe"
      CallMemo.leave entry
      pure name : ElabM Var) sc (Γ, 10) memo =
      .ok ((.fresh "probe" 3, (Γ, 10)), memo) := by
  dsimp only
  let memo : CallMemo := { starts := [(calleeKey "f" false sc, 3),
    (calleeKey "f" false sc, 99)] }
  have he : CallMemo.enter true "f" false sc (Γ, 10) memo =
      .ok (((some 3, 10), (Γ, 3)), memo) := by
    simpa only [memo, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Semantics.lookupBy] using enter_run true "f" false sc Γ 10 memo
  exact memo_run true "f" false (freshCapture "probe") sc (Γ, 10) memo
    (some 3, 10) (Γ, 3) memo he

/-- First entry and a later entry share the first index, not the later counter. -/
example (sc : ElabScope) (Γ : ECtx) :
    CallMemo.enter true "f" false sc (Γ, 7) {} =
      .ok (((none, 7), (Γ, 7)), { starts := [(calleeKey "f" false sc, 7)] }) ∧
    CallMemo.enter true "f" false sc (Γ, 20)
        { starts := [(calleeKey "f" false sc, 7)] } =
      .ok (((some 7, 20), (Γ, 7)), { starts := [(calleeKey "f" false sc, 7)] }) :=
  enter_first_then_repeat "f" false sc Γ 7 20 {} rfl

/-- Failure after memo entry returns only the same error, not a restored state. -/
example (sc : ElabScope) (Γ : ECtx) (memo : CallMemo) :
    (do
      let entry ← CallMemo.enter false "f" false
      let result ← (throw "body failed" : ElabM Nat)
      CallMemo.leave entry
      pure result : ElabM Nat) sc (Γ, 10) memo = .error "body failed" := rfl

/-- Fresh entries need not preserve a high-water mark supplied by the caller. -/
example (sc : ElabScope) (Γ : ECtx) (memo : CallMemo) :
    CallMemo.leave (none, 10) sc (Γ, 2) memo = .ok (((), (Γ, 2)), memo) := rfl

/-- Repeated entries restore a higher caller counter and preserve the memo. -/
example (sc : ElabScope) (Γ : ECtx) (memo : CallMemo) :
    CallMemo.leave (some 3, 10) sc (Γ, 2) memo = .ok (((), (Γ, 10)), memo) :=
  leave_run (some 3, 10) sc Γ 2 memo

/-- An empty reused name vector fails at index zero without allocating. -/
example (rf : RecFrame) (sc : ElabScope) (locals : ECtx × Nat) (memo : CallMemo) :
    (match (rf.params.take 0)[0]? with
      | some x => pure x
      | none => throw "internal: f's recursive frame has no name 0" :
        ElabM Var) sc locals memo =
      .error "internal: f's recursive frame has no name 0" := rfl

/-- Context mismatch retains the exact reused-frame failure. -/
example (C : Contract) (F : Ctx) (rf : RecFrame) (sc : ElabScope)
    (locals : ECtx × Nat) (memo : CallMemo) (h : (rf.below.frame == F) = false) :
    (if rf.below.frame == F then pure (rf.below.get C F)
      else throw "internal: f's recursive frame has another context" :
        ElabM (Unit → Prog C F F)) sc locals memo =
      .error "internal: f's recursive frame has another context" := by
  simp only [h, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- The head matching frame is selected before any older frame. -/
example (rf older : RecFrame) (sc : ElabScope) :
    ({ sc with recs := rf :: older :: sc.recs } : ElabScope).recs.find?
      (·.name == rf.name) = some rf := by
  simp only [List.find?_cons, beq_self_eq_true]

/-- A failing fresh callback propagates its error with arbitrary caller memo. -/
example [FreshNames] {C : Contract} {F : Ctx}
    (input : Nat → (Unit → Prog C F F) → RecursiveFrameInput C F)
    (sc : ElabScope) (locals : ECtx × Nat) (memo : CallMemo) (err : String) :
    checkFirstRecursiveFrame (fun _ => throw err) input sc locals memo = .error err :=
  (fresh_failure _ _ _ _ _ _).mpr rfl


private def C0 : Contract := { vars := [] }
private def outer : ElabScope := { funs := [], unchecked := true }
private def callerMemo : CallMemo := { starts := [("caller", 19)] }
private def frameMemo : CallMemo := { starts := [("frame", 2)] }
private def input (n : Nat) (below : Unit → Prog C0 [] []) :
    RecursiveFrameInput C0 [] :=
  { alias := "f", params := [], rets := [], raw := [], outer,
    funs := [], selfFrame := false, locals := [], start := 3,
    afterLowerCounter := 7, placementNames := [], depth := n, below }

local instance : FreshNames := .ofPrefixes "se" "sp" "ie" "mv"

/-- Frame-local memo begins empty; the callback sees the lowering counter and
reset scope flags, then writes a distinct memo and lower final counter. -/
private def callback (_ : List RawStmt) : ElabM (SProg C0) := fun sc locals memo =>
  if memo.starts.isEmpty && locals.2 == 7 && !sc.top && !sc.unchecked then
    .ok (([], ([], 2)), frameMemo)
  else .error "incorrect frame state"

/-- The first checked frame keeps its local output and preserves caller memo,
installing 2 rather than max 2 50 as the caller counter. -/
example :
    checkFirstRecursiveFrame callback input outer ([], 50) callerMemo =
      .ok (((recursiveFrameThunk callback input,
        { elaborated := [], afterLocals := ([], 2), afterMemo := frameMemo,
          placed := ⟨[], .nil⟩ }), ([], 2)), callerMemo) := rfl

/-- Successful reuse returns exactly the opaque access operation and keeps the
caller's complete state. It supplies no freshly checked output or event. -/
example (sc : ElabScope) (locals : ECtx × Nat) (memo : CallMemo) :
    let rf : RecFrame := { name := "f", params := [], rets := [], depth := 4, below := ⟨C0, [], fun _ => Prog.recBase⟩ }
    (if rf.below.frame == [] then pure (rf.below.get C0 [])
      else throw "internal: f's recursive frame has another context" :
        ElabM (Unit → Prog C0 [] [])) sc locals memo =
      .ok ((rf.below.get C0 [], locals), memo) := rfl

/-- A callback can succeed while placement fails: its named local has no slot
in the empty recursive frame. This is not classified as callback failure. -/
example :
    let parts : SProg C0 := [.of [(.user "missing", .val .bool)] .revert]
    let result := runRecursiveFrame (fun _ => pure parts)
      (input 0 (fun _ => Prog.recBase))
    (match result with | .error _ => true | .ok _ => false) = true := rfl

/-- Reusing the second parameter preserves its exact fresh identifier, including
its old index, without consuming the caller counter or changing either state. -/
example (rf : RecFrame) (sc : ElabScope) (locals : ECtx × Nat) (memo : CallMemo) :
    let reused := { rf with params := [.user "first", .fresh "parameter" 3] }
    (match reused.params[1]? with
      | some x => pure x
      | none => throw "internal: f's recursive frame has no name 1" :
        ElabM Var) sc locals memo =
      .ok ((.fresh "parameter" 3, locals), memo) := rfl

/-- Lowering observation records both actual state transitions, even when the
action replaces the locals and memo and decreases the counter. -/
example (sc : ElabScope) (before after : ECtx) (memo nextMemo : CallMemo)
    (raw : List RawStmt) :
    observeCallLowering (fun _ _ _ => .ok ((raw, (after, 2)), nextMemo))
        sc (before, 10) memo =
      .ok (((raw, sc, ((before, 10), memo), ((after, 2), nextMemo)),
        (after, 2)), nextMemo) := rfl


private def lowerSegment : ElabM (List RawStmt) := do
  modify fun (Γ, _) => (Γ, 7)
  pure []

private def betweenSegment : ElabM Unit := do
  set (([] : ECtx), 50)
  modifyThe CallMemo fun _ => callerMemo

private def checkedSegment :
    ElabM ((Unit → Prog C0 [] []) × FirstFrameEvent C0) := do
  let (raw, sc, before, after) ← observeCallLowering lowerSegment
  let k := (← get).2
  betweenSegment
  let frameScope ← read
  checkFirstFrameEvent callback
    (fun n bt => { input 0 (fun _ => Prog.recBase) with
      raw := raw, outer := frameScope, afterLowerCounter := k, depth := n, below := bt })
    { params := [], body := [] } 0 0 [] sc before after

/-- The state-changing segment actually succeeds, so its linkage control is
not a vacuous implication from an impossible frame run. -/
example : (match checkedSegment outer ([], 3) frameMemo with
    | .ok _ => true | .error _ => false) = true := rfl

/-- Assembly preparation replaces the caller counter and memo, while the
checked input remains linked to the preceding lowering observation. -/
example (thunk : Unit → Prog C0 [] []) (event : FirstFrameEvent C0)
    (final : ECtx × Nat) (memo : CallMemo)
    (h : checkedSegment outer ([], 3) frameMemo =
      .ok (((thunk, event), final), memo)) :
    event.frameInput.outer = outer ∧
    event.frameInput.afterLowerCounter = event.afterLower.1.2 := by
  obtain ⟨hs, ho, hk, _⟩ := observed_fresh_segment_links lowerSegment betweenSegment
    callback (input 0 (fun _ => Prog.recBase)) { params := [], body := [] }
    0 0 [] outer ([], 3) final frameMemo memo thunk event h
  exact ⟨ho.trans hs, hk⟩

private def isRevertBody {C : Contract} (P : SProg C) : Bool :=
  match P with
  | [⟨_, _, .revert⟩] => true
  | _ => false

/-- Finite compiled control: a hit cannot be obtained from the logical
`body? = pure none` interpretation. This is not a kernel cache-correctness proof. -/
private def compiledCacheProbe (C other : Contract) : Except String Bool := do
  let locals : ECtx × Nat := ([("caller", .val .bool)], 50)
  let key := calleeKey "cache-probe" false outer
  let action : ElabM Bool := do
    let entry ← CallMemo.enter true "cache-probe" false
    let missing ← CallMemo.body? C key 50
    CallMemo.setBody C key 50 [] 7
    let first ← CallMemo.body? C key 50
    let wrongKey ← CallMemo.body? C (calleeKey "other" false outer) 50
    let wrongStart ← CallMemo.body? C key 51
    let wrongContract ← CallMemo.body? other key 50
    let afterReads ← get
    let memoAfterReads ← getThe CallMemo
    CallMemo.setBody C key 50 [.of [] .revert] 11
    let replacement ← CallMemo.body? C key 50
    modify fun (Γ, _) => (Γ, 91)
    let repeated ← CallMemo.enter true "cache-probe" false
    let repeatLocals ← get
    let repeatedBody ← CallMemo.body? C key 50
    CallMemo.leave repeated
    pure (entry == (none, 50) && missing.isNone &&
      (match first with | some (P, k) => P.isEmpty && k == 7 | none => false) &&
      wrongKey.isNone && wrongStart.isNone && wrongContract.isNone &&
      afterReads == locals && memoAfterReads.bodies.length == 1 &&
      memoAfterReads.starts == (key, 50) :: callerMemo.starts &&
      (match replacement with | some (P, k) => isRevertBody P && k == 11 | none => false) &&
      repeated == (some 50, 91) && repeatLocals == locals &&
      (match repeatedBody with | some (P, k) => isRevertBody P && k == 11 | none => false))
  let ((ok, final), memo) ← action outer locals callerMemo
  pure (ok && final == (locals.1, 91) &&
    memo.starts == (key, 50) :: callerMemo.starts &&
    memo.bodies.map Prod.fst == [(key, 50), (key, 50)])

/-- info: Except.ok true -/
#guard_msgs in
#eval compiledCacheProbe C0 { vars := [("different-contract", .prim .bool)] }

/-- Finite production-path control. A miss computes and caches the callback's
body; a later hit must bypass a failing callback. This observes compiled cache
behavior, not a universal correctness theorem for its unsafe representation. -/
private def compiledInlinedBodyProbe (C : Contract) : Except String Bool := do
  let caller : ECtx := [("caller", .val .bool)]
  let frame : ECtx := [("frame", .val .bool)]
  let hitCaller : ECtx := [("hit-caller", .val .bool)]
  let decl : FunDecl := { params := [], body := [] }
  let scope := [("probe", decl)]
  let key := calleeKey "inline-probe" false outer
  let exactBody : SProg C → Bool := fun P => match P with
    | [s] => s.Γ == [] && s.Γ' == [] && isRevertBody P
    | _ => false
  let good : ElabRec C := { (default : ElabRec C) with
    elabStmtsP := fun raw sc st memo =>
      if raw.isEmpty && st == (frame, 50) && sc.funs.map Prod.fst == scope.map Prod.fst &&
          !sc.top && !sc.selfFrame && !sc.unchecked &&
          sc.inlined == (50, 50) :: outer.inlined &&
          memo.starts == callerMemo.starts && memo.bodies.isEmpty then
        .ok (([.of [] .revert], (frame, 7)),
          { memo with starts := ("callback", 3) :: memo.starts })
      else .error "incorrect inline frame" }
  let bad : ElabRec C := { (default : ElabRec C) with
    elabStmtsP := fun _ => throw "cache callback reached" }
  let run := fun rc f shared start =>
    inlinedBody C rc f decl [] shared false false scope start caller frame
  let ((body, afterMiss), memo) ← run good "inline-probe" true 50
    outer (caller, 50) callerMemo
  let ((cached, afterRead), readMemo) ← CallMemo.body? C key 50 outer afterMiss memo
  let ((hit, afterHit), hitMemo) ← run bad "inline-probe" true 50
    outer (hitCaller, 91) memo
  let ((hitCached, afterHitRead), hitReadMemo) ←
    CallMemo.body? C key 50 outer afterHit hitMemo
  let cachedOK := fun value => match value with
    | some (P, k) => exactBody P && k == 7
    | none => false
  let memoOK := fun (m : CallMemo) =>
    m.starts == ("callback", 3) :: callerMemo.starts &&
    m.bodies.map Prod.fst == [(key, 50)]
  let fails := fun result => match result with
    | .error e => e == "cache callback reached"
    | .ok _ => false
  pure (exactBody body && afterMiss == (caller, 7) && memoOK memo &&
    cachedOK cached && afterRead == afterMiss && memoOK readMemo &&
    exactBody hit && afterHit == (hitCaller, 7) && memoOK hitMemo &&
    cachedOK hitCached && afterHitRead == afterHit && memoOK hitReadMemo &&
    fails (run bad "inline-probe" true 51 outer (caller, 91) memo) &&
    fails (run bad "other-inline-probe" true 50 outer (caller, 91) memo) &&
    fails (run bad "inline-probe" false 50 outer (caller, 91) memo) &&
    fails (run bad "inline-probe" true 50 outer (caller, 91) callerMemo))

/-- info: Except.ok true -/
#guard_msgs in
#eval compiledInlinedBodyProbe C0

private def linkedC : Contract :=
  { C0 with
    funs := [("f", {
      params := []
      body := [.decl (.named "uint") "temp" none, .call (.name "f") []] })] }
private def linkedScope : ElabScope := { outer with funs := linkedC.funs }
private def linkedCallbacks : ElabRec linkedC :=
  { (default : ElabRec linkedC) with
    elabStmtsP := fun _ _ st _ => .ok (([], (st.1, 2)), frameMemo) }
private def linkedRun :=
  elabCallRetWithTraceV2 linkedC linkedCallbacks "f" [] none
    256 false false false false linkedScope ([], 50) callerMemo

/- Executable recursive-wrapper success control: lowering consumes names, while the frame
callback independently replaces the final caller counter with 2. -/
#guard match linkedRun with
  | .ok (((_, some e), st), _) =>
      st.2 == 2 && decide (e.afterLower.1.2 > e.beforeLower.1.2)
  | _ => false

/-- Both caller APIs retain the actual lowering equation, and distinguish its
captured counter from the final caller counter. -/
example (out : CallResult linkedC) (event : FirstFrameEvent linkedC)
    (final : ECtx × Nat) (memo : CallMemo)
    (h : linkedRun = .ok (((out, some event), final), memo)) :
    event.frameInput.afterLowerCounter = event.afterLower.1.2 ∧
    calleeBody linkedC event.declaration event.«renaming» false
      (false || linkedScope.selfFrame) event.calleeLocals
      event.loweringScope event.beforeLower.1 event.beforeLower.2 =
        .ok ((event.loweredRaw, event.afterLower.1), event.afterLower.2) := by
  obtain ⟨entry, inside, entered, coreSt, coreMemo, _, hc, _⟩ :=
    (elabCallRetWithTraceV2_eq_ok_iff linkedC linkedCallbacks "f" [] none
      256 false false false false linkedScope ([], 50) final
      callerMemo memo (out, some event)).mp h
  have core := core_event_input_links linkedC linkedCallbacks "f" [] none
    256 false false false false linkedScope inside coreSt entered coreMemo
    out event hc
  have wrapped := wrapper_event_input_links linkedC linkedCallbacks "f" [] none
    256 false false false false linkedScope ([], 50) final callerMemo memo
    out event h
  exact ⟨wrapped.2.2.1, core.2.2.2⟩

/-- Original wrapper success supplies the event witness; no event header or
reader-link premise is provided by the caller. -/
example (out : CallResult linkedC) (final : ECtx × Nat) (memo : CallMemo)
    (h : elabCallRetWith linkedC linkedCallbacks "f" [] none
      256 false false false false linkedScope ([], 50) callerMemo =
        .ok ((out, final), memo)) :
    ∃ observed,
      elabCallRetWithTraceV2 linkedC linkedCallbacks "f" [] none
        256 false false false false linkedScope ([], 50) callerMemo =
          .ok (((out, observed), final), memo) ∧
      ∀ event, observed = some event → event.frameInput.outer = linkedScope := by
  obtain ⟨observed, traced, links⟩ := caller_event_input_links linkedC linkedCallbacks
    "f" [] none 256 false false false false linkedScope ([], 50) final callerMemo memo out h
  exact ⟨observed, traced, fun event he => (links event he).2.1.trans (links event he).1⟩

private def selectedDecl : FunDecl :=
  { params := [], body := [], payable := true }
private def duplicateScope : ElabScope :=
  { linkedScope with funs := [("padding", default), ("f", selectedDecl), ("f", default)] }
private def duplicateRun :=
  elabCallRetWithTraceV2 linkedC linkedCallbacks "f" [] none
    256 false false false false duplicateScope ([], 50) callerMemo

/- Finite compiled control: caller lookup selects the first duplicate at 1,
while the contract lookup selects 0 and its declaration is different. -/
#guard match duplicateRun with
  | .ok (((_, some e), _), _) =>
      e.callerIndex == 1 && e.contractIndex == 0 && e.declaration.payable
  | _ => false

/-- The selected declaration equation follows from the actual wrapper success,
including the first duplicate index, without supplying any header premise. -/
example (out : CallResult linkedC) (event : FirstFrameEvent linkedC)
    (final : ECtx × Nat) (memo : CallMemo)
    (h : duplicateRun = .ok (((out, some event), final), memo)) :
    event.callerIndex = 1 ∧ event.contractIndex = 0 ∧
      event.declaration = selectedDecl := by
  obtain ⟨_, _, _, _, hi, hd, hc⟩ := wrapper_event_header_provenance linkedC
    linkedCallbacks "f" [] none 256 false false false false duplicateScope
    ([], 50) final callerMemo memo out event h
  have index : event.callerIndex = 1 := Option.some.inj hi.symm
  refine ⟨index, hc, ?_⟩
  rw [index] at hd
  exact Option.some.inj hd.symm

private def reusedFrame : RecFrame :=
  { name := "f", params := [], rets := [], depth := 4,
    below := ⟨linkedC, [], fun _ => Prog.recBase⟩ }
private def reusedScope : ElabScope := { linkedScope with recs := [reusedFrame] }
private def rejectingCallbacks : ElabRec linkedC :=
  { linkedCallbacks with elabStmtsP := fun _ => throw "unexpected fresh frame" }
private def reusedRun :=
  elabCallRetWithTraceV2 linkedC rejectingCallbacks "f" [] none
    256 false false false false reusedScope ([], 50) callerMemo

/- Finite compiled reuse control: a fresh callback would fail, yet reuse succeeds
without an event and preserves this no-argument call's locals, counter and memo. -/
#guard match reusedRun with
  | .ok (((_, none), st), memo) =>
      st.1.isEmpty && st.2 == 50 && decide (memo.starts = callerMemo.starts) && memo.bodies.isEmpty
  | _ => false

/-- Finite compiled control of the returned recursive call, including forcing
its reused thunk. The first matching alias wins; a mismatched first frame must
fail rather than falling back to an older frame with the same alias. -/
private def compiledReusedBodyProbe : Except String Bool := do
  let first : RecFrame := { reusedFrame with
    below := ⟨linkedC, [], fun _ => .cons .revert .nil⟩ }
  let older : RecFrame := { reusedFrame with depth := 9 }
  let run := fun frames =>
    elabCallRetWithTraceV2 linkedC rejectingCallbacks "f" [] none
      256 false false false false { reusedScope with recs := frames }
      ([], 50) callerMemo
  let (((out, event), st), memo) ← run [first, older]
  let bodyOK := match out.1 with
    | [⟨_, _, .callRec alias depth _ _ thunk⟩] =>
        alias == "f" && depth == 4 &&
          (match thunk () with | .cons .revert .nil => true | _ => false)
    | _ => false
  let wrong : RecFrame := { first with
    below := ⟨linkedC, [.val .bool], fun _ => Prog.recBase⟩ }
  let failureOK := match run [wrong, older] with
    | .error e => e == "internal: f's recursive frame has another context"
    | .ok _ => false
  pure (bodyOK && out.2.1.isNone && out.2.2.isEmpty && event.isNone &&
    st == ([], 50) && memo.starts == callerMemo.starts && memo.bodies.isEmpty &&
    failureOK)

/-- info: Except.ok true -/
#guard_msgs in
#eval compiledReusedBodyProbe

/-- Arbitrary successful reused calls cannot emit fresh events. This theorem
makes no general state-preservation claim about argument preparation. -/
example (out : CallResult linkedC) (observed : Option (FirstFrameEvent linkedC))
    (final : ECtx × Nat) (memo : CallMemo)
    (h : reusedRun = .ok (((out, observed), final), memo)) : observed = none := by
  apply wrapper_reused_or_constructor_no_event linkedC rejectingCallbacks "f" [] none
    256 false false false false reusedScope ([], 50) final callerMemo memo out observed h
  exact Or.inr (by intro impossible; cases impossible)

/-- Original caller success gives one witness carrying both provenance groups. -/
example (out : CallResult linkedC) (final : ECtx × Nat) (memo : CallMemo)
    (h : elabCallRetWith linkedC linkedCallbacks "f" [] none
      256 false false false false duplicateScope ([], 50) callerMemo =
        .ok ((out, final), memo)) :
    ∃ observed,
      elabCallRetWithTraceV2 linkedC linkedCallbacks "f" [] none
        256 false false false false duplicateScope ([], 50) callerMemo =
          .ok (((out, observed), final), memo) ∧
      ∀ event, observed = some event →
        event.frameInput.outer = duplicateScope ∧ event.callerIndex = 1 := by
  obtain ⟨observed, traced, provenance⟩ := caller_event_provenance linkedC linkedCallbacks
    "f" [] none 256 false false false false duplicateScope ([], 50) final callerMemo memo out h
  refine ⟨observed, traced, ?_⟩
  intro event he
  obtain ⟨links, _, _, _, _, index, _⟩ := provenance event he
  exact ⟨links.2.1.trans links.1, Option.some.inj index.symm⟩

/-- Actual wrapper success links the checked thunk to the uninstrumented full tuple. -/
example (out : CallResult linkedC) (event : FirstFrameEvent linkedC)
    (final : ECtx × Nat) (memo : CallMemo)
    (h : linkedRun = .ok (((out, some event), final), memo)) :
    ∃ (Γ : NCtx) (ps : Ctx) (args : Args linkedC Γ.ctx ps)
      (mret : Option (RefTy × Var × Bool)) (mrets : List (Var × LocalTy)) (call : SStmt linkedC),
      AssembledFrame linkedCallbacks.elabStmtsP "f" Γ args call event ∧
      args.separated Γ.names = true ∧
      out = ([call], mret.map (fun (R, r, storage) => (Γ, R, r, storage)), mrets) := by
  obtain ⟨Γ, ps, args, mr, mrs, call, checked, separated, result⟩ :=
    wrapper_event_occurrence linkedC linkedCallbacks "f" [] none
      256 false false false false linkedScope ([], 50) final callerMemo memo out event h
  exact ⟨Γ, ps, args, mr, mrs, call, checked, separated, result⟩

private def instrumentedScope : ElabScope :=
  { linkedScope with retainFailureData := true, top := true }
private def instrumentedRun :=
  elabCallRetWithTraceV2 linkedC linkedCallbacks "f" [] none
    256 false false false false instrumentedScope ([], 50) callerMemo

/- Finite compiled control ensures the instrumentation-enabled fixture actually succeeds. -/
#guard match instrumentedRun with
  | .ok (((out, some _), _), _) => out.1.length == 1
  | _ => false

/-- The returned code retains withPanics instead of equating it to the original thunk. -/
example (out : CallResult linkedC) (event : FirstFrameEvent linkedC)
    (final : ECtx × Nat) (memo : CallMemo)
    (h : instrumentedRun = .ok (((out, some event), final), memo)) :
    ∃ (Γ : NCtx) (ps : Ctx) (args : Args linkedC Γ.ctx ps) (call : SStmt linkedC),
      AssembledFrame linkedCallbacks.elabStmtsP "f" Γ args call event ∧
      out.1 = [{ call with s := call.s.withPanics }] := by
  obtain ⟨Γ, ps, args, mr, mrs, call, checked, _, result⟩ :=
    wrapper_event_occurrence linkedC linkedCallbacks "f" [] none
      256 false false false false instrumentedScope ([], 50) final callerMemo memo out event h
  exact ⟨Γ, ps, args, call, checked, congrArg Prod.fst result⟩

/-- One actual original-caller trace simultaneously supplies occurrence and lowering linkage. -/
example (out : CallResult linkedC) (final : ECtx × Nat) (memo : CallMemo)
    (h : elabCallRetWith linkedC linkedCallbacks "f" [] none
      256 false false false false linkedScope ([], 50) callerMemo =
        .ok ((out, final), memo)) :
    ∃ observed,
      elabCallRetWithTraceV2 linkedC linkedCallbacks "f" [] none
        256 false false false false linkedScope ([], 50) callerMemo =
          .ok (((out, observed), final), memo) ∧
      ∀ event, observed = some event →
        ReturnedFrame linkedScope linkedCallbacks.elabStmtsP "f" out event ∧
        event.frameInput.outer = linkedScope := by
  obtain ⟨observed, traced, both⟩ := caller_event_occurrence linkedC linkedCallbacks
    "f" [] none 256 false false false false linkedScope ([], 50) final callerMemo memo out h
  refine ⟨observed, traced, ?_⟩
  intro event he
  obtain ⟨occurrence, links, _⟩ := both event he
  exact ⟨occurrence, links.2.1.trans links.1⟩

/- Finite compiled control of the recorded first-frame push on the actual
wrapper run: the base depth, the recursive function scope, the combined self
frame, the start counter (50 in this finite run; no theorem identifies it with
the caller counter) paired with the after-lowering counter, and the pushed
frame's alias and depth. -/
#guard match linkedRun with
  | .ok (((_, some e), _), _) =>
      e.frameInput.depth == recDepth - 1 && e.frameInput.funs.map (·.1) == ["f"] &&
      e.frameInput.selfFrame == false && e.frameInput.start == 50 &&
      e.frameInput.scope.inlined.head? == some (50, e.afterLower.1.2) &&
      decide (e.afterLower.1.2 > 50) &&
      e.frameInput.scope.recs.map (fun r => (r.name, r.depth)) == [("f", recDepth - 1)]
  | _ => false

/-- Actual original-caller success records the selected first-frame push: the
pushed frame is `f` at the unrolled base, over the recursive function scope. -/
example (out : CallResult linkedC) (final : ECtx × Nat) (memo : CallMemo)
    (h : elabCallRetWith linkedC linkedCallbacks "f" [] none
      256 false false false false linkedScope ([], 50) callerMemo =
        .ok ((out, final), memo)) :
    ∃ observed,
      elabCallRetWithTraceV2 linkedC linkedCallbacks "f" [] none
        256 false false false false linkedScope ([], 50) callerMemo =
          .ok (((out, observed), final), memo) ∧
      ∀ event, observed = some event →
        event.frameInput.depth = recDepth - 1 ∧
        event.frameInput.selfFrame = false ∧
        event.frameInput.funs = linkedC.funs.take event.contractIndex ++
          (linkedC.funs.drop event.contractIndex).filter
            (fun entry => (recPartnersC linkedC "f").contains entry.1) ∧
        event.frameInput.scope.inlined =
          (event.frameInput.start, event.afterLower.1.2) :: linkedScope.inlined ∧
        event.frameInput.scope.recs =
          RecFrame.mk "f" event.parameterNames event.returnNames (recDepth - 1)
            ⟨linkedC, event.frameContext, fun _ => Prog.recBase⟩ :: linkedScope.recs := by
  obtain ⟨observed, traced, recorded⟩ := caller_event_recorded_frame linkedC
    linkedCallbacks "f" [] none 256 false false false false linkedScope ([], 50)
    final callerMemo memo out h
  refine ⟨observed, traced, fun event he => ?_⟩
  obtain ⟨_, push, base, scope⟩ := recorded event he
  rw [scope]
  exact ⟨base.1, push.2.2.2.2.2.2.2, push.2.2.2.2.2.2.1, rfl, rfl⟩

/-- The returned call's lazy thunk unrolls the recorded family: every level is
the checked base input with only depth and below replaced. -/
example (out : CallResult linkedC) (event : FirstFrameEvent linkedC)
    (final : ECtx × Nat) (memo : CallMemo)
    (h : linkedRun = .ok (((out, some event), final), memo)) :
    ∃ (Γ : NCtx) (ps : Ctx) (args : Args linkedC Γ.ctx ps) (slots outCtx : Ctx)
      (ret : CallRet Γ.ctx slots outCtx)
      (input : Nat → (Unit → Prog linkedC (slots ++ ps) (slots ++ ps)) →
        RecursiveFrameInput linkedC (slots ++ ps)),
      out.1 = [.of Γ (.callRec "f" recDepth args ret
        (recursiveFrameThunk linkedCallbacks.elabStmtsP input))] ∧
      ∀ n below, input n below =
        { input (recDepth - 1) (fun _ => Prog.recBase) with depth := n, below := below } := by
  obtain ⟨recorded, _⟩ := wrapper_event_recorded_frame linkedC linkedCallbacks "f" [] none
    256 false false false false linkedScope ([], 50) final callerMemo memo out event h
  obtain ⟨Γ, ps, args, _, _, call, ⟨slots, outCtx, ret, thunk, ⟨input, _, _, _, _, ht, hf⟩,
    hc⟩, _, result⟩ := recorded
  refine ⟨Γ, ps, args, slots, outCtx, ret, input, ?_, hf⟩
  rw [result, hc, ← ht]
  rfl

/-- Finite public-path control for `uint temp; f();`, using the actual
elaborator callbacks. Observed state and call shape agree with the traced run;
this is not the missing universal public-name equation, nor thunk equality. -/
private def publicFreshProbe : Except String Bool := do
  let ((publicOut, publicState), publicMemo) ←
    elabCallRet linkedC "f" [] none 256 false false false false
      linkedScope ([], 50) callerMemo
  let (((tracedOut, observed), tracedState), tracedMemo) ←
    elabCallRetWithTraceV2 linkedC (elabRec linkedC ()) "f" [] none
      256 false false false false linkedScope ([], 50) callerMemo
  let some event := observed | throw "missing production fresh event"
  let callShape := fun (out : CallResult linkedC) =>
    out.2.1.isNone && out.2.2.isEmpty &&
      (match out.1 with | [s] => s.Γ.isEmpty && s.Γ'.isEmpty | _ => false) &&
      (match out.1 with
      | [⟨_, _, .callRec alias depth args .none _⟩] =>
          alias == "f" && depth == recDepth && args.names.isEmpty
      | _ => false)
  let memoOK := fun (memo : CallMemo) =>
    memo.starts == callerMemo.starts && memo.bodies.isEmpty
  let missingPublic := elabCallRet linkedC "missing" [] none
    256 false false false false linkedScope ([], 50) callerMemo
  let missingTraced := elabCallRetWithTraceV2 linkedC (elabRec linkedC ())
    "missing" [] none 256 false false false false linkedScope ([], 50) callerMemo
  let failureOK := match missingPublic, missingTraced with
    | .error a, .error b =>
        a == "missing is not a function declared before this one" && a == b
    | _, _ => false
  pure (callShape publicOut && callShape tracedOut && publicState == tracedState &&
    publicState.1.isEmpty && publicState.2 == event.frameOutput.afterLocals.2 &&
    memoOK publicMemo && memoOK tracedMemo &&
    event.alias == "f" && event.callerIndex == 0 && event.contractIndex == 0 &&
    !event.frameOutput.elaborated.isEmpty &&
    event.frameInput.afterLowerCounter == event.afterLower.1.2 &&
    decide (event.afterLower.1.2 > event.beforeLower.1.2) && failureOK)

/-- info: Except.ok true -/
#guard_msgs in
#eval publicFreshProbe

end Solidity.Examples.Lowering.Sim.AssociationV2.Provenance

import Solidity.Correctness.Lowering.Sim.Match.AssociationV2.Recursive

/-! Concrete assembly for the same-declaration recursive candidate.
The recursive call remains in an unreachable modifier tail. These declarations
derive the actual public caller, checked frame, complete provenance and concrete
Source association/coverage under the existing kernel-totality obligation.
-/
namespace Solidity.Correctness.Lowering.Sim.AssociationV2.Recursive.CallerCoverage

open Solidity.ElabCallTrace Candidate

/-- The actual contract-side recursive selection keeps exactly this declaration. -/
theorem selected_functions :
    modifiedC.funs.take ((modifiedC.funs.findIdx? (·.1 == "f")).getD 0) ++
      (modifiedC.funs.drop ((modifiedC.funs.findIdx? (·.1 == "f")).getD 0)).filter
        (fun entry => (recPartnersC modifiedC "f").contains entry.1) = modifiedC.funs := by
  have hr : (reachableC modifiedC "f").contains "f" = true := classified
  have hp : (recPartnersC modifiedC "f").contains "f" = true :=
    List.contains_iff_mem.mpr (List.mem_filter.mpr ⟨List.contains_iff_mem.mp hr, hr⟩)
  simp only [show modifiedC.funs.findIdx? (·.1 == "f") = some 0 from rfl,
    Option.getD_some, List.take_zero, List.drop_zero, List.nil_append]
  change List.filter (fun entry => (recPartnersC modifiedC "f").contains entry.1)
    [("f", modifiedDeclaration)] = [("f", modifiedDeclaration)]
  simp only [List.filter_cons, hp, List.filter_nil, ↓reduceIte]

variable [FreshNames]

/-- The candidate maker's input, retaining its dependent frame and placement names. -/
def input (F : Ctx) (names : List Var) (sc : ElabScope) (counter depth : Nat)
    (below : Unit → Prog modifiedC F F) : RecursiveFrameInput modifiedC F :=
  { alias := "f", params := [], rets := [], raw := [], outer := sc,
    funs := modifiedC.funs, selfFrame := false, locals := [], start := counter,
    afterLowerCounter := counter, placementNames := names, depth, below }

/-- The concrete fresh maker after empty lowering, with supplied lowering snapshots. -/
def maker (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    Occurrence.Maker modifiedC := fun F names => do
  let outer ← read
  (fun checked => (checked.1, some checked.2)) <$>
    checkFirstFrameEvent (elabRec modifiedC ()).elabStmtsP
      (input F names outer st.2) modifiedDeclaration 0 0 [] sc (st, memo) (st, memo)

/-- The event contains the actual empty child output, including its cleared memo. -/
def event (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    FirstFrameEvent modifiedC :=
  FirstFrameEvent.ofFrame modifiedDeclaration 0 0 [] sc (st, memo) (st, memo)
    (input [] [] sc st.2 (recDepth - 1) (fun _ => Prog.recBase))
    ⟨[], ([], st.2), {}, ⟨[], Prog.nil⟩⟩

/-- The assembled statement keeps precisely the checked maker's recursive thunk. -/
def call (Γ : NCtx) (sc : ElabScope) (st : ECtx × Nat) : SStmt modifiedC :=
  .of Γ (.callRec "f" recDepth Args.nil CallRet.none
    (recursiveFrameThunk (elabRec modifiedC ()).elabStmtsP (input [] [] sc st.2)))

/-- Preparation and eager checking derive assembly success with a present event;
no preparation, callback-success or event-presence premise is assumed. The outer
locals, counter and memo survive, while the child's memo is empty. This local
assembly theorem does not assert that the public caller reaches the maker. -/
theorem assembled (hk : Solidity.Goals.elabKernelTotal) (Γ : NCtx)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    assembleCallTrace "f" [] Γ Args.nil .none none [] [] []
      (some (recDepth, maker sc st memo)) sc st memo =
        .ok (((call Γ sc st, some (event sc st memo)), st), memo) := by
  rw [Occurrence.assemble_run]
  rw [show Occurrence.prepare (C := modifiedC) "f" Γ .none none [] [] [] sc st memo =
    .ok ((⟨[], Γ.ctx, .none, []⟩, st), memo) from rfl]
  unfold Occurrence.dispatch maker checkFirstFrameEvent
  simp only [Functor.map_map, map_bind]
  dsimp only [Bind.bind, ReaderT.bind, StateT.bind, ReaderT.read, MonadReader.read,
    readThe, MonadReaderOf.read, Pure.pure, ReaderT.pure, StateT.pure, Functor.map,
    StateT.map, Except.bind, Except.pure, CallRet.names, Args.names, List.nil_append]
  rw [show input [] [] sc st.2 =
    emptyChildInput modifiedC "f" sc modifiedC.funs false st.2 st.2 from rfl,
    empty_child_checked hk]
  rfl

/-- Apply the existing occurrence theorem to the derived assembly run. This
retains the actual callback output, placement, returned counter, event and thunk;
none of those successes is an additional premise. -/
theorem checked_assembly (hk : Solidity.Goals.elabKernelTotal) (Γ : NCtx)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    ∃ output : RecursiveFrameOutput modifiedC [],
      runRecursiveFrame (elabRec modifiedC ()).elabStmtsP
        (input [] [] sc st.2 (recDepth - 1) (fun _ => Prog.recBase)) = .ok output ∧
      (elabRec modifiedC ()).elabStmtsP []
        (input [] [] sc st.2 (recDepth - 1) (fun _ => Prog.recBase)).scope
        ([], st.2) {} = .ok ((output.elaborated, output.afterLocals), output.afterMemo) ∧
      SProg.chain [] [] output.elaborated = .ok output.placed ∧
      st = (st.1, output.afterLocals.2) ∧ memo = memo ∧
      some (event sc st memo) = some (FirstFrameEvent.ofFrame modifiedDeclaration 0 0 []
        sc (st, memo) (st, memo)
        (input [] [] sc st.2 (recDepth - 1) (fun _ => Prog.recBase)) output) ∧
      SStmt.of Γ (.callRec "f" recDepth Args.nil CallRet.none
        (recursiveFrameThunk (elabRec modifiedC ()).elabStmtsP (input [] [] sc st.2))) =
          call Γ sc st := by
  let mk : Occurrence.Maker modifiedC := fun F names =>
    (fun checked => (checked.1, some checked.2)) <$>
      checkFirstFrameEvent (elabRec modifiedC ()).elabStmtsP
        (input F names sc st.2) modifiedDeclaration 0 0 [] sc (st, memo) (st, memo)
  have ha := assembled hk Γ sc st memo
  change assembleCallTrace "f" [] Γ Args.nil .none none [] [] []
    (some (recDepth, mk)) sc st memo = _ at ha
  exact Occurrence.checked_occurrence "f" [] Γ Args.nil .none none [] [] []
    ⟨[], Γ.ctx, .none, []⟩ recDepth mk (elabRec modifiedC ()).elabStmtsP
    (input [] [] sc st.2) modifiedDeclaration 0 0 [] sc (st, memo) (st, memo)
    sc st st st memo memo memo (call Γ sc st) (some (event sc st memo))
    rfl rfl rfl ha

open Solidity.Goals.Shrink.Lowering
open Solidity.Lowering.V07 (ContextMap)

/-- The selected caller scope used by the concrete recursive coverage candidate. -/
def callerScope : ElabScope := { funs := modifiedC.funs }

/-- The canonical eagerly checked frame, over the existing recursion base. -/
def firstFrame : RecFrame :=
  { name := "f", params := [], rets := [], depth := recDepth - 1,
    below := ⟨modifiedC, [], fun _ => Prog.recBase⟩ }

/-- The empty checked child's output, distinct from the caller's callRec statement.
Its elaboration state clears the memo while its lowering snapshot retains it. -/
def child (counter : Nat) (memo : CallMemo) : Emitted :=
  { C := modifiedC, Γ := [], output :=
    { raw := [], afterLower := ⟨([], counter), memo⟩,
      elabScope := (input [] [] callerScope counter (recDepth - 1)
        (fun _ => Prog.recBase)).scope,
      beforeElab := ⟨([], counter), {}⟩, afterElab := ⟨([], counter), {}⟩,
      elaborated := [], names := [], program := ⟨[], .nil⟩ } }

/-- The emitted child retains every field of the concrete checked event. -/
theorem child_event (counter : Nat) (memo : CallMemo) :
    let ev := event callerScope ([], counter) memo
    (child counter memo).output =
      { raw := ev.loweredRaw, afterLower := ⟨ev.afterLower.1, ev.afterLower.2⟩,
        elabScope := ev.frameInput.scope,
        beforeElab := ⟨(ev.frameInput.locals, ev.frameInput.afterLowerCounter), {}⟩,
        afterElab := ⟨ev.frameOutput.afterLocals, ev.frameOutput.afterMemo⟩,
        elaborated := ev.frameOutput.elaborated, names := ev.frameInput.placementNames,
        program := ev.frameOutput.placed } := rfl

/-- The child's actual public empty-body elaboration and placement succeed. -/
theorem child_receipt (counter : Nat) (memo : CallMemo) :
    Solidity.Correctness.Lowering.Checker.ElaborationReceipt
      (child counter memo).output := by
  constructor
  · change elabStmtsP modifiedC [] _ ([], counter) {} = .ok (([], ([], counter)), {})
    rw [elabStmtsP_nil]
    rfl
  · rfl

omit [FreshNames] in
/-- Actual Source binding constructs the concrete association and accepted child.
The returned input/site equations retain the obligations needed for Production
and RecursiveOrigin; neither obligation is assumed. -/
theorem associated_child (counter : Nat) (memo : CallMemo) :
    ∃ (b : Body) (m : ContextMap b.ctx (child counter memo).Γ),
      b.site = .recursive modifiedDeclaration [] false false [] modifiedC.funs counter
        callerScope firstFrame ∧
      b.input.raw = modifiedDeclaration.body ∧
      b.input.returnSlots = some (returnSlots modifiedDeclaration []) ∧
      b.input.scope = callerScope ∧ b.input.before = ⟨([], counter), memo⟩ ∧
      AssocV2 b (child counter memo) m ∧ CalleeAt b (child counter memo) "f" ∧
      Accepted (child counter memo) ∧ Threaded b (child counter memo) := by
  obtain ⟨s, b, hs, hsite, hraw, hslots, hscope, hbefore, hctx, reads⟩ :=
    bound_body_exists [] false false [] modifiedC.funs counter callerScope callerScope
      ⟨([], counter), memo⟩ firstFrame
  have alignment : ∃ m : ContextMap b.ctx [], Aligned m := by
    rw [hctx]
    exact ⟨ContextMap.empty, Aligned.nil⟩
  obtain ⟨m, aligned⟩ := alignment
  have hi : modifiedC.funs[0]? = some ("f", modifiedDeclaration) := rfl
  obtain ⟨unit, hunit, hres, hdecl, hmember, hbind⟩ :=
    Total.Version.CalleeBinding.fromFunctions_bound hs hi
  obtain ⟨_, _, _, hframe, hprogram, hbody⟩ :=
    Total.Version.CalleeBinding.fromResolution_bound hbind
  obtain ⟨source, visibility, rawBody, hsource, hvis, hspell,
      hframeBody, hnames, hrnames, hps, hrs, hvalue, hmodifier⟩ :=
    Total.Version.CalleeBinding.fromFunctions_frame hs hi
  let site : BindingSite :=
    ⟨Total.Decode.tablesS, [], { pipeline := .legacy }, "C", modifierParts, 0⟩
  let c : Total.CalleeRequest :=
    ⟨modifiedDeclaration, [], false, false, [], modifiedC.funs, counter⟩
  have bound : Total.Version.CalleeBinding.AliasBound site (request b (child counter memo))
      c s "f" := by
    refine
      { callee := ?_, ordinaryEntry := rfl, entry := ⟨"f", rfl⟩,
        spelledBody := ?_, member := hmember, frame := hframe, programBody := hprogram,
        resolvedBody := hbody, paramNames := hnames, returnNames := hrnames,
        first := rfl, firstEntry := rfl }
    · simp only [request, hsite, siteCallee]
      rfl
    · change Total.Decode.Tables.WithExpr.items Total.Decode.tablesS
        (Total.Decode.Calls.expr Total.Decode.tablesS []) .body modifiedDeclaration.body =
          some s.frame.body
      rw [hframeBody]
      exact hspell
  have typed : StorageTyped b.E (child counter memo).C := by
    intro x T mem
    cases mem
  have callee : CalleeAt b (child counter memo) "f" :=
    ⟨site, c, s, hs, bound, hraw, reads, typed⟩
  have assoc : AssocV2 b (child counter memo) m := by
    refine ⟨?_, ?_, aligned, Or.inr ⟨"f", callee⟩⟩
    · simp only [request, hsite, siteCallee, Total.Request.context]
      rfl
    · simp only [request, hsite, siteCallee, Total.Request.context]
      rfl
  refine ⟨b, m, hsite, hraw, hslots, hscope, hbefore, assoc, callee, .nil, ?_⟩
  simp only [Threaded, hsite]
  exact ⟨rfl, rfl, rfl⟩

/-- The concrete fresh core returns the recursive call and its checked event. -/
theorem core_run (hk : Solidity.Goals.elabKernelTotal) (counter : Nat) (memo : CallMemo) :
    elabCallRetCoreTraceV2 modifiedC (elabRec modifiedC ()) "f" [] none
      256 false false false false callerScope ([], counter) memo =
      .ok (((([call [] callerScope ([], counter)], none, []),
        some (event callerScope ([], counter) memo)), ([], counter)), memo) := by
  rw [elabCallRetCoreTraceV2_integration_eq]
  simp only [Bind.bind, ReaderT.bind, StateT.bind, ReaderT.read, MonadReader.read,
    readThe, MonadReaderOf.read, Pure.pure, ReaderT.pure, StateT.pure,
    Except.bind, Except.pure]
  simp only [show ("f" == callValueName) = false from rfl,
    show (modifiedC.funs.all (·.1 != "f")) = false from rfl,
    Bool.not_false, Bool.true_and, Bool.false_eq_true,
    ite_false, ite_true, pure_bind]
  dsimp only [ReaderT.bind, ReaderT.pure, StateT.bind, StateT.pure, Except.bind,
    Except.pure, callerScope]
  simp only [classified, Bool.or_true, Bool.true_and, Bool.not_false,
    Bool.false_eq_true, ite_false, ite_true, pure_bind]
  simp only [show (modifiedC.funs.all (·.1 != "f")) = false from rfl,
    Bool.false_eq_true, ite_false, selected_functions,
    show modifiedC.funs.findIdx? (·.1 == "f") = some 0 from rfl,
    show modifiedC.funs[0]? = some ("f", modifiedDeclaration) from rfl,
    Option.map_some, Option.getD_some]
  dsimp only [Bind.bind, Pure.pure, ReaderT.bind, ReaderT.pure, StateT.bind, StateT.pure,
    Except.bind, Except.pure]
  simp only [show modifiedDeclaration.calldataParams = [] from rfl,
    show modifiedDeclaration.body = [] from rfl, calldataCheck_empty_body,
    show modifiedDeclaration.params = [] from rfl,
    show modifiedDeclaration.rets = [] from rfl,
    ElabM.lift, StateT.lift, Bind.bind, Pure.pure, ReaderT.bind, ReaderT.pure,
    StateT.bind, StateT.pure, Except.bind, Except.pure]
  have hs : modifiedC.funs.take 0 ++ (modifiedC.funs.drop 0).filter
      (fun entry => (recPartnersC modifiedC "f").contains entry.1) = modifiedC.funs := by
    simpa only [show modifiedC.funs.findIdx? (·.1 == "f") = some 0 from rfl,
      Option.getD_some] using selected_functions
  rw [hs]
  change (observeCallLowering (calleeBody modifiedC modifiedDeclaration [] false false [])
    callerScope ([], counter) memo).bind _ = _
  rw [candidate_observed]
  dsimp only [Except.bind, Bind.bind, Pure.pure, ReaderT.bind, ReaderT.pure,
    StateT.bind, StateT.pure, MonadState.get, MonadStateOf.get,
    getThe, liftM, MonadLift.monadLift, MonadLiftT.monadLift, StateT.get, ECtx.toNCtx, NCtx.wkTo, NCtx.thinInto, NCtx.names, NCtx.ctx,
    List.map, Args.wk, ElabM.lift, StateT.lift, Except.pure]
  have ha := assembled hk [] callerScope ([], counter) memo
  unfold maker input at ha
  simp only [Bind.bind, ReaderT.bind, StateT.bind, ReaderT.read, MonadReader.read,
    readThe, MonadReaderOf.read, Pure.pure, ReaderT.pure, StateT.pure, Except.bind,
    Except.pure, Bool.false_or, List.nil_append, callerScope] at ha ⊢
  rw [ha]
  rfl
/-- The wrapper preserves the concrete fresh run, including the entire memo. -/
theorem traced_run (hk : Solidity.Goals.elabKernelTotal) (counter : Nat) (memo : CallMemo) :
    elabCallRetWithTraceV2 modifiedC (elabRec modifiedC ()) "f" [] none
      256 false false false false callerScope ([], counter) memo =
      .ok (((([call [] callerScope ([], counter)], none, []),
        some (event callerScope ([], counter) memo)), ([], counter)), memo) := by
  rw [elabCallRetWithTraceV2_integration_eq]
  simp only [classified, Bool.not_true, Bool.and_false, Bool.false_and]
  change (elabCallRetCoreTraceV2 modifiedC (elabRec modifiedC ()) "f" [] none
    256 false false false false callerScope ([], counter) memo).bind _ = _
  rw [core_run hk]
  rfl

/-- Actual public success at the same scope and complete input snapshot. -/
theorem public_run (hk : Solidity.Goals.elabKernelTotal) (counter : Nat) (memo : CallMemo) :
    elabCallRet modifiedC "f" [] none 256 false false false false
      callerScope ([], counter) memo =
      .ok ((([call [] callerScope ([], counter)], none, []), ([], counter)), memo) :=
  (public_success_iff_trace hk modifiedC "f" [] none 256 false false false false
    callerScope ([], counter) ([], counter) memo memo _).mpr ⟨_, traced_run hk counter memo⟩
/-- The actual returned call carries checked-thunk, lowering and header provenance. -/
theorem caller_provenance (hk : Solidity.Goals.elabKernelTotal) (counter : Nat) (memo : CallMemo) :
    let ev := event callerScope ([], counter) memo
    Provenance.ReturnedFrame callerScope (elabRec modifiedC ()).elabStmtsP "f"
      ([call [] callerScope ([], counter)], none, []) ev ∧
    (ev.loweringScope = callerScope ∧ ev.frameInput.outer = ev.loweringScope ∧
      ev.frameInput.afterLowerCounter = ev.afterLower.1.2 ∧
      calleeBody modifiedC ev.declaration ev.«renaming» false (false || callerScope.selfFrame)
        ev.calleeLocals ev.loweringScope ev.beforeLower.1 ev.beforeLower.2 =
          .ok ((ev.loweredRaw, ev.afterLower.1), ev.afterLower.2)) ∧
    (false = false ∧ callerScope.recs.find? (·.name == "f") = none ∧
      isRecursiveC modifiedC "f" = true ∧ ev.alias = "f" ∧
      callerScope.funs.findIdx? (·.1 == "f") = some ev.callerIndex ∧
      (callerScope.funs[ev.callerIndex]?.map Prod.snd) = some ev.declaration ∧
      ev.contractIndex = (modifiedC.funs.findIdx? (·.1 == "f")).getD 0) := by
  have run := traced_run hk counter memo
  exact ⟨Provenance.wrapper_event_occurrence _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ run,
    Provenance.wrapper_event_input_links _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ run,
    Provenance.wrapper_event_header_provenance _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ run⟩

omit [FreshNames] in
/-- The concrete recursive conjunct includes actual production and its same-input caller. -/
theorem recursiveCoverage (hk : Solidity.Goals.elabKernelTotal) (counter : Nat) (memo : CallMemo) :
    letI : FreshNames := productionNames
    ∃ (b : Body) (m : ContextMap b.ctx (child counter memo).Γ),
      AssocV2 b (child counter memo) m ∧ CalleeAt b (child counter memo) "f" ∧
      Production b (child counter memo) ∧ Accepted (child counter memo) ∧
      RecursiveOrigin b (child counter memo) "f" := by
  letI : FreshNames := productionNames
  obtain ⟨b, m, hsite, hraw, hslots, hscope, hbefore, assoc, callee, accepted, threaded⟩ :=
    associated_child counter memo
  have lowered : Lowered b (child counter memo) := by
    simp only [Lowered, hsite]
    refine ⟨hraw, hslots, ?_⟩
    rw [hscope, hbefore]
    change calleeBody modifiedC modifiedDeclaration [] false false []
      callerScope ([], counter) memo = _
    rw [candidate_lowered]
    rfl
  refine ⟨b, m, assoc, callee, ⟨lowered, child_receipt counter memo, threaded⟩, accepted, ?_⟩
  simp only [RecursiveOrigin, hscope, hbefore]
  refine ⟨modifiedDeclaration, 0, rfl, rfl, rfl, rfl, classified, rfl, rfl, rfl, ?_,
    ⟨([], counter), memo⟩, _, public_run hk counter memo⟩
  simpa only [child, selected_functions] using hsite

omit [FreshNames] in
/-- Both coverage conjuncts, under the exact existing kernel-totality obligation.
This does not prove universal TotalV2 or final P3 acceptance. -/
theorem coverage (hk : Solidity.Goals.elabKernelTotal) : Coverage := by
  letI : FreshNames := productionNames
  obtain ⟨b, m, assoc, callee, production, accepted, origin⟩ := recursiveCoverage hk 0 {}
  exact ⟨ordinaryCoverage, b, child 0 {}, m, "f", assoc, callee, production, accepted, origin⟩

end Solidity.Correctness.Lowering.Sim.AssociationV2.Recursive.CallerCoverage

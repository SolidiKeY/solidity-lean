import Solidity.Goals.StmtTraceExistence
import Solidity.Tools.GoalPins
import Solidity.Correctness.Panic.Dispatch
import Solidity.Correctness.Lowering.Total.FunctionTypeParserLaws.Strings

namespace Solidity.Examples.ElabTotal.StmtTraceExistence
open Semantics ElabV2 ElabAgree ElabAgree.StmtTraceExistence

private def contract : Contract :=
  { vars := [], funs := [("receive", { params := [], body := [] })] }
private def scope : ElabScope := { funs := contract.funs }
private def boolState : ECtx := [("ok", .val .bool)]
private def statement : RawStmt :=
  .send none (.name "ok") (.num 0) (.num 0) true
private def refusing : DecodeKnot contract := fun _ _ _ _ => .error "bottom"
private def entered : DecodeKnot contract
  | .callRet .. => fun _ st memo =>
      .ok ((([.of st.1.toNCtx (.call "receive" .nil .none .nil)], none, []), st), memo)
  | _ => fun _ _ _ => .error "entered"
private def producer (k : DecodeKnot contract) := knotF contract k (.stmt statement)

private theorem lift_ok {α : Type} (a : α) :
    ElabM.lift (pure a) = (pure a : ElabM α) := rfl
private theorem liftM_ok {α : Type} (a : α) :
    (liftM (pure a : Except String α) : ElabM α) = pure a := rfl
private theorem lift_ok_explicit {α : Type} (a : α) :
    ElabM.lift (.ok a) = (pure a : ElabM α) := rfl
attribute [local simp] lift_ok liftM_ok lift_ok_explicit

private theorem prepared (k : DecodeKnot contract) :
    (callBodyRec contract k).hoistStmt statement = pure ([], statement) := by
  rw [StmtConditional.statementPrepare_eq]
  simp only [statement, hoistStmtWith]
  change (do
    let (P, r) ← hoistWithCallbacks contract (fun e => k (.hoist e))
      (fun s => k (.stmt s))
      (fun f args res w t c rn sf => k (.callRet f args res w t c rn sf)) (.num 0)
    let (Pc, r) ← captureBefore contract r [.num 0]
    let (Q, a) ← hoistWithCallbacks contract (fun e => k (.hoist e))
      (fun s => k (.stmt s))
      (fun f args res w t c rn sf => k (.callRet f args res w t c rn sf)) (.num 0)
    pure (P ++ Pc ++ Q, RawStmt.send none (.name "ok") r a true)) = _
  rw [hoistWithCallbacks_num]
  simp [captureBefore, hasNarrow, checkedNarrow?, RawExpr.any, RawExpr.hasIncDec]
  funext sc st memo
  rfl

private theorem preprocess (rc : ElabRec contract)
    (hh : rc.hoistStmt statement = pure ([], statement)) :
    elabStmtPWith contract rc statement scope (boolState, 0) {} =
      rc.elabStmt1 statement scope (boolState, 0) {} := by
  simp only [statement] at hh
  simp [elabStmtPWith, statement, RawStmt.mapExprsM, orderNamed_leaves,
    fnPure_other, bytesStmt, bytesPure_other, narrowPure_other, hh,
    RawStmt.exprs, narrowWholeUse?_other, narrowWholeUse?, narrowWhole, placeShape]
  rfl

private theorem producer_eq (k : DecodeKnot contract) :
    producer k scope (boolState, 0) {} =
      (callBodyRec contract k).elabStmt1 statement scope (boolState, 0) {} := by
  exact preprocess _ (prepared k)

private theorem check_zero (Γ : NCtx) :
    check contract Γ .uint (.num 0) = .ok (.simple (.lit 0 (by decide))) := by
  rw [check]
  rfl
private theorem synth_ok : synth contract boolState.toNCtx (.name "ok") =
    .ok (.val .bool (.simple (.local .here))) := by
  rw [synth]
  rfl

private def finalSend (rc : ElabRec contract) (T : Option RawTy) (x e a : RawExpr)
    (g : Bool) : ElabM (SProg contract) := do
  let Γ ← nctx
  let r ← checkIn contract Γ .uint e
  let v ← checkIn contract Γ .uint a
  match T, x with
  | some T, .name n =>
    let (.prim .bool, w) ← ElabM.lift (elabDeclTy contract T)
      | throw s!"{n}: `send` returns a bool"
    declare contract n (.val .bool w)
    let ⟨Γ', th, ix⟩ ← afterCapture Γ (Var.ofName n) (.val .bool)
    if g then
      return [.of Γ (.declLocal .bool (Var.ofName n) none)] ++
        (← rc.elabValueCall Γ' ix (.name n) e a)
    pure [.of Γ (.declLocal .bool (Var.ofName n) none), .of Γ' (.send ix (r.wk th) (v.wk th) g)]
  | some _, _ => throw "`T x = r.send(a);` declares a name"
  | none, x =>
    match ← ElabM.lift (synth contract Γ x) with
    | .val .bool (.simple (.local y)) =>
      if g then rc.elabValueCall Γ y x e a else pure [.of Γ (.send y r v g)]
    | _ => throw s!"{x.toStr}: a send's result goes to a bool local"

set_option smartUnfolding false in
private theorem final_send_eq (rc : ElabRec contract) (T : Option RawTy)
    (x e a : RawExpr) (g : Bool) :
    elabStmt1With contract rc (.send T x e a g) = finalSend rc T x e a g := by
  dsimp only [elabStmt1With, finalSend]
  rfl

set_option smartUnfolding false in
private theorem final_step (rc : ElabRec contract) :
    elabStmt1With contract rc statement scope (boolState, 0) {} =
      rc.elabValueCall boolState.toNCtx .here (.name "ok") (.num 0) (.num 0)
        scope (boolState, 0) {} := by
  simp only [statement, final_send_eq, finalSend, checkIn, check_zero, lift_ok_explicit, pure_bind, if_true]
  dsimp only [nctx]
  change (do
    match ← ElabM.lift (synth contract boolState.toNCtx (.name "ok")) with
    | .val .bool (.simple (.local y)) =>
      rc.elabValueCall boolState.toNCtx y (.name "ok") (.num 0) (.num 0)
    | _ => throw s!"{(RawExpr.name "ok").toStr}: a send's result goes to a bool local")
      scope (boolState, 0) {} = _
  rw [synth_ok]
  rfl

private def producers (k : DecodeKnot contract) : PanicProducerRec contract :=
  panicProducerWithCallbacks contract (fun s => k (.stmt s))
    (fun f args res w t c rn sf => k (.callRet f args res w t c rn sf))
private theorem valueCall_eq (k : DecodeKnot contract) :
    (callBodyRec contract k).elabValueCall = elabValueCallWith contract (producers k) := rfl

/-- The production statement catches a refused receive callback and succeeds. -/
private theorem refusing_result : ∃ out, producer refusing scope (boolState, 0) {} = .ok out := by
  rw [producer_eq, StmtConditional.statementFinal_eq, final_step]
  simp only [valueCall_eq, elabValueCallWith, simpleOf, checkIn, check_zero, pure_bind]
  exact ⟨_, rfl⟩
/-- Entering the receive body reaches the later statement callback. -/
private theorem entered_result : producer entered scope (boolState, 0) {} = .error "entered" := by
  rw [producer_eq, StmtConditional.statementFinal_eq, final_step]
  simp only [valueCall_eq, elabValueCallWith, simpleOf, checkIn, check_zero, pure_bind]
  rfl
/-- Cutting every callback selects the successful caught-refusal fallback. -/
private theorem cut_result : ∃ out,
    producer (cut (fun _ _ => (0 : Nat)) 0 entered) scope (boolState, 0) {} = .ok out := by
  rw [producer_eq, StmtConditional.statementFinal_eq, final_step]
  simp only [valueCall_eq, elabValueCallWith, simpleOf, checkIn, check_zero, pure_bind]
  exact ⟨_, rfl⟩

/-- A V1 trace must preserve every successful run of an everywhere-refusing
replacement. Caught failures in the production computation can violate this. -/
private theorem trace_bottom_success {C : Contract} {k b : DecodeKnot C}
    {β : Type} {F : DecodeKnot C → ElabM β} {sc st memo sites}
    (tr : DecodeTrace C k F sc st memo sites)
    (bad : ∀ i scope state store, b i scope state store = .error "bottom") :
    ∀ out, F b sc st memo = .ok out → F k sc st memo = .ok out := by
  induction tr with
  | constant => intro out h; exact h
  | call i sc st memo =>
      intro out h
      have contra := (bad i sc st memo).symm.trans h
      cases contra
  | @bindError β γ F G sc st memo es err prior failed ih =>
      intro out h
      change (do let ((v, next), nextMemo) ← F b sc st memo
                 G b v sc next nextMemo) = .ok out at h
      cases hb : F b sc st memo with
      | error e =>
          simp only [hb, bind, Except.bind] at h
          cases h
      | ok r =>
          have hk := ih r hb
          rw [failed] at hk
          cases hk
  | @bindOk β γ F G sc st memo es v next nextMemo fs prior returned suffix ihP ihS =>
      intro out h
      change (do let ((v, next), nextMemo) ← F b sc st memo
                 G b v sc next nextMemo) = .ok out at h
      cases hb : F b sc st memo with
      | error e =>
          simp only [hb, bind, Except.bind] at h
          cases h
      | ok r =>
          have hk := ihP r hb
          have he : ((v, next), nextMemo) = r := Except.ok.inj (returned.symm.trans hk)
          subst r
          have hs : G b v sc next nextMemo = .ok out := by
            simpa only [hb, bind, Except.bind] using h
          have final := ihS out hs
          change (do let ((v, next), nextMemo) ← F k sc st memo
                     G k v sc next nextMemo) = .ok out
          simpa only [returned, bind, Except.bind] using final
  | reader f inner ih => exact ih

/-- No frozen V1 trace describes this complete production statement run. -/
private theorem no_v1_trace :
    ¬ ∃ sites, DecodeTrace contract entered producer scope (boolState, 0) {} sites := by
  rintro ⟨sites, traced⟩
  obtain ⟨out, returned⟩ := refusing_result
  have same := trace_bottom_success (b := refusing) traced (by intros; rfl) out returned
  rw [entered_result] at same
  cases same

/-- The original reached-decrease premise is vacuous for the full root,
while cutting at zero changes its refusal to a success. -/
theorem original_headline_counterexample :
    (∀ site, DecodeReached entered producer scope (boolState, 0) {} site →
      (0 : Nat) < 0) ∧
    producer entered scope (boolState, 0) {} ≠
      producer (cut (fun _ _ => (0 : Nat)) 0 entered) scope (boolState, 0) {} := by
  constructor
  · rintro site ⟨sites, traced, _⟩
    exact False.elim (no_v1_trace ⟨sites, traced⟩)
  · intro equal
    obtain ⟨out, returned⟩ := cut_result
    rw [entered_result, returned] at equal
    cases equal

/-- The frozen headline cannot be proved by discharging only its two trace
premises: V1 reachability misses an actual caught callback at the full root. -/
theorem original_headline_false : ¬ Solidity.Goals.hoistElabStmtTraceExists := by
  intro headline
  exact original_headline_counterexample.2
    (headline contract (fun _ _ => (0 : Nat)) 0 entered statement scope (boolState, 0) {}
      original_headline_counterexample.1)

/-- The selected V2 cut consumer rules out joint strict decrease for every
possible production witness of this root, despite the old premise holding. -/
theorem selected_rank_impossible :
    ¬ ∃ sites, DecodeTraceV2 contract entered producer scope (boolState, 0) {} sites ∧
      ∀ site ∈ sites, (0 : Nat) < 0 := by
  intro selected
  exact original_headline_counterexample.2
    (knotF_stmt_cut_intermediate_v2 contract (fun _ _ => (0 : Nat)) 0 entered statement
      scope (boolState, 0) {} selected)

/-- Actual ordered V2 trace existence still holds for the refuting root. -/
example : ∃ sites, DecodeTraceV2 contract entered producer scope (boolState, 0) {} sites :=
  knotF_stmt_trace_exists_v2 contract entered statement scope (boolState, 0) {}

#print axioms selected_rank_impossible

#print axioms original_headline_counterexample
#print axioms original_headline_false

/-- The replacement supplies a nonempty certificate for the refuting send root.
The same selected sites admit bound one; bound zero remains impossible above. -/
theorem selected_send_control :
    ∃ sites, DecodeTraceV2 contract entered producer scope (boolState, 0) {} sites ∧
      sites ≠ [] ∧ (∀ site ∈ sites, (0 : Nat) < 1) ∧
      producer entered scope (boolState, 0) {} =
        producer (cut (fun _ _ => (0 : Nat)) 1 entered) scope (boolState, 0) {} := by
  obtain ⟨sites, traced, transport⟩ :=
    knotF_stmt_selected_trace_cut_v2 contract entered statement scope (boolState, 0) {}
  have nonempty : sites ≠ [] := by
    intro empty
    exact selected_rank_impossible ⟨sites, traced, by simp [empty]⟩
  have ranked : ∀ site ∈ sites, (0 : Nat) < 1 := by intros; decide
  exact ⟨sites, traced, nonempty, ranked, transport (fun _ _ => (0 : Nat)) 1 ranked⟩

example : Solidity.Goals.hoistElabStmtSelectedTraceCutV2 := knotF_stmt_selected_trace_cut_v2

/--
info: proved Solidity.Goals.hoistElabStmtSelectedTraceCutV2 ← Solidity.ElabAgree.StmtTraceExistence.knotF_stmt_selected_trace_cut_v2 plan w1t-stmt-trace-existence
-/
#guard_msgs in
#roadmap_goal Solidity.Goals.hoistElabStmtSelectedTraceCutV2

-- H7938 adopts this exact conditional V2 consumer. Check its fixed statement
-- digest without adding a row to the separately owned global pin registry.
open Lean Elab Command in
run_cmd do
  let expected : List Nat := [229, 105, 87, 97, 190, 249, 237, 220,
    91, 86, 111, 146, 103, 79, 73, 2, 230, 218, 21, 19, 147, 114, 91, 129,
    87, 10, 100, 174, 100, 109, 9, 7]
  let snapshot := fun (env : Environment) =>
    (Solidity.GoalPins.pinExt.getState env).map (fun p => (p.goal, p.decision, p.digest))
  let before := snapshot (← getEnv)
  withoutModifyingEnv do
    let row := "#goal_pin Solidity.Goals.hoistElabStmtSelectedTraceCutV2 \"H7938\" gp_bytes " ++
      String.intercalate " " (expected.map toString) ++ " end gp_fuel 96"
    elabCommand (← ofExcept <| Parser.runParserCategory (← getEnv) `command row)
    let after := snapshot (← getEnv)
    unless after == before.push
        (`Solidity.Goals.hoistElabStmtSelectedTraceCutV2, "H7938", expected) do
      throwError "selected statement pin did not register the exact reviewed row"
  unless snapshot (← getEnv) == before do
    throwError "selected statement pin escaped its temporary environment"

#print axioms selected_send_control

namespace CrossPart

private def root : RawStmt := .ite (.call "condition" []) [.revert] [.brk]
private def seed : CallMemo := { starts := [("seed", 4)] }
private def preparedMemo : CallMemo := { starts := [("prepare", 1), ("seed", 4)] }
private def thenMemo : CallMemo := { starts := [("then", 2), ("prepare", 1), ("seed", 4)] }
private def returnedMemo : CallMemo :=
  { starts := [("else", 3), ("then", 2), ("prepare", 1), ("seed", 4)] }

private def probe (refuse : Bool) : DecodeKnot contract
  | .hoist (.call "condition" []) => do
    unless (← read).top do throw "preparation reader"
    unless (← get).2 == 3 && (← getThe CallMemo).starts == seed.starts do
      throw "preparation snapshot"
    if refuse then throw "preparation refused"
    modify fun (Γ, _) => (Γ, 10)
    set preparedMemo
    pure ([], .name "ok")
  | .stmt .revert => do
    unless !(← read).top do throw "then reader"
    unless (← get).2 == 10 && (← getThe CallMemo).starts == preparedMemo.starts do
      throw "then snapshot"
    modify fun (Γ, _) => (Γ, 12)
    set thenMemo
    pure []
  | .stmt .brk => do
    unless !(← read).top do throw "else reader"
    unless (← get).2 == 12 && (← getThe CallMemo).starts == thenMemo.starts do
      throw "else snapshot"
    modify fun (Γ, _) => (Γ, 24)
    set returnedMemo
    pure []
  | _ => throw "unexpected cross-part callback"

private theorem order_condition (fs : List (Name × FunDecl)) :
    RawExpr.orderNamed fs (.call "condition" []) = pure (.call "condition" []) := by
  unfold RawExpr.orderNamed RawExpr.mapM
  cases h : RawExpr.mapMSlack + _ with
  | zero => simp [RawExpr.mapMSlack] at h
  | succ fuel => simp [RawExpr.mapMFuel, ModOp.ofName?]

private theorem bytes_condition (Γ : ECtx) :
    bytesPure contract Γ (.call "condition" []) = pure (.call "condition" []) := by
  rw [bytesPure_call _ _ _ _ (by decide)]
  have hp : "condition".startsWith "#bytesPrefix" = false :=
    Correctness.Lowering.Total.FunctionTypeParserLaws.Str.startsWith_mk _ _
  have hb : "condition".startsWith "bytes" = false :=
    Correctness.Lowering.Total.FunctionTypeParserLaws.Str.startsWith_mk _ _
  simp [contract, lookupBy, bytesTy?, dynBytesTy, encodeBuiltin, hp, hb]

private theorem prepare_root (k : DecodeKnot contract) :
    (callBodyRec contract k).hoistStmt root = (do
      let (P, e) ← k (.hoist (.call "condition" []))
      pure (P, RawStmt.ite e [.revert] [.brk])) := by
  have hc : (callBodyRec contract k).hoist (.call "condition" []) =
      k (.hoist (.call "condition" [])) := by
    change hoistWithCallbacks contract _ _ _ _ = _
    simp only [hoistWithCallbacks, ElabHoist.namedStructural_call]
  rw [StmtConditional.statementPrepare_eq]
  simp only [root, hoistStmtWith, RawStmt.mapExprsM, pure_bind, hc]
  funext sc st memo
  simp only [bind, pure, liftM, StateT.run]
  cases h : k (.hoist (.call "condition" [])) sc st memo <;>
    simp [bind, pure, ReaderT.bind, ReaderT.pure, StateT.bind, StateT.pure, StateT.lift, monadLift,
      MonadLift.monadLift, modify, modifyGet, StateT.modifyGet, MonadStateOf.modifyGet,
      Except.bind, Except.pure, h]

private theorem preprocess_root (rc : ElabRec contract)
    (F : ElabM (SProg contract × RawExpr))
    (prepared : rc.hoistStmt root = (do
      let (P, e) ← F
      pure (P, RawStmt.ite e [.revert] [.brk]))) :
    elabStmtPWith contract rc root = (do
      let (P, e) ← F
      let Q ← rc.elabStmt1 (.ite e [.revert] [.brk])
      pure (P ++ Q)) := by
  simp [elabStmtPWith, root, RawStmt.mapExprsM, order_condition,
    fnPure_call_nil, bytesStmt, bytes_condition, narrowPure_call,
    RawStmt.exprs, narrowWholeUse?, placeShape,
    root] at prepared ⊢
  rw [prepared]
  funext sc st memo
  simp only [bind, pure, Functor.map, ctx]
  cases h : F sc st memo <;>
    simp [bind, pure, ReaderT.bind, ReaderT.pure, StateT.bind, StateT.pure, liftM, monadLift,
      MonadLift.monadLift, StateT.map, get, getThe, MonadStateOf.get, StateT.get, read,
      readThe, MonadReaderOf.read, ReaderT.read, Except.bind, Except.pure, h]

private theorem root_entry (k : DecodeKnot contract) :
    knotF contract k (.stmt root) = (do
      let (P, e) ← k (.hoist (.call "condition" []))
      let Q ← (callBodyRec contract k).elabStmt1 (.ite e [.revert] [.brk])
      pure (P ++ Q)) := by
  rw [StmtConditional.statementEntry_eq, elabStmtPClosedWith]
  exact preprocess_root
    {callBodyRec contract k with elabStmtP := elabStmtPWith contract (callBodyRec contract k)}
    _ (prepare_root k)

private theorem checked_condition :
    check contract boolState.toNCtx .bool (.name "ok") =
      .ok (.simple (.local .here)) := by
  rw [check] <;> simp [checkVia, synth_ok, bind, Except.bind, pure, Except.pure, TExpr.toVal?]

private theorem prepared_result :
    probe false (.hoist (.call "condition" [])) scope (boolState, 3) seed =
      .ok ((([], .name "ok"), (boolState, 10)), preparedMemo) := by rfl

private def finalIte (rc : ElabRec contract) (e : RawExpr) : ElabM (SProg contract) := do
  let Γ ← nctx
  let c ← checkIn contract Γ .bool e
  let thn ← rc.elabScope Γ [.revert]
  let els ← rc.elabScope Γ [.brk]
  pure [.of Γ (.ite c thn.2 els.2)]

set_option smartUnfolding false in
private theorem final_ite_eq (rc : ElabRec contract) (e : RawExpr) :
    elabStmt1With contract rc (.ite e [.revert] [.brk]) = finalIte rc e := by
  dsimp only [elabStmt1With, finalIte]

private theorem final_result :
    (callBodyRec contract (probe false)).elabStmt1 (.ite (.name "ok") [.revert] [.brk])
      scope (boolState, 10) preparedMemo =
      .ok (([.of boolState.toNCtx (.ite (.simple (.local .here)) .nil .nil)],
        (boolState, 24)), returnedMemo) := by
  rw [StmtConditional.statementFinal_eq, final_ite_eq]
  simp only [finalIte, nctx, checkIn, ElabM.lift, bind, pure,
    ReaderT.bind, ReaderT.pure, StateT.bind, StateT.pure,
    liftM, monadLift, MonadLift.monadLift, StateT.lift,
    get, getThe, MonadStateOf.get, StateT.get, Except.bind, Except.pure]
  rw [checked_condition]
  rfl

/-- `if (condition()) { revert; } else { break; }` crosses preparation and both final
branches. Every callback checks the previous callback's counter and memo markers. -/
theorem preparation_then_final :
    knotF contract (probe false) (.stmt root) scope (boolState, 3) seed =
      .ok (([.of boolState.toNCtx (.ite (.simple (.local .here)) .nil .nil)],
        (boolState, 24)), returnedMemo) := by
  rw [root_entry, Correctness.Panic.bind_run, prepared_result]
  dsimp only
  rw [Correctness.Panic.bind_run, final_result]
  rfl

/-- Refusal at the preparation callback prevents either final branch callback. -/
theorem preparation_refuses_before_final :
    knotF contract (probe true) (.stmt root) scope (boolState, 3) seed =
      .error "preparation refused" := by
  rw [root_entry]
  rfl

#print axioms preparation_then_final
#print axioms preparation_refuses_before_final

private def selectedSites : List DecodeSite :=
  [⟨.hoist (.call "condition" []), scope, (boolState, 3), seed⟩,
   ⟨.stmt .revert, { scope with top := false }, (boolState, 10), preparedMemo⟩,
   ⟨.stmt .brk, { scope with top := false }, (boolState, 12), thenMemo⟩]

/-- The selected callbacks observe the previous callback's complete snapshot. -/
theorem selected_callback_threading :
    probe false (.hoist (.call "condition" [])) scope (boolState, 3) seed =
      .ok ((([], .name "ok"), (boolState, 10)), preparedMemo) ∧
    probe false (.stmt .revert) { scope with top := false } (boolState, 10) preparedMemo =
      .ok (([], (boolState, 12)), thenMemo) ∧
    probe false (.stmt .brk) { scope with top := false } (boolState, 12) thenMemo =
      .ok (([], (boolState, 24)), returnedMemo) := by
  exact ⟨prepared_result, rfl, rfl⟩

/-- Entering the else callback before the then callback fails its actual snapshot check. -/
theorem else_before_then_refuses :
    probe false (.stmt .brk) { scope with top := false } (boolState, 10) preparedMemo =
      .error "else snapshot" := by rfl

private theorem successful_scope_trace (s : RawStmt) (n m : Nat)
    (before after : CallMemo)
    (returned : probe false (.stmt s) { scope with top := false } (boolState, n) before =
      .ok (([], (boolState, m)), after)) :
    DecodeTraceV2 contract (probe false)
      (fun K => elabScopeWith contract
        (elabBranchWith contract (fun t => K (.stmt t))) boolState.toNCtx [s])
      scope (boolState, n) before
      [⟨.stmt s, { scope with top := false }, (boolState, n), before⟩] := by
  have list_returned :
      elabStmtsPWith contract (fun t => probe false (.stmt t)) [s]
        { scope with top := false } (boolState, n) before =
        .ok (([], (boolState, m)), after) := by
    change (do
      let ((P, next), memo) ← probe false (.stmt s)
        { scope with top := false } (boolState, n) before
      pure ((P ++ [], next), memo)) = _
    rw [returned]
    rfl
  have branch_returned :
      elabBranchWith contract (fun t => probe false (.stmt t)) [s]
        scope (boolState, n) before = .ok (([], (boolState, m)), after) := by
    change (do
      let ((P, next), memo) ← elabStmtsPWith contract (fun t => probe false (.stmt t)) [s]
        { scope with top := false } (boolState, n) before
      pure ((P, (boolState, next.2)), memo)) = _
    rw [list_returned]
    rfl
  unfold elabScopeWith
  apply DecodeTraceV2.bindOk (es := [⟨.stmt s, { scope with top := false },
    (boolState, n), before⟩]) (fs := []) (returned := branch_returned)
  · unfold elabBranchWith
    apply DecodeTraceV2.bindOk (.ofV1 (.constant _ _ _ _)) (by rfl)
    apply DecodeTraceV2.bindOk (es := [⟨.stmt s, { scope with top := false },
      (boolState, n), before⟩]) (fs := []) (returned := list_returned)
    · apply DecodeTraceV2.reader
      simp only [elabStmtsPWith]
      apply DecodeTraceV2.bindOk (.ofV1 (.call _ _ _ _)) returned
      exact .ofV1 (.constant _ _ _ _)
    · exact .ofV1 (.constant _ _ _ _)
  · exact .ofV1 (.constant _ _ _ _)

private theorem successful_final_trace :
    DecodeTraceV2 contract (probe false)
      (fun K => (callBodyRec contract K).elabStmt1 (.ite (.name "ok") [.revert] [.brk]))
      scope (boolState, 10) preparedMemo selectedSites.tail := by
  simp only [StmtConditional.statementFinal_eq, final_ite_eq, finalIte]
  apply DecodeTraceV2.bindOk (.ofV1 (.constant _ _ _ _)) (by rfl)
  apply DecodeTraceV2.bindOk (.ofV1 (.constant _ _ _ _))
  · simp only [checkIn, ElabM.lift, checked_condition]
    rfl
  · apply DecodeTraceV2.bindOk (successful_scope_trace .revert 10 12 preparedMemo thenMemo rfl)
    · rfl
    · apply DecodeTraceV2.bindOk (successful_scope_trace .brk 12 24 thenMemo returnedMemo rfl)
      · rfl
      · exact .ofV1 (.constant _ _ _ _)

/-- The actual successful entry selects preparation, then revert, then break,
at the reader, counter and memo reached by each preceding callback. -/
theorem preparation_then_final_trace :
    DecodeTraceV2 contract (probe false) (fun K => knotF contract K (.stmt root))
      scope (boolState, 3) seed selectedSites := by
  simp only [root_entry]
  apply DecodeTraceV2.bindOk (.ofV1 (.call _ _ _ _)) prepared_result
  exact .bindOk successful_final_trace final_result (.ofV1 (.constant _ _ _ _))

/-- The same three-site certificate accompanies the complete intrinsic result. -/
theorem preparation_then_final_certified :
    DecodeTraceV2 contract (probe false) (fun K => knotF contract K (.stmt root))
      scope (boolState, 3) seed selectedSites ∧
    knotF contract (probe false) (.stmt root) scope (boolState, 3) seed =
      .ok (([.of boolState.toNCtx (.ite (.simple (.local .here)) .nil .nil)],
        (boolState, 24)), returnedMemo) :=
  ⟨preparation_then_final_trace, preparation_then_final⟩

/-- Arbitrary ranks give whole-entry cut equality when the three
selected callbacks strictly descend. This makes no unconditional stability claim. -/
theorem preparation_then_final_cut
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : Call → ElabScope → α) (level : α)
    (prepare_lt : WellFoundedRelation.rel (μ (.hoist (.call "condition" [])) scope) level)
    (then_lt : WellFoundedRelation.rel (μ (.stmt .revert) { scope with top := false }) level)
    (else_lt : WellFoundedRelation.rel (μ (.stmt .brk) { scope with top := false }) level) :
    knotF contract (probe false) (.stmt root) scope (boolState, 3) seed =
      knotF contract (cut μ level (probe false)) (.stmt root) scope (boolState, 3) seed := by
  apply knotF_stmt_cut_intermediate_v2 contract μ level (probe false) root scope (boolState, 3) seed
  refine ⟨selectedSites, preparation_then_final_trace, ?_⟩
  intro site hs
  simp only [selectedSites, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact prepare_lt
  · exact then_lt
  · exact else_lt

#print axioms preparation_then_final_trace
#print axioms preparation_then_final_certified
#print axioms preparation_then_final_cut

private def finalRefusal : DecodeKnot contract
  | .stmt .revert => do
    let _ ← probe false (.stmt .revert)
    throw "final refused"
  | i => probe false i

private def refusedSite : DecodeSite :=
  ⟨.stmt .revert, { scope with top := false }, (boolState, 10), preparedMemo⟩

private theorem refused_scope_trace :
    DecodeTraceV2 contract finalRefusal
      (fun K => elabScopeWith contract
        (elabBranchWith contract (fun s => K (.stmt s))) boolState.toNCtx [.revert])
      scope (boolState, 10) preparedMemo [refusedSite] := by
  unfold elabScopeWith elabBranchWith elabStmtsPWith
  apply DecodeTraceV2.bindError (err := "final refused")
  · apply DecodeTraceV2.bindOk (.ofV1 (.constant _ _ _ _)) (by rfl)
    apply DecodeTraceV2.bindError (err := "final refused")
    · apply DecodeTraceV2.reader
      exact .bindError (.ofV1 (.call _ _ _ _)) (by rfl)
    · rfl
  · rfl

private theorem refused_final_trace :
    DecodeTraceV2 contract finalRefusal
      (fun K => (callBodyRec contract K).elabStmt1 (.ite (.name "ok") [.revert] [.brk]))
      scope (boolState, 10) preparedMemo [refusedSite] := by
  simp only [StmtConditional.statementFinal_eq, final_ite_eq, finalIte]
  apply DecodeTraceV2.bindOk (.ofV1 (.constant _ _ _ _)) (by rfl)
  apply DecodeTraceV2.bindOk (.ofV1 (.constant _ _ _ _))
  · simp only [checkIn, ElabM.lift, checked_condition]
    rfl
  · apply DecodeTraceV2.bindError refused_scope_trace (err := "final refused")
    rfl

private theorem refused_final_result :
    (callBodyRec contract finalRefusal).elabStmt1 (.ite (.name "ok") [.revert] [.brk])
      scope (boolState, 10) preparedMemo = .error "final refused" := by
  rw [StmtConditional.statementFinal_eq, final_ite_eq]
  simp only [finalIte, nctx, checkIn, ElabM.lift, bind, pure,
    ReaderT.bind, ReaderT.pure, StateT.bind, StateT.pure,
    liftM, monadLift, MonadLift.monadLift, StateT.lift,
    get, getThe, MonadStateOf.get, StateT.get, Except.bind, Except.pure]
  rw [checked_condition]
  rfl

/-- The refused final branch follows successful preparation; the else branch is absent. -/
theorem preparation_then_final_refusal_trace :
    DecodeTraceV2 contract finalRefusal (fun K => knotF contract K (.stmt root))
      scope (boolState, 3) seed
      [⟨.hoist (.call "condition" []), scope, (boolState, 3), seed⟩, refusedSite] := by
  simp only [root_entry]
  apply DecodeTraceV2.bindOk (.ofV1 (.call _ _ _ _)) (by rfl)
  exact .bindError refused_final_trace refused_final_result

/-- The same production run returns the first final callback's refusal. -/
theorem preparation_then_final_refusal :
    knotF contract finalRefusal (.stmt root) scope (boolState, 3) seed =
      .error "final refused" := by
  have hp : finalRefusal (.hoist (.call "condition" [])) scope (boolState, 3) seed =
      .ok ((([], .name "ok"), (boolState, 10)), preparedMemo) := rfl
  rw [root_entry, Correctness.Panic.bind_run, hp]
  dsimp only
  rw [Correctness.Panic.bind_run, refused_final_result]

#print axioms preparation_then_final_refusal_trace
#print axioms preparation_then_final_refusal

private def sliceLengthExpr : RawExpr :=
  .call "#sliceLength" [.call "#sliceDesc" [.name "ok", .num 0, .call "condition" []]]

private theorem slice_length_entry (k : DecodeKnot contract) :
    knotF contract k (.hoist sliceLengthExpr) = (do
      let _ ← freshCapture "mv"
      let (P, e) ← k (.hoist (.call "condition" []))
      pure (P, e)) := by
  change hoistWith contract (callBodyRec contract k) sliceLengthExpr = _
  unfold hoistWith
  rw [show (liftM (RawExpr.foldConst sliceLengthExpr) : ElabM RawExpr) =
    pure sliceLengthExpr from rfl]
  simp -zeta only [pure_bind]
  have hc : (callBodyRec contract k).hoist (.call "condition" []) =
      k (.hoist (.call "condition" [])) := by
    change hoistWithCallbacks contract _ _ _ _ = _
    simp only [hoistWithCallbacks, ElabHoist.namedStructural_call]
  change (do
    let _ ← freshCapture "mv"
    let (P, e) ← (callBodyRec contract k).hoist (.call "condition" [])
    pure (P, e)) = _
  rw [hc]

/-- The raw slice-length arm allocates `mv2` before reaching the condition callback.
This is Hoist execution, without a claim that the callback returns a numeric length. -/
theorem slice_length_result :
    knotF contract (probe false) (.hoist sliceLengthExpr) scope (boolState, 2) seed =
      .ok ((([], .name "ok"), (boolState, 10)), preparedMemo) := by
  rw [slice_length_entry]
  rfl

/-- The fresh allocation is not a callback; the only selected site starts at counter 3. -/
theorem slice_length_trace :
    DecodeTraceV2 contract (probe false) (fun K => knotF contract K (.hoist sliceLengthExpr))
      scope (boolState, 2) seed
      [⟨.hoist (.call "condition" []), scope, (boolState, 3), seed⟩] := by
  simp only [slice_length_entry]
  apply DecodeTraceV2.bindOk (.ofV1 (.constant _ _ _ _)) (by rfl)
  apply DecodeTraceV2.bindOk (.ofV1 (.call _ _ _ _)) prepared_result
  exact .ofV1 (.constant _ _ _ _)

/-- The exact selected witness and complete result describe the same actual Hoist run. -/
theorem slice_length_certified :
    DecodeTraceV2 contract (probe false) (fun K => knotF contract K (.hoist sliceLengthExpr))
      scope (boolState, 2) seed
      [⟨.hoist (.call "condition" []), scope, (boolState, 3), seed⟩] ∧
    knotF contract (probe false) (.hoist sliceLengthExpr) scope (boolState, 2) seed =
      .ok ((([], .name "ok"), (boolState, 10)), preparedMemo) :=
  ⟨slice_length_trace, slice_length_result⟩

/-- Starting at 3 instead reaches the callback at 4 and fails its actual snapshot guard. -/
theorem slice_length_offset_refuses :
    knotF contract (probe false) (.hoist sliceLengthExpr) scope (boolState, 3) seed =
      .error "preparation snapshot" := by
  rw [slice_length_entry]
  rfl

/-- Successful fresh allocation does not hide a refusal at the selected condition call. -/
theorem slice_length_callback_refuses :
    knotF contract (probe true) (.hoist sliceLengthExpr) scope (boolState, 2) seed =
      .error "preparation refused" := by
  rw [slice_length_entry]
  rfl

/-- The same singleton trace yields the complete cut result when its selected site descends. -/
theorem slice_length_cut {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : Call → ElabScope → α) (level : α)
    (descends : WellFoundedRelation.rel (μ (.hoist (.call "condition" [])) scope) level) :
    knotF contract (cut μ level (probe false)) (.hoist sliceLengthExpr)
      scope (boolState, 2) seed =
      .ok ((([], .name "ok"), (boolState, 10)), preparedMemo) := by
  rw [← slice_length_trace.cut_run μ level (by
    intro site hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst site
    exact descends)]
  exact slice_length_result

#print axioms slice_length_trace
#print axioms slice_length_certified
#print axioms slice_length_cut

end CrossPart

end Solidity.Examples.ElabTotal.StmtTraceExistence

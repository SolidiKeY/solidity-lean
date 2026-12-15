import Solidity.Correctness.Elab.KnotStable.StmtConditional
namespace Solidity.Examples.ElabTotalStmtConditional
open Semantics ElabV2 ElabAgree ElabAgree.StmtConditional
variable (C : Contract) [FreshNames]
/-- The closed production body retains the exact early literal-target refusal at every input state. -/
example (k : Knot Call (Call.Res C)) (args : List RawExpr) (rhs : RawExpr)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    elabStmtPClosedWith C (callBodyRec C k) (.assign (.call "#array" args) rhs) sc st memo =
      .error "an inline array literal is not an assignment or delete target" := by
  rw [← statementEntry_eq]
  exact literalTarget_refusal C k _ (.assign args rhs) sc st memo
local macro "finish_run" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [elabBranchWith, sliceDecodePrefix, elabStmtsPWith,
    Bind.bind, ReaderT.bind, StateT.bind, Pure.pure, ReaderT.pure, StateT.pure,
    get, getThe, MonadStateOf.get, MonadStateOf.set, StateT.get, StateT.set,
    withReader, withTheReader, MonadWithReaderOf.withReader,
    liftM, MonadLift.monadLift, MonadLiftT.monadLift, StateT.lift,
    Except.bind, Except.pure, List.append_nil, $hs,*])
/-- The actual closed final field preserves numeric assignments under a zero cut. -/
example (k : Knot Call (Call.Res C)) (lhs : RawExpr) (n : Nat)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    (callBodyRec C k).elabStmt1 (.assign lhs (.num n)) sc st memo =
      (callBodyRec C (cut (fun _ _ => (0 : Nat)) 0 k)).elabStmt1 (.assign lhs (.num n)) sc st memo := by
  simp only [statementFinal_eq]
  exact congrArg (fun action : ElabM (SProg C) => action sc st memo)
    (nonCall_assign_independent C _ _ lhs (.num n) rfl)
/-- Even a zero cut preserves the literal-target refusal at every complete initial state. -/
example (k : Knot Call (Call.Res C)) (args : List RawExpr) (rhs : RawExpr)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    knotF C k (.stmt (.assign (.call "#array" args) rhs)) sc st memo =
      knotF C (cut (fun _ _ => (0 : Nat)) 0 k) (.stmt (.assign (.call "#array" args) rhs)) sc st memo :=
  literalTarget_cut_agree C (fun _ _ => (0 : Nat)) 0 k _ (.assign args rhs) sc st memo
/-- Selected empty decoder suffix: one fresh name, unchanged context/memo, no admitted callbacks. -/
example (k : Knot Call (Call.Res C)) (sc : ElabScope)
    (builtin : sc.funs.all (·.1 != "abi.decode") = true)
    (Γ : ECtx) (n : Nat) (memo : CallMemo) :
    (do let _ ← freshCapture "mv"
        (callBodyRec C (cut (fun _ _ => (0 : Nat)) 0 k)).elabStmtsP []) sc (Γ, n) memo =
      .ok (([], (Γ, n + 1)), memo) := by
  let d := RawExpr.call sliceViewName [.name "data", .num 0, .num 0]
  have h := tupleDecode_cut_agree_at C (fun _ _ => (0 : Nat)) 0 k sc (Γ, n) memo
    (.tupleAssign [] (.call "abi.decode" [d, .tuple []])) d [] rfl builtin
    (fun v mid mm _ rest final fm produced _ t reached => by
      change Except.ok (([], mid), mm) = .ok ((rest, final), fm) at produced
      cases produced
      simp only [d, RawExpr.isSliceView] at reached
      cases reached)
  exact h.symm.trans (by rfl)
/-- A false effects guard allocates nothing even when the cut admits no callbacks. -/
example (k : Knot Call (Call.Res C)) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    hoistWith C (callBodyRec C (cut (fun _ _ => (0 : Nat)) 0 k))
      (.binop .and (.bool true) (.bool false)) sc st memo =
        .ok ((([], .binop .and (.bool true) (.bool false)), st), memo) := by
  have leaf (j : Knot Call (Call.Res C)) : (callBodyRec C j).hoist (.bool true) =
      pure ([], .bool true) := hoistWithCallbacks_bool C j true
  have h := shortCircuit_cut_agree C (fun _ _ => (0 : Nat)) 0 k sc st memo .and (.bool true) (.bool false)
    rfl (by rw [leaf k, leaf _]) (by intro captured mid mm _ effects; simp [hasNarrow, checkedNarrow?, powerDataNeeded,
      RawExpr.any, RawExpr.hasCall, RawExpr.hasIncDec] at effects)
  rw [← h]
  unfold hoistWith
  extract_lets
  simp -zeta [leaf, RawExpr.foldConst, RawExpr.constRat?, hasNarrow,
    checkedNarrow?, powerDataNeeded, RawExpr.any, RawExpr.hasCall, RawExpr.hasIncDec]
  rfl
/-- The real block entry preserves a first-callback refusal without a tail decrease. -/
example (μ : Call → ElabScope → Nat) (level : Nat) (k : Knot Call (Call.Res C))
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) (s t : RawStmt) (err : String)
    (decrease : μ (.stmt s) {sc with top := false} < level)
    (failed : k (.stmt s) {sc with top := false} st memo = .error err) :
    knotF C (cut μ level k) (.stmt (.block [s, t])) sc st memo = .error err := by
  have h := knotF_block_cut_agree_at C μ level k sc st memo [s, t] (by
    intro u reached
    cases reached with
    | head => exact decrease
    | tail run _ => simp [failed] at run)
  rw [← h, knotF_block C k [s, t] sc st memo]; finish_run [failed]
/-- Unchecked increment reaches wrapping arithmetic and restores locals, retaining counter/memo. -/
example (μ : Call → ElabScope → Nat) (level : Nat) (k : Knot Call (Call.Res C))
    (sc : ElabScope) (st st' : ECtx × Nat) (memo memo' : CallMemo) (x : String) (P : SProg C)
    (decrease : μ (.stmt (.opAssign .addW (.name x) (.num 1))) {sc with unchecked := true, top := false} < level)
    (ran : k (.stmt (.opAssign .addW (.name x) (.num 1))) {sc with unchecked := true, top := false}
      st memo = .ok ((P, st'), memo')) :
    knotF C (cut μ level k) (.stmt (.unchecked [.incDec .postInc (.name x)])) sc st memo =
      .ok ((P, (st.1, st'.2)), memo') := by
  have uname : (RawExpr.name x).uncheck = .ok (.name x) := by
    unfold RawExpr.uncheck RawExpr.mapM; cases h : RawExpr.mapMSlack + (RawExpr.name x).fuel with
    | zero => simp [RawExpr.mapMSlack] at h
    | succ fuel => rfl
  have lowering : uncheckStmts [.incDec .postInc (.name x)] = .ok [.opAssign .addW (.name x) (.num 1)] := by
    simp [uncheckStmts, uname, IncDec.isIncrement]; rfl
  have h := knotF_unchecked_cut_agree_at C μ level k sc st memo [.incDec .postInc (.name x)] (by
    intro body lowered t reached; rw [lowering] at lowered; cases lowered
    cases reached with
    | head => exact decrease
    | tail _ impossible => cases impossible)
  rw [← h, knotF_unchecked C k, lowering]; finish_run [ran]
/-- A mismatched checked mode refuses before callbacks, even when the cut admits none. -/
example (k : Knot Call (Call.Res C)) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (ss : List RawStmt) (mode : sc.overflow = some .ignoring) :
    knotF C (cut (fun _ _ => (0 : Nat)) 0 k) (.stmt (.checked .checking ss)) sc st memo =
      .error "`checked { … }` and `ignoringOverflow { … }` do not nest in each other" := by
  have h := knotF_checked_cut_agree_at C (fun _ _ => (0 : Nat)) 0 k sc st memo .checking ss
    (by intro allowed; simp [mode] at allowed)
  rw [← h, knotF_checked C k, mode]; rfl
/-- Admitted checked blocks wrap only at the outermost mode and preserve exact branch states. -/
example (μ : Call → ElabScope → Nat) (level : Nat) (k : Knot Call (Call.Res C))
    (sc : ElabScope) (st st' : ECtx × Nat) (memo memo' : CallMemo) (o : OFMode) (s : RawStmt) (P : SProg C)
    (allowed : sc.overflow = none ∨ sc.overflow = some o)
    (decrease : μ (.stmt s) {sc with overflow := some o, top := false} < level)
    (ran : k (.stmt s) {sc with overflow := some o, top := false} st memo = .ok ((P, st'), memo')) :
    knotF C (cut μ level k) (.stmt (.checked o [s])) sc st memo =
      .ok (((if sc.overflow.isNone then P.flatMap (SStmt.withOF o (sc.selfFrame || sc.retainFailureData)) else P),
        (st.1, st'.2)), memo') := by
  have h := knotF_checked_cut_agree_at C μ level k sc st memo o [s] (by
    intro _ t reached; cases reached with
    | head => exact decrease
    | tail _ impossible => cases impossible)
  have branch : elabBranchWith C (fun t => k (.stmt t)) [s] {sc with overflow := some o} st memo =
      .ok ((P, (st.1, st'.2)), memo') := by
    finish_run [ran]
  rw [← h, knotF_checked C k]
  rcases allowed with mode | mode
  · rw [mode, branch]; rfl
  · have scopeEq : {sc with overflow := some o} = sc := by cases sc; cases mode; rfl
    rw [scopeEq] at branch
    simpa [mode] using branch
/-- A refused slice opening reaches no prelude callback, even when the cut admits none. -/
example (k : Knot Call (Call.Res C)) (sc : ElabScope) (st : ECtx × Nat)
    (memo : CallMemo) (view : RawExpr) (err : String)
    (refused : sliceDecodeOpen view sc st memo = .error err) :
    sliceDecodePrefix C (callBodyRec C (cut (fun _ _ => (0 : Nat)) 0 k)) view sc st memo =
      .error err := by
  have h := sliceDecodePrefix_cut_agree_at C (fun _ _ => (0 : Nat)) 0 k sc st memo view
    (by intro out mid mm opened; rw [refused] at opened; cases opened)
  rw [← h]
  finish_run [refused]
/-- A successful slice prelude retains its opened view and the callback's complete final state. -/
example (μ : Call → ElabScope → Nat) (level : Nat) (k : Knot Call (Call.Res C))
    (sc : ElabScope) (st mid final : ECtx × Nat) (memo mm fm : CallMemo)
    (view : RawExpr) (v : SliceView) (s : RawStmt) (P : SProg C)
    (opened : sliceDecodeOpen view sc st memo = .ok (((v, [s]), mid), mm))
    (decrease : μ (.stmt s) sc < level)
    (ran : k (.stmt s) sc mid mm = .ok ((P, final), fm)) :
    sliceDecodePrefix C (callBodyRec C (cut μ level k)) view sc st memo =
      .ok (((v, P), final), fm) := by
  have h := sliceDecodePrefix_cut_agree_at C μ level k sc st memo view (by
    intro out next nm produced t reached
    rw [opened] at produced
    cases produced
    cases reached with
    | head => exact decrease
    | tail _ rest => cases rest)
  rw [← h]
  have block : (callBodyRec C k).elabStmtsP = elabStmtsPWith C (fun t => k (.stmt t)) := rfl
  finish_run [opened, block, ran]
/-- A refused push-list producer reaches no statement callback, even under a zero cut. -/
example (k : Knot Call (Call.Res C)) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (op : BinOp) (b r : RawExpr) (err : String) (refused : uncheckedPushList C op b r sc st memo = .error err) :
    (uncheckedPushList C op b r >>= (callBodyRec C (cut (fun _ _ => (0 : Nat)) 0 k)).elabStmtsP) sc st memo = .error err := by
  rw [← uncheckedPush_cut_agree_at C (fun _ _ => (0 : Nat)) 0 k sc st memo op b r
    (by intro ss mid mm produced; rw [refused] at produced; cases produced)]; finish_run [refused]
/-- Preparation preserves a block and its complete state without executing its statements. -/
example (k : Knot Call (Call.Res C)) (ss : List RawStmt)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    (callBodyRec C k).hoistStmt (.block ss) sc st memo = .ok ((([], .block ss), st), memo) := by
  rw [statementPrepare_eq C k (.block ss)]; rfl
/-- A literal loop condition reaches checking without a captured prelude at every initial state. -/
example (k : Knot Call (Call.Res C)) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    (callBodyRec C k).loopExpr [] .bool (.bool true) "condition" sc st memo =
      checkIn C [] .bool (.bool true) sc st memo :=
  loopExpr_restores C k [] .bool (.bool true) (.bool true) "condition" sc st st memo memo (by rfl)
-- The statement-cut agreement exposes this exact intermediate interface.
#check @ElabAgree.StmtConditional.knotF_stmt_cut_intermediate
#print axioms ElabAgree.StmtConditional.knotF_stmt_cut_intermediate
end Solidity.Examples.ElabTotalStmtConditional

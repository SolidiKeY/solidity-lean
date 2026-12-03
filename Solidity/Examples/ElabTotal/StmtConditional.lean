import Solidity.Correctness.Elab.KnotStable.StmtConditional

namespace Solidity.Examples.ElabTotalStmtConditional
open Semantics ElabV2 ElabAgree ElabAgree.StmtConditional
variable (C : Contract) [FreshNames]

/-- The production statement entry refuses literal assignment targets before
any callback, for every scope and the complete initial state. -/
example (k : Knot Call (Call.Res C)) (args : List RawExpr) (rhs : RawExpr)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    knotF C k (.stmt (.assign (.call "#array" args) rhs)) sc st memo =
      .error "an inline array literal is not an assignment or delete target" :=
  literalTarget_refusal C k _ (.assign args rhs) sc st memo

/-- A selected zero-target slice decoder consumes exactly one fresh name,
returns the empty program, and preserves both the context and memo, even
when its callback cut admits no calls. This checks the selected suffix only. -/
example (k : Knot Call (Call.Res C)) (sc : ElabScope)
    (builtin : sc.funs.all (·.1 != "abi.decode") = true)
    (Γ : ECtx) (n : Nat) (memo : CallMemo) :
    (do let _ ← freshCapture "mv"
        (callBodyRec C (cut (fun _ _ => (0 : Nat)) 0 k)).elabStmtsP []) sc (Γ, n) memo =
      .ok (([], (Γ, n + 1)), memo) := by
  let d := RawExpr.call sliceViewName [.name "data", .num 0, .num 0]
  have h := tupleDecode_cut_agree C (fun _ _ => (0 : Nat)) 0 k sc
    (.tupleAssign [] (.call "abi.decode" [d, .tuple []])) d [] rfl builtin
    (fun st memo v mid mm _ rest final fm _ produced _ t reached => by
      have empty : rest = [] := produced.2
      subst rest
      simp only [d, RawExpr.isSliceView] at reached
      cases reached)
  change Agree sc
    (do let _ ← freshCapture "mv"; (callBodyRec C k).elabStmtsP [])
    (do let _ ← freshCapture "mv"
        (callBodyRec C (cut (fun _ _ => (0 : Nat)) 0 k)).elabStmtsP []) at h
  rw [← h (Γ, n) memo]
  rfl

/-- The custom-error expansion retains its exact output provenance and both
initial state layers for either lookup branch and either scope-flag branch. -/
example (c : RawExpr) (e : String) (args : List RawExpr) (sc : ElabScope)
    (st st' : ECtx × Nat) (memo memo' : CallMemo) (out : RawStmt)
    (run : (do
      if (lookupBy e C.errors).isNone then
        pure (RawStmt.requireReason c (.call e args))
      else do
        let total ← args.allM (canDiscardArg C)
        if sc.selfFrame || sc.retainFailureData then
          pure (.ite c (if total then [] else [.eval args]) [.revertErr e args])
        else pure (if total then .require c else RawStmt.requireWith c args)
      : ElabM RawStmt) sc st memo = .ok ((out, st'), memo')) :
    st' = st ∧ memo' = memo ∧ RequireAt C sc st memo (.requireErr c e args) out :=
  require_at C sc (.requireErr c e args) out st st' memo memo' run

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
  rw [← h, knotF_block C k [s, t] sc st memo]
  change (do let ((P, q), m) ← elabStmtsPWith C (fun u => k (.stmt u)) [s, t]
               {sc with top := false} st memo
             pure ((P, (st.1, q.2)), m)) = .error err
  simp [elabStmtsPWith, Bind.bind, ReaderT.bind, StateT.bind, Except.bind, failed]

/-- A successful block restores locals but retains the callback's counter and memo. -/
example (μ : Call → ElabScope → Nat) (level : Nat) (k : Knot Call (Call.Res C))
    (sc : ElabScope) (st st' : ECtx × Nat) (memo memo' : CallMemo) (s : RawStmt) (P : SProg C)
    (decrease : μ (.stmt s) {sc with top := false} < level)
    (ran : k (.stmt s) {sc with top := false} st memo = .ok ((P, st'), memo')) :
    knotF C (cut μ level k) (.stmt (.block [s])) sc st memo = .ok ((P, (st.1, st'.2)), memo') := by
  have h := knotF_block_cut_agree_at C μ level k sc st memo [s] (by
    intro t reached; cases reached with
    | head => exact decrease
    | tail _ impossible => cases impossible)
  rw [← h, knotF_block C k [s] sc st memo]
  change (do let ((Q, q), m) ← elabStmtsPWith C (fun u => k (.stmt u)) [s] {sc with top := false} st memo
             pure ((Q, (st.1, q.2)), m)) = .ok ((P, (st.1, st'.2)), memo')
  simp [elabStmtsPWith, Bind.bind, ReaderT.bind, StateT.bind, Except.bind, ran,
    Pure.pure, ReaderT.pure, StateT.pure, Except.pure]

end Solidity.Examples.ElabTotalStmtConditional

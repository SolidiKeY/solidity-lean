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
    (fun v _ rest produced _ t member => by
      have empty : rest = [] := produced.2
      subst rest
      simp [d, RawExpr.isSliceView] at member)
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

end Solidity.Examples.ElabTotalStmtConditional

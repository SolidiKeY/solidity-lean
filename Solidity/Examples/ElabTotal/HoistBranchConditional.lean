import Solidity.Correctness.Elab.CallBodyCut
import Solidity.Correctness.Elab.HoistCongruence
/-! Reached and unreached Hoist branch controls with exact refusals and complete final states. -/
namespace Solidity.Examples.ElabTotal.HoistBranchConditional
open Solidity ElabAgree ElabAgree.HoistBranchConditional
variable (C : Contract) [FreshNames]
variable (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (st : ECtx × Nat) (memo : CallMemo)

private def statementKnot : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)
  | .stmt _ => pure []
  | _ => throw "unexpected callback"

private theorem bool_hoist (b : Bool) :
    (callBodyRec C k).hoist (.bool b) = pure ([], .bool b) := by
  change hoistWith C _ (.bool b) = _
  exact (show ∀ rc : ElabRec C, hoistWith C rc (.bool b) = pure ([], .bool b) from fun _ => rfl) _

/-- Callback-free short-circuit and conditional paths impose no callback decreases. -/
example (op : BinOp) (hop : op = .and ∨ op = .or) :
    knotF C (ElabV2.cut (fun _ _ => (0 : Nat)) 0 k)
      (.hoist (.binop op (.bool true) (.bool false))) { funs := [] } st memo =
    knotF C k (.hoist (.binop op (.bool true) (.bool false))) { funs := [] } st memo ∧
    knotF C (ElabV2.cut (fun _ _ => (0 : Nat)) 0 k)
      (.hoist (.ternary (.bool true) (.bool false) (.bool true))) { funs := [] } st memo =
    knotF C k (.hoist (.ternary (.bool true) (.bool false) (.bool true))) { funs := [] } st memo := by
  constructor
  · apply shortCircuit_at C _ _ _ _ _ _ _ _ _ (by rcases hop with rfl | rfl <;> rfl)
      (by intro s m; rw [bool_hoist, bool_hoist])
    intro captured s m hr needed
    simp [RawExpr.hasCall, RawExpr.hasIncDec, RawExpr.any, hasNarrow,
      checkedNarrow?, powerDataNeeded] at needed
  · apply conditional_at C _ _ _ _ _ _ _ _ _ <;> try (intro s m; rw [bool_hoist, bool_hoist])
    intro captured s m hr body s' m' reached
    cases reached <;> simp_all [hoistWith.stringsOnly, RawExpr.bytesLit?, conditionalEffects,
      RawExpr.hasCall, RawExpr.hasIncDec, RawExpr.any, hasNarrow, checkedNarrow?, powerDataNeeded]

/-- The string body either refuses at cutoff zero or allocates exactly one name. -/
example (enabled : Bool) :
    knotF C (ElabV2.cut (fun _ _ => (0 : Nat)) (if enabled then 1 else 0) (statementKnot C))
      (.hoist (.ternary (.bool true) (.bytesLit []) (.bytesLit []))) { funs := [] } st memo =
      (if enabled then .ok ((([], .name (toString (Var.fresh "mv" st.2))), (st.1, st.2 + 1)), memo)
       else .error "") := by
  cases enabled <;> simp only [Bool.false_eq_true, if_false, if_true]
  · rfl
  rw [conditional_at C (fun _ _ => (0 : Nat)) 1 (statementKnot C) { funs := [] } st memo
    (.bool true) (.bytesLit []) (.bytesLit []) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (by
      intro captured s m hr body s' m' reached
      cases (ConditionalReached.body C reached) <;> simp [StmtsBelow, statementKnot, show WellFoundedRelation.rel (0 : Nat) 1 from by decide])]
  rfl

/-- Both short-circuit bodies refuse at zero and preserve both state layers at one. -/
example (enabled : Bool) (op : BinOp) (hop : op = .and ∨ op = .or) :
    knotF C (ElabV2.cut (fun _ _ => (0 : Nat)) (if enabled then 1 else 0) (statementKnot C))
      (.hoist (.binop op (.bool true) (.call "f" []))) { funs := [] } st memo =
      (if enabled then .ok ((([], .name (toString (Var.fresh "se" st.2))), (st.1, st.2 + 1)), memo)
       else .error "") := by
  cases enabled <;> simp only [Bool.false_eq_true, if_false, if_true]
  · rcases hop with rfl | rfl <;>
      (conv => lhs; whnf; rw [RawExpr.hasCall, RawExpr.any, Bool.true_or, Bool.true_or, Bool.true_or, Bool.true_or]) <;> rfl
  rw [shortCircuit_at C (fun _ _ => (0 : Nat)) 1 (statementKnot C) { funs := [] } st memo op (.bool true) (.call "f" [])
    (by rcases hop with rfl | rfl <;> rfl) (fun _ _ => rfl) (by
      intro captured s m hr needed fresh s' m' hf
      simp [StmtsBelow, shortCircuitBody, statementKnot,
        show WellFoundedRelation.rel (0 : Nat) 1 from by decide])]
  rcases hop with rfl | rfl <;>
    (conv => lhs; whnf; rw [RawExpr.hasCall, RawExpr.any, Bool.true_or, Bool.true_or, Bool.true_or, Bool.true_or]) <;> rfl

end Solidity.Examples.ElabTotal.HoistBranchConditional

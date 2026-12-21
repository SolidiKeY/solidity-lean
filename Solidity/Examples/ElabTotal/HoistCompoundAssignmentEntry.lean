import Solidity.Correctness.Elab.KnotStable.HoistArgumentTrace
import Solidity.Correctness.Lowering.Total.FunctionTypeParserLaws.Strings
import Solidity.Correctness.Elab.KnotStable.StmtTraceExistence.Hoist

namespace Solidity.Examples.ElabTotal.HoistCompoundAssignmentEntry

open Semantics
variable [FreshNames]

private def C : Contract := {vars := []}

/-- The control accepts only the original `x += 7` singleton callback.
A counter increment makes both skipping and duplicating the callback visible. -/
private def callback : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)
  | .stmt (.opAssign .add (.name "x") (.num 7)) =>
    fun _ (ec, n) memo => .ok (([], (ec, n + 1)), memo)
  | _ => throw "unexpected callback"

/-- This callback accepts only the unchanged effectful RHS, so an earlier
RHS hoist or operand substitution cannot silently pass the control. -/
private def effectfulRhsCallback : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)
  | .stmt (.opAssign .add (.name "x") (.incDec .postInc (.name "y"))) =>
    fun _ (ec, n) memo => .ok (([], (ec, n + 1)), memo)
  | _ => throw "unexpected effectful RHS callback"

private def rank : ElabV2.Call → ElabScope → Nat
  | .stmt _, _ => 0
  | _, _ => 1

attribute [local irreducible] hoistWith

/-- Expose only the selected production arm before reducing a control. -/
private theorem opAssign_run (C : Contract) (rc : ElabRec C) (op : BinOp) (l r : RawExpr) :
    hoistWith C rc (.opAssign op l r) = (do
      if l.hasIncDec then
        throw s!"{(RawExpr.opAssign op l r).toStr}: a compound assignment's value, its target with an effect"
      let Q ← rc.elabStmtsP [.opAssign op l r]
      pure (Q, l)) := by
  have folded : (liftM (RawExpr.opAssign op l r).foldConst : ElabM RawExpr) =
      pure (.opAssign op l r) := rfl
  funext sc st memo
  unfold hoistWith
  extract_lets
  rw [folded]
  rfl

/-- `x += 7` passes its strict entry cut, invokes the original write once,
returns the original target, and preserves arbitrary contexts and memo states. -/
example (sc : ElabScope) (ec : ECtx) (n : Nat) (memo : CallMemo) :
    knotF C (ElabV2.cut rank 1 callback)
      (.hoist (.opAssign .add (.name "x") (.num 7))) sc (ec, n) memo =
      .ok ((([], .name "x"), (ec, n + 1)), memo) := by
  change hoistWith C _ _ sc (ec, n) memo = _
  rw [opAssign_run]
  simp only [RawExpr.hasIncDec, RawExpr.any, Bool.false_or]
  rfl

/-- `x += y++` allows an effectful RHS and sends the unchanged statement
to the callback once, without hoisting the RHS before that callback. -/
example (sc : ElabScope) (ec : ECtx) (n : Nat) (memo : CallMemo) :
    knotF C (ElabV2.cut rank 1 effectfulRhsCallback)
      (.hoist (.opAssign .add (.name "x") (.incDec .postInc (.name "y"))))
      sc (ec, n) memo =
      .ok ((([], .name "x"), (ec, n + 1)), memo) := by
  change hoistWith C _ _ sc (ec, n) memo = _
  rw [opAssign_run]
  simp only [RawExpr.hasIncDec, RawExpr.any, Bool.false_or]
  rfl

/-- `x += 7` cannot bypass the statement cut: an equal rank refuses with
exactly the cut's error, even though the uncut callback succeeds. -/
example (sc : ElabScope) (ec : ECtx) (n : Nat) (memo : CallMemo) :
    knotF C (ElabV2.cut rank 0 callback)
      (.hoist (.opAssign .add (.name "x") (.num 7))) sc (ec, n) memo =
      .error "" := by
  change hoistWith C _ _ sc (ec, n) memo = _
  rw [opAssign_run]
  simp only [RawExpr.hasIncDec, RawExpr.any, Bool.false_or]
  rfl

/-- `xs[i++] += 7` refuses before the callback or cut, preserving the production
error rather than the deliberately failing callback's error. -/
example (sc : ElabScope) (ec : ECtx) (n : Nat) (memo : CallMemo) :
    knotF C (ElabV2.cut rank 0 callback)
      (.hoist (.opAssign .add (.index (.name "xs") (.incDec .postInc (.name "i"))) (.num 7)))
      sc (ec, n) memo =
      .error s!"{(RawExpr.opAssign .add (.index (.name "xs") (.incDec .postInc (.name "i"))) (.num 7)).toStr}: a compound assignment's value, its target with an effect" := by
  change hoistWith C _ _ sc (ec, n) memo = _
  rw [opAssign_run]
  simp only [RawExpr.hasIncDec, RawExpr.any, Bool.false_or, Bool.true_or]
  rfl

/-- The exported theorem applies to the actual measured knot for every
operator and RHS, with only the exact singleton statement decrease. -/
example (C : Contract) (μ : ElabV2.Call → ElabScope → Nat)
    (op : BinOp) (r : RawExpr) (sc : ElabScope)
    (decrease : μ (.stmt (.opAssign op (.name "x") r)) sc <
      μ (.hoist (.opAssign op (.name "x") r)) sc) :
    (knotF C (ElabV2.cut μ (μ (.hoist (.opAssign op (.name "x") r)) sc)
      (knotWith μ C)) (.hoist (.opAssign op (.name "x") r))).run sc =
    (knotF C (knotWith μ C) (.hoist (.opAssign op (.name "x") r))).run sc := by
  exact ElabKnotLaws.Hoist.opAssign_entry_cut μ op (.name "x") r sc (fun _ => decrease)

end Solidity.Examples.ElabTotal.HoistCompoundAssignmentEntry

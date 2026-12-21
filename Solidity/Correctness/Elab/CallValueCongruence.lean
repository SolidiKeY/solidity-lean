import Solidity.Correctness.Elab.Congruence
import Solidity.Syntax.Elab.Stmt

namespace Solidity.ElabAgree
open Solidity Semantics
variable (C : Contract) [FreshNames]

omit [FreshNames] in
def callValueSelect (h : RawExpr) (args : List RawExpr)
    (res : Option (Var × PrimTy)) (resW : Nat) (resNew : Bool) :
    ElabM (Sum String (List RawStmt × ECtx)) := do
  -- a function's or a function value's name in parentheses
  if let .name g := h then
    if (← read).funs.any (·.1 == g) || (fnTyOf? C (← ctx) g).isSome then
      return .inl g
  let Γe ← ctx
  let stmts : List RawStmt ← match extMember? C Γe h with
    | some (r, g) => do
      let some d := lookupBy g C.funs | throw s!"{g} is not a function of the contract"
      let rs ← d.rets.mapM fun (n, T) => match T with
        | .prim p => pure (declTyName d.widths n p)
        | _ => throw s!"{h.toStr}(…): an external call returns values"
      pure [← extCallStmt r g args rs res]
    | none => do
      let some ty := fnTyOfExpr C Γe h | throw s!"{h.toStr}(…): the callee is not a function value"
      let y := toString (← freshCapture "se")
      let call : RawStmt := match res with
        | some (x, _) => .assign (.name (toString x)) (.call y args)
        | none => .call (.name y) args
      pure [.decl (.named ty) y (some h), call]
  let (Γ0, _) ← get
  if resNew then
    if let some (x, p) := res then declare C (toString x) (.val p resW)
  pure (.inr (stmts, Γ0))

/-- The selected continuation retains every production flag and projection. -/
def callValueSelected (branch : List RawStmt → ElabM (SProg C))
    (rc : PanicProducerRec C) (args : List RawExpr) (res : Option (Var × PrimTy))
    (resW : Nat) (resNew : Bool) : Sum String (List RawStmt × ECtx) → ElabM (SProg C)
  | .inl g => do
    pure (← rc.elabCallRet g args res resW false false resNew false).1
  | .inr (stmts, Γ0) => do
    let P ← branch stmts
    modify fun (_, k) => (Γ0, k)
    pure P

omit [FreshNames] in
private theorem select_ite_bind {α β : Type} (b : Prop) [Decidable b]
    (x y : ElabM α) (f : α → ElabM β) :
    (if b then x else y) >>= f = (if b then x >>= f else y >>= f) := by
  split <;> rfl

/-- Checked decomposition of unchanged production code. -/
theorem callValueWith_select (branch : List RawStmt → ElabM (SProg C))
    (rc : PanicProducerRec C) (sc : ElabScope) (h : RawExpr) (args : List RawExpr)
    (res : Option (Var × PrimTy)) (resW : Nat) (resNew : Bool) :
    Agree sc (callValueWith C branch rc h args res resW resNew)
      (callValueSelect C h args res resW resNew >>=
        callValueSelected C branch rc args res resW resNew) := by
  rcases res with _ | ⟨rx, rp⟩
  all_goals
    unfold callValueWith callValueSelect
    dsimp only
    split <;> simp only [bind_assoc, pure_bind, select_ite_bind]
    all_goals agree_run
    all_goals try simp only [*, bind_assoc, pure_bind, select_ite_bind, callValueSelected]
    all_goals agree_run
    all_goals try simp only [*, bind_assoc, pure_bind, callValueSelected]
    all_goals agree_run
    all_goals try exact agree_refl _ _
    all_goals simp only [extMember?, bind_assoc]
    all_goals agree_run
    all_goals try simp only [*, bind_assoc, pure_bind, select_ite_bind, callValueSelected]
    all_goals agree_run
    all_goals exact agree_refl _ _

/-- Equality of the original computation and its checked selection factoring. -/
theorem callValueWith_eq_select (branch : List RawStmt → ElabM (SProg C))
    (rc : PanicProducerRec C) (h : RawExpr) (args : List RawExpr)
    (res : Option (Var × PrimTy)) (resW : Nat) (resNew : Bool) :
    callValueWith C branch rc h args res resW resNew =
      (callValueSelect C h args res resW resNew >>=
        callValueSelected C branch rc args res resW resNew) := by
  funext sc st m
  exact callValueWith_select C branch rc sc h args res resW resNew st m


end Solidity.ElabAgree

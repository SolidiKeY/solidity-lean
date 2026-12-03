import Solidity.Correctness.Elab.Congruence
import Solidity.Syntax.Elab.Stmt

namespace Solidity.ElabAgree
open Solidity Semantics
variable (C : Contract) [FreshNames]

omit [FreshNames] in
/-- Whole-run agreement is equality of the complete scoped computation. -/
theorem Agree.eq {α : Type} {sc : ElabScope} {x y : ElabM α}
    (h : Agree sc x y) : x sc = y sc := by
  funext st m
  exact h st m

omit [FreshNames] in
/-- Agreement transports exactly the successful outputs in both directions. -/
theorem Agree.out_iff {α : Type} {sc : ElabScope} {x y : ElabM α}
    (h : Agree sc x y) (a : α) : Out sc x a ↔ Out sc y a := by
  unfold Out
  rw [h.eq]

omit [FreshNames] in
/-- The branch compares its own statements at the production reader update. -/
theorem elabBranchWith_agree (stmt stmt' : RawStmt → ElabM (SProg C))
    (sc : ElabScope) (ss : List RawStmt)
    (h : ∀ s ∈ ss, Agree { sc with top := false } (stmt s) (stmt' s)) :
    Agree sc (elabBranchWith C stmt ss) (elabBranchWith C stmt' ss) := by
  intro st m
  have hs := elabStmtsPWith_agree C stmt stmt' { sc with top := false } ss h st m
  change (do let ((P, s), n) ← elabStmtsPWith C stmt ss { sc with top := false } st m
             pure ((P, (st.1, s.2)), n)) =
    (do let ((P, s), n) ← elabStmtsPWith C stmt' ss { sc with top := false } st m
        pure ((P, (st.1, s.2)), n))
  rw [hs]

/-- Exactly the callback-free production selection prefix, including the
optional declaration and actual fresh capture. -/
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

/-- Whole-run agreement restricted to the actual successful selection. -/
theorem callValueWith_agree (branch branch' : List RawStmt → ElabM (SProg C))
    (rc rc' : PanicProducerRec C) (sc : ElabScope) (h : RawExpr)
    (args : List RawExpr) (res : Option (Var × PrimTy)) (resW : Nat) (resNew : Bool)
    (hn : ∀ g, Out sc (callValueSelect C h args res resW resNew) (.inl g) →
      Agree sc (do pure (← rc.elabCallRet g args res resW false false resNew false).1)
        (do pure (← rc'.elabCallRet g args res resW false false resNew false).1))
    (hb : ∀ ss Γ, Out sc (callValueSelect C h args res resW resNew) (.inr (ss, Γ)) →
      Agree sc (branch ss) (branch' ss)) :
    Agree sc (callValueWith C branch rc h args res resW resNew)
      (callValueWith C branch' rc' h args res resW resNew) := by
  intro st m
  rw [callValueWith_select C branch rc sc h args res resW resNew st m,
    callValueWith_select C branch' rc' sc h args res resW resNew st m]
  apply agree_bind (agree_refl _ _) ?_ st m
  intro selected ho
  cases selected with
  | inl g => exact hn g ho
  | inr out =>
    rcases out with ⟨ss, Γ⟩
    unfold callValueSelected
    apply agree_bind (hb ss Γ ho)
    intro P _
    exact agree_refl _ _

/-- The actual assembled record used by `knotF` and `elabRecV2`: this
supplies the `hv` invocation of `elabCallRetCore_agree` without a rank
assumption. Only statements in the successfully selected list are compared. -/
theorem callValue_callbacks_agree
    (H K : RawExpr → ElabM (SProg C × RawExpr))
    (S T : RawStmt → ElabM (SProg C)) (rc rc' : PanicProducerRec C)
    (sc : ElabScope) (h : RawExpr) (args : List RawExpr)
    (res : Option (Var × PrimTy)) (resW : Nat) (resNew : Bool)
    (hn : ∀ g, Out sc (callValueSelect C h args res resW resNew) (.inl g) →
      Agree sc (do pure (← rc.elabCallRet g args res resW false false resNew false).1)
        (do pure (← rc'.elabCallRet g args res resW false false resNew false).1))
    (hs : ∀ ss Γ, Out sc (callValueSelect C h args res resW resNew) (.inr (ss, Γ)) →
      ∀ s ∈ ss, Agree {sc with top := false} (S s) (T s)) :
    Agree sc
      ((elabRecWithProducers C (elabRecWithCallbacks C H S (@rc.elabCallRet))
        (panicProducerWithCallbacks C S (@rc.elabCallRet))).callValue h args res resW resNew)
      ((elabRecWithProducers C (elabRecWithCallbacks C K T (@rc'.elabCallRet))
        (panicProducerWithCallbacks C T (@rc'.elabCallRet))).callValue h args res resW resNew) := by
  apply callValueWith_agree
  · exact hn
  · intro ss Γ ho
    exact elabBranchWith_agree C S T sc ss (hs ss Γ ho)

/-- The exact `hv` premise, for the real assembled records and original
argument list, ready for `elabCallRetCore_agree`. -/
theorem callValue_callbacks_hv
    (H K : RawExpr → ElabM (SProg C × RawExpr))
    (S T : RawStmt → ElabM (SProg C)) (rc rc' : PanicProducerRec C)
    (sc : ElabScope) (args : List RawExpr)
    (res : Option (Var × PrimTy)) (resW : Nat) (resNew : Bool)
    (hn : ∀ h as, args = h :: as → ∀ g,
      Out sc (callValueSelect C h as res resW resNew) (.inl g) →
      Agree sc (do pure (← rc.elabCallRet g as res resW false false resNew false).1)
        (do pure (← rc'.elabCallRet g as res resW false false resNew false).1))
    (hs : ∀ h as, args = h :: as → ∀ ss Γ,
      Out sc (callValueSelect C h as res resW resNew) (.inr (ss, Γ)) →
      ∀ s ∈ ss, Agree {sc with top := false} (S s) (T s)) :
    let lhs := elabRecWithProducers C (elabRecWithCallbacks C H S (@rc.elabCallRet))
      (panicProducerWithCallbacks C S (@rc.elabCallRet))
    let rhs := elabRecWithProducers C (elabRecWithCallbacks C K T (@rc'.elabCallRet))
      (panicProducerWithCallbacks C T (@rc'.elabCallRet))
    ∀ h as, args = h :: as →
      Agree sc (lhs.callValue h as res resW resNew) (rhs.callValue h as res resW resNew) := by
  intro lhs rhs h as he
  exact callValue_callbacks_agree C H K S T rc rc' sc h as res resW resNew
    (hn h as he) (hs h as he)

end Solidity.ElabAgree

import Solidity.Correctness.Elab.CallValueCongruence

/-! Kernel-checked direct call and branch boundary equations, plus an evaluated
fresh-selection shape check. These checks make no external EVM claim. -/
namespace Solidity.Examples.ElabTotal.CallValueCongruence
open Solidity Semantics ElabAgree
variable (C : Contract) [FreshNames]

/-- The selected direct call preserves every argument and flag, observes only
its first result, and never invokes the deliberately failing branch. -/
example (rc : PanicProducerRec C) (d : FunDecl) (args : List RawExpr)
    (res : Option (Var × PrimTy)) (w : Nat) (new : Bool)
    (st : ECtx × Nat) (m : CallMemo) :
    callValueWith C (fun _ => throw "unexpected branch") rc (.name "chosen")
      args res w new {funs := [("chosen", d)]} st m =
    (do pure (← rc.elabCallRet "chosen" args res w false false new false).1)
      {funs := [("chosen", d)]} st m := by
  rw [callValueWith_eq_select]
  rfl

private def C0 : Contract := {vars := []}
private def locals : ECtx :=
  [("fp", .val .uint 256 [("#function(uint)returns(uint)", 0)])]
private def callee : RawExpr := .ternary (.bool true) (.name "fp") (.name "fp")

/- Runtime shape check of the actual generated selection; the agreement
proof above remains symbolic and kernel checked. -/
#guard match callValueSelect C0 callee [.num 7] (some (.user "out", .uint)) 17 true
    {funs := []} (locals, 3) {} with
  | .ok ((.inr ([.decl (.named ty) y (some _),
      .assign (.name target) (.call z [.num 7])], Γ), (Γ', k)), _) =>
    ty == "function(uint)returns(uint)" && y == "se3" && z == y &&
      target == "out" && k == 4 && Γ.length == 1 && Γ'.length == 2
  | _ => false

/-- The callback runs inside the actual branch reader; the branch restores
locals and keeps the fresh-counter and memo changes. -/
example (sc : ElabScope) (st : ECtx × Nat) (m : CallMemo) :
    elabBranchWith C (fun _ => do
      if (← read).top then throw "top escaped"
      set (([] : ECtx), st.2 + 3)
      modifyThe CallMemo fun n => {n with starts := ("branch", 9) :: n.starts}
      pure []) [.eval []] sc st m =
    .ok (([], (st.1, st.2 + 3)), {m with starts := ("branch", 9) :: m.starts}) := by rfl

/-- A branch failure propagates without restoring a fabricated successful state. -/
example (sc : ElabScope) (st : ECtx × Nat) (m : CallMemo) :
    elabBranchWith C (fun _ => throw "statement failed") [.eval []] sc st m =
      .error "statement failed" := by rfl

private def branchOnly (_ : RawStmt) : ElabM (SProg C) := do
  if (← read).top then throw "outside branch"
  pure []

/-- The actual `hv` premise admits callbacks that differ outside the branch
reader; no assumption about arbitrary emitted lists is required. -/
example (H K : RawExpr → ElabM (SProg C × RawExpr)) (rc : PanicProducerRec C)
    (sc : ElabScope) (args : List RawExpr) (res : Option (Var × PrimTy))
    (w : Nat) (new : Bool) :
    let lhs := elabRecWithProducers C (elabRecWithCallbacks C H (fun _ => pure []) (@rc.elabCallRet))
      (panicProducerWithCallbacks C (fun _ => pure []) (@rc.elabCallRet))
    let rhs := elabRecWithProducers C (elabRecWithCallbacks C K (branchOnly C) (@rc.elabCallRet))
      (panicProducerWithCallbacks C (branchOnly C) (@rc.elabCallRet))
    ∀ h as, args = h :: as →
      Agree sc (lhs.callValue h as res w new) (rhs.callValue h as res w new) := by
  apply callValue_callbacks_hv
  · intros; exact agree_refl _ _
  · intros; intro st m; rfl

end Solidity.Examples.ElabTotal.CallValueCongruence

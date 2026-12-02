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

private def unusedCallbacks : PanicProducerRec C0 :=
  panicProducerWithCallbacks C0 (fun _ => throw "unexpected statement hook")
    (fun _ _ _ _ _ _ _ _ => throw "unexpected direct call")

/-- Inspect only the actual generated statements, including the original callee.
The optional result declaration must already be visible inside the branch. -/
private def generatedStmt (new : Bool) (s : RawStmt) : ElabM (SProg C0) := do
  if (← read).top then throw "top escaped"
  let (Γ, k) ← get
  match new, Γ with
  | true, [("out", .val .uint 17 []),
      ("fp", .val .uint 256 [("#function(uint)returns(uint)", 0)])]
    | false, [("fp", .val .uint 256 [("#function(uint)returns(uint)", 0)])] => pure ()
  | _, _ => throw "wrong branch context"
  match s with
  | .decl (.named "function(uint)returns(uint)") "se3"
      (some (.ternary (.bool true) (.name "fp") (.name "fp"))) =>
    if k != 4 then throw "wrong capture position"
  | .assign (.name "out") (.call "se3" [.num 7]) =>
    if k != 7 then throw "wrong assignment position"
    set (([] : ECtx), k)
  | _ => throw "wrong generated statement"
  modify fun (Γ, k) => (Γ, k + 3)
  modifyThe CallMemo fun m => {m with starts := ("generated", 9) :: m.starts}
  pure []

/-- Full production runs exercise both optional-declaration cases, branch-local
scope, original capture, restored locals, fresh counter and memo effects. -/
private def generatedRun (new : Bool) : Bool :=
  match callValueWith C0 (elabBranchWith C0 (generatedStmt new)) unusedCallbacks
      callee [.num 7] (some (.user "out", .uint)) 17 new
      {funs := [], top := true} (locals, 3) {starts := [("seed", 2)]} with
  | .ok (([], ([("fp", .val .uint 256 [("#function(uint)returns(uint)", 0)])], 10)), m) =>
    m.starts == [("generated", 9), ("generated", 9), ("seed", 2)]
  | _ => false

#guard generatedRun true
#guard generatedRun false

/- Failure of a statement in the actually generated branch propagates. -/
#guard match callValueWith C0 (elabBranchWith C0 (fun _ => throw "generated failure"))
    unusedCallbacks callee [.num 7] (some (.user "out", .uint)) 17 true
    {funs := []} (locals, 3) {} with
  | .error "generated failure" => true
  | _ => false

private def externalC : Contract :=
  {vars := [], funs := [("g", {params := [], body := []})]}

/- The external-member alternative emits exactly its production singleton,
including the original failure branches, and runs it under the branch reader. -/
#guard match callValueWith externalC
    (elabBranchWith externalC (fun s => do
      if (← read).top then throw "top escaped"
      match s with
      | .tryCall (.env .selfAddress) "g" [] [] [] [.revert] none [.revert] [.revert] =>
        modify fun (_, k) => ([], k + 1)
        pure []
      | _ => throw "wrong singleton"))
    (panicProducerWithCallbacks externalC (fun _ => throw "unused statement")
      (fun _ _ _ _ _ _ _ _ => throw "unused direct call"))
    (.field (.name "this") "g") [] none 256 false
    {funs := [], top := true} (locals, 3) {} with
  | .ok (([], ([("fp", .val .uint 256 [("#function(uint)returns(uint)", 0)])], 4)), _) => true
  | _ => false

/-- A call-value consumer obtains complete computation equality and exactly the
same successful outputs from the whole-run agreement API. -/
example (branch branch' : List RawStmt → ElabM (SProg C))
    (rc rc' : PanicProducerRec C) (sc : ElabScope) (h : RawExpr)
    (args : List RawExpr) (res : Option (Var × PrimTy)) (w : Nat) (new : Bool)
    (ha : Agree sc (callValueWith C branch rc h args res w new)
      (callValueWith C branch' rc' h args res w new)) :
    (callValueWith C branch rc h args res w new) sc =
      (callValueWith C branch' rc' h args res w new) sc ∧
    ∀ P, Out sc (callValueWith C branch rc h args res w new) P ↔
      Out sc (callValueWith C branch' rc' h args res w new) P :=
  ⟨ha.eq, ha.out_iff⟩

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

/-- Complete transport for the actual assembled records follows from discharged
callback premises, including callbacks that differ outside the branch scope. -/
example (H K : RawExpr → ElabM (SProg C × RawExpr)) (rc : PanicProducerRec C)
    (sc : ElabScope) (h : RawExpr) (args : List RawExpr)
    (res : Option (Var × PrimTy)) (w : Nat) (new : Bool) :
    let lhs := elabRecWithProducers C (elabRecWithCallbacks C H (fun _ => pure []) (@rc.elabCallRet))
      (panicProducerWithCallbacks C (fun _ => pure []) (@rc.elabCallRet))
    let rhs := elabRecWithProducers C (elabRecWithCallbacks C K (branchOnly C) (@rc.elabCallRet))
      (panicProducerWithCallbacks C (branchOnly C) (@rc.elabCallRet))
    (lhs.callValue h args res w new) sc = (rhs.callValue h args res w new) sc ∧
      ∀ P, Out sc (lhs.callValue h args res w new) P ↔
        Out sc (rhs.callValue h args res w new) P := by
  have ha := callValue_callbacks_agree C H K (fun _ => pure []) (branchOnly C)
    rc rc sc h args res w new
    (by intros; exact agree_refl _ _)
    (by intros; intro st m; rfl)
  exact ⟨ha.eq, ha.out_iff⟩

end Solidity.Examples.ElabTotal.CallValueCongruence

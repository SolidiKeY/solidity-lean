import Solidity.Syntax.Elab.Stmt
import Solidity.Correctness.Elab.Congruence

/-! Whole-run and generated-input checks. Synthetic callbacks isolate this
helper's contract; these checks make no claim about external EVM execution. -/
namespace Solidity.Examples.ElabTotal.CallExternalDispatch
open Solidity ElabAgree
private def C0 : Contract := { vars := [] }
variable [FreshNames]

/-- Arity refusal precedes captures, return refusal, and every callback. -/
example (branch : List RawStmt → ElabM (SProg C0)) (sc : ElabScope)
    (st : ECtx × Nat) (m : CallMemo) :
    extDispatchWith C0 branch "h" "unused" ["uint"] ["uint", "uint"] [] none 256 false
      sc st m = .error "h takes 1 arguments, not 0" := by rfl

/-- Several returns refuse even with a successful branch. -/
example (sc : ElabScope) (st : ECtx × Nat) (m : CallMemo) :
    extDispatchWith C0 (fun _ => pure []) "h" "unused" [] ["uint", "uint"] [] none 256 false
      sc st m = .error "h(…): an external function value of several returns" := by rfl

/-- The empty native signature still allocates both receiver and selector;
restoration keeps the original locals and the callback's final counter/memo. -/
example (sc : ElabScope) (Γ : ECtx) (k : Nat) (m : CallMemo) :
    extDispatchWith C0 (fun _ => do
      modify fun (_, n) => ([], n + 7)
      pure []) "h" "unused" [] [] [] none 256 false sc (Γ,k) m =
      .ok ((([], (Γ,k+2+7))), m) := by rfl

/-- A generated branch error survives the prefix and prevents restoration
from manufacturing a successful result. -/
example (sc : ElabScope) (st : ECtx × Nat) (m : CallMemo) :
    extDispatchWith C0 (fun _ => throw "branch refusal") "h" "unused" [] [] [] none 256 false
      sc st m = .error "branch refusal" := by rfl

/-- The scoped branch callback observes `top = false`, restores context,
and retains its allocations. -/
example (sc : ElabScope) (Γ : ECtx) (k : Nat) (m : CallMemo) :
    elabBranchWith C0 (fun _ => do
      if (← read).top then throw "top leaked"
      modify fun (_, n) => ([], n + 3)
      pure []) [.revert] sc (Γ,k) m = .ok ((([], (Γ,k+3))), m) := by rfl

/-- Result declaration is visible to the callback, then removed; its width
is preserved and the fresh counter is not rolled back. -/
example (sc : ElabScope) (k : Nat) (m : CallMemo) :
    extDispatchWith C0 (fun _ => do
      let (Γ, _) ← get
      if Γ == [("answer", .val .uint 8)] then pure [] else throw "missing result")
      "h" "unused" [] [] [] (some (.user "answer", .uint)) 8 true
      sc ([],k) m = .ok ((([], ([],k+2))), m) := by rfl

/-- Member equations at the successful prefix suffice for statement callbacks. -/
example (sc : ElabScope) (h ty : String) (ps rs : List String) (args : List RawExpr)
    (res : Option (Var × PrimTy)) (w : Nat) (new : Bool)
    (stmt stmt' : RawStmt → ElabM (SProg C0))
    (hs : ∀ pre disp Γ0,
      Out sc (extDispatchPrefix C0 h ty ps rs args res w new) (pre,disp,Γ0) →
      ∀ s ∈ pre ++ disp, Agree {sc with top := false} (stmt s) (stmt' s)) :
    Agree sc (extDispatchWith C0 (elabBranchWith C0 stmt) h ty ps rs args res w new)
      (extDispatchWith C0 (elabBranchWith C0 stmt') h ty ps rs args res w new) := by
  apply extDispatchWith_agree
  intro pre disp Γ0 ho
  exact externalBranchWith_agree C0 stmt stmt' sc _ (hs pre disp Γ0 ho)

/-- The wrapper preserves a callback's updated memo as well as counter. -/
example (sc : ElabScope) (Γ : ECtx) (k : Nat) (m m' : CallMemo) :
    extDispatchWith C0 (fun _ _ st _ => .ok (([], ([], st.2 + 7)), m'))
      "h" "unused" [] [] [] none 256 false sc (Γ,k) m =
      .ok (([], (Γ,k+2+7)), m') := by rfl

private def selected (selector : Fin (2^32)) : FunDecl :=
  { params := [], body := [], sourceDecl := some { callable := .getter selector } }
private def CS : Contract := { vars := [], funs :=
  [("first", selected 11),
   ("skip", { params := [], body := [], sourceDecl := some {} }),
   ("second", selected 22)] }

/-- Source dispatch cleans only the receiver, keeps the raw quotient in
selector subtraction, filters the implementation entry, and retains candidate
order ahead of the selector fallback. All three captures survive the prefix. -/
private def sourceTree : Bool :=
  match extDispatchPrefix CS "h" (fnTyStr [] [] true) [] [] [] none 256 false
      { funs := [] } ([], 0) {} with
  | .ok (((pre, disp, Γ), (_, k)), _) =>
    match pre, disp with
    | [.decl (.named "uint") a (some (.binop .div (.name "h") _)),
       .decl (.named "uint") sl (some (.binop .sub (.name "h") (.binop .mul (.name raw) _))),
       .decl (.named "address") clean (some (.call "address" [.name input]))],
      [.ite (.binop .eqB (.name s1) (.num 11))
        [.tryCall (.name r1) "first" [] [] [] _ _ _ _]
        [.ite (.binop .eqB (.name s2) (.num 22))
          [.tryCall (.name r2) "second" [] [] [] _ _ _ _]
          [.tryCall (.name r3) "#selector" [.name s3] [] [] _ _ _ _]]] =>
        a == raw && a == input && sl == s1 && sl == s2 && sl == s3 &&
        clean == r1 && clean == r2 && clean == r3 && Γ.isEmpty && k == 3
    | _, _ => false
  | _ => false
#guard sourceTree

/-- Pure arguments remain expressions; the impure argument is captured once
before the fallback, after receiver and selector captures. -/
private def argumentTree : Bool :=
  match extDispatchPrefix C0 "h" "unused" ["uint", "uint"] []
      [.num 9, .call "effect" []] none 256 false { funs := [] } ([], 4) {} with
  | .ok (((pre, disp, _), (_, k)), _) =>
    match pre, disp with
    | [_, _, .decl (.named "uint") x (some (.call "effect" []))],
      [.tryCall _ "#selector" [_, .num 9, .name y] [] [] _ _ _ _] => x == y && k == 7
    | _, _ => false
  | _ => false
#guard argumentTree

/-- The branch may refuse lists of other lengths; only the generated three-member
list is evaluated. A scalar return contributes its own fresh capture. -/
example (sc : ElabScope) (Γ : ECtx) (k : Nat) (m : CallMemo) :
    extDispatchWith C0 (fun ss =>
      if ss.length == 3 then pure [] else throw "unreachable list")
      "h" "unused" [] ["uint"] [] none 256 false sc (Γ,k) m =
      .ok (([], (Γ,k+3)), m) := by rfl

end Solidity.Examples.ElabTotal.CallExternalDispatch

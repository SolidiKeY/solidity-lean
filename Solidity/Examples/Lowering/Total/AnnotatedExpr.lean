import Solidity.Correctness.Lowering.Total.Decode.AnnotatedExpr
namespace Solidity.Examples.Lowering.Total.AnnotatedExpr
open Solidity.Correctness.Lowering.Total
open Decode.RegisteredAnnotation CallSpellExt
/-- A registry may consume its arguments as data; it need not type or evaluate them. -/
private def dataEntry : CallSpelling :=
  ⟨"#data", fun _ => some (.lit (.bool true))⟩
/-- Wrapping and named order survive even beneath an opaque registered spelling. -/
private def rawArgs : List RawExpr :=
  [.binop .addW (.num 255) (.num 1), .named "S" ["b", "a"] [.bool true, .num 0]]
/-- The first argument has a distinct mode from both its sibling and the root. -/
private def registered (T : Decode.Tables) (Γ : Source.Ctx) :
    Registered T [dataEntry] Γ "#data" rawArgs .bool where
  entry := dataEntry
  selected := rfl
  source := .lit (.bool true)
  spelled := rfl
  typed := .bool true
  provenance := Tree.decorate (fun path => path != [0]) [] (.call "#data" rawArgs)
/-- No recursive decoding of the wrapping child is required by the actual registry. -/
example (T : Decode.Tables) (Γ : Source.Ctx) :
    Decode.Calls.expr T [dataEntry] (.call "#data" rawArgs) =
      some (Source.Syn.lit (.bool true)) := (registered T Γ).decode
/-- The raw tree retains the unchecked child even though the Source root is a literal. -/
example (T : Decode.Tables) (Γ : Source.Ctx) :
    ((registered T Γ).child ⟨0, by decide⟩).checked = false := by
  simp only [registered, Registered.child, Tree.child_decorate]
  exact Tree.checked_decorate _ _ _
/-- Its sibling independently retains checked mode. -/
example (T : Decode.Tables) (Γ : Source.Ctx) :
    ((registered T Γ).child ⟨1, by decide⟩).checked = true := by
  simp only [registered, Registered.child, Tree.child_decorate]
  exact Tree.checked_decorate _ _ _
/-- Original named argument order is not replaced by Source declaration order. -/
example : children (.named "S" ["b", "a"] [.bool true, .num 0]) =
    [.bool true, .num 0] := rfl
private def byte {E : Source.Env} {Γ : Source.RCtx} (b : Bool) : Source.RExpr E Γ (.int Source.IntTy.u8) :=
  if b then .conv (.const (Source.Q.ofInt 255)) (.inl (by rfl))
  else .conv (.const (Source.Q.ofInt 1)) (.inl (by rfl))
/-- The outer add wraps, while its nested subtraction and both conversions are checked. -/
example {E : Source.Env} {Γ : Source.RCtx} (G : Source.Glob E) (F : Source.Fr) :
    (Decode.AnnotatedExpr.Expr.mk
      (.binary .add (byte true) (.binary .sub (byte true) (byte false)) : Source.RExpr E Γ (.int Source.IntTy.u8))
      (fun path => !path.isEmpty)).eval G F 8 =
      pure (.val (Source.intWrap Source.IntTy.u8 253)) := by
  rcases G with ⟨prog, pipeline, fixed, balance, code, callee, timestamp⟩
  cases pipeline <;> rfl
/-- A wrapping parent must not suppress a checked child's arithmetic panic. -/
example {E : Source.Env} {Γ : Source.RCtx} (G : Source.Glob E) (F : Source.Fr) :
    (Decode.AnnotatedExpr.Expr.mk
      (.binary .add (byte true) (.binary .sub (byte false) (byte true)) : Source.RExpr E Γ (.int Source.IntTy.u8))
      (fun path => !path.isEmpty)).eval G F 8 =
      Source.EM.lift (Source.panic .arithmetic) := by
  rcases G with ⟨prog, pipeline, fixed, balance, code, callee, timestamp⟩
  cases pipeline <;> rfl
example {E Γ τ} (G : Source.Glob E) (F : Source.Fr) (n : Nat) (e : Source.RExpr E Γ τ) (p : Source.FailureExecution.RuntimePlan) (known : Bool) : Decode.AnnotatedExpr.evalE G F n (fun _ => F.checked) e p known = Source.evalE G F n e p known := (Decode.AnnotatedExpr.agreement n).expr G F e p known
end Solidity.Examples.Lowering.Total.AnnotatedExpr

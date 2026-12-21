import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulStmt.Steps
import Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.Nat
import Solidity.Correctness.Lowering.Total.Decode.Callee.Parameters

/-! Tuple-rooted scalar initializers in `uint256 x; bool b;`: the paren form `(e)` infers
from its child at predecessor fuel and is decided by the child's type; `()`, holes and
two-component tuples are refused at every scalar declaration. Source inference only. -/
namespace Solidity.Examples.Lowering.Total.SuccessfulExpr.ScalarInitializerChildInference.Tuple

open Source
open Solidity.Correctness.Lowering.Total
open Decode Decode.SuccessfulExpr.Capture
open Decode.SuccessfulExpr.Tuple (decode_empty_refused)
open Decode.SuccessfulExpr.ScalarInitializerChildInference.Tuple
open CallSpellExt

private def S : Source.Ctx := { env := ⟨[]⟩, scope := none, locals := [] }
private def L : List (String × STy) := [("x", .int IntTy.u256), ("b", .bool)]
private def u256 : ScalarKind := .integer IntTy.u256
private def decl (k : ScalarKind) (e : Syn .expr) : Syn .simple :=
  .declVar (.varDecl (.elem k.elem) none "z") (.some e)
private def x : Syn .expr := .ident "x"
private def b : Syn .expr := .ident "b"

/-- `(x)`: the child obligation holds at the root's predecessor fuel. -/
theorem x_child : ∃ d, ParenChild (S.at L) x (.int IntTy.u256) d := ⟨_, rfl⟩

/-- `(x)` is non-constant, so the root derivation is the child's own paren. -/
theorem x_paren : ∃ d, Typed.infer (S.at L) (paren x) = some ⟨.int IntTy.u256, .paren d⟩ :=
  ⟨_, (infer_paren_nonconst (Γ := S.at L) (a := x) rfl rfl).1⟩

/-- `uint256 z = (x);` is accepted at the declared head. -/
theorem x_uint_accepted : ∃ sd, StmtD.inferSimple S (k := .body) L (decl u256 (paren x)) =
    some ⟨("z", .int IntTy.u256) :: L, sd⟩ :=
  (paren_decl_result u256 S L "z" (a := x) (σ := .int IntTy.u256) rfl).accepted

/-- `bool z = (x);` is refused by the actual conversion check. -/
theorem x_bool_refused : StmtD.inferSimple S (k := .body) L (decl .boolean (paren x)) = none :=
  (paren_decl_result .boolean S L "z" (a := x) (σ := .int IntTy.u256) rfl).refused

/-- `bool z = (b);` is accepted. -/
theorem b_bool_accepted : ∃ sd, StmtD.inferSimple S (k := .body) L (decl .boolean (paren b)) =
    some ⟨("z", .bool) :: L, sd⟩ :=
  (paren_decl_result .boolean S L "z" (a := b) (σ := .bool) rfl).accepted

/-- `(1)`: a constant child gives the root the same constant type. -/
theorem one_const : ∃ w : Inferred (S.at L) (paren (.lit (.num (.dec 1 0 0)))),
    w.1 = .rational (NumLit.dec 1 0 0).value ∧
      Typed.infer (S.at L) (paren (.lit (.num (.dec 1 0 0)))) = some w := by
  obtain ⟨_, w, _, ty, root⟩ := infer_paren_const (Γ := S.at L)
    (a := .lit (.num (.dec 1 0 0))) (σ := .rational (NumLit.dec 1 0 0).value) rfl rfl
  exact ⟨w, ty, root⟩

/-- `uint256 z = (1);` is accepted through the constant branch. -/
theorem one_uint_accepted : ∃ sd, StmtD.inferSimple S (k := .body) L
    (decl u256 (paren (.lit (.num (.dec 1 0 0))))) = some ⟨("z", .int IntTy.u256) :: L, sd⟩ :=
  (paren_decl_result u256 S L "z" (a := .lit (.num (.dec 1 0 0))) (σ := .rational (NumLit.dec 1 0 0).value) rfl).accepted

/-- `(missing)`: a refused non-constant child refuses the root and the declaration. -/
theorem missing_refused : StmtD.inferSimple S (k := .body) L
    (decl u256 (paren (.ident "missing"))) = none :=
  decl_child_refused u256 S L "z" (infer_paren_none rfl rfl)

/-- `uint256 z = ();` -/
theorem empty_refused : StmtD.inferSimple S (k := .body) L (decl u256 (.tuple .none .nil)) = none :=
  decl_emptyHead_refused u256 S L "z" .nil

/-- `uint256 z = (, x);` -/
theorem leading_hole_refused : StmtD.inferSimple S (k := .body) L
    (decl u256 (.tuple .none (.cons (.some x) .nil))) = none :=
  decl_emptyHead_refused u256 S L "z" _

/-- `uint256 z = (x, );` is refused, and so is its root inference. -/
theorem trailing_hole_refused : StmtD.inferSimple S (k := .body) L
    (decl u256 (.tuple (.some x) (.cons .none .nil))) = none ∧
    Typed.infer (S.at L) (.tuple (.some x) (.cons .none .nil)) = none :=
  ⟨decl_multi_refused u256 S L "z" _ _ _, infer_trailing_hole x .nil⟩

/-- `uint256 z = (x, x);` and `bool z = (b, b);`: the tuple infers, the conversion refuses. -/
theorem pair_refused : StmtD.inferSimple S (k := .body) L
    (decl u256 (.tuple (.some x) (.cons (.some x) .nil))) = none ∧
    StmtD.inferSimple S (k := .body) L
      (decl .boolean (.tuple (.some b) (.cons (.some b) .nil))) = none :=
  ⟨decl_multi_refused u256 S L "z" _ _ _, decl_multi_refused .boolean S L "z" _ _ _⟩
#guard (Typed.infer (S.at L) (.tuple (.some x) (.cons (.some x) .nil))).isSome

variable (T : Tables) (R : Registry)

/-- `uint256 z = (x);` with `x` spelled canonically: raw `()` and `(x)` are refused by the
decoder while the singleton component and root inference hold. -/
theorem x_production : Calls.expr T R (.tuple []) = none ∧
    Calls.expr T R (.tuple [.name "x"]) = none ∧
    Calls.components T R [.name "x"] = some (.cons (.some x) .nil) ∧
    ∃ d, Typed.infer (S.at L) (paren x) = some ⟨.int IntTy.u256, d⟩ := by
  obtain ⟨_, c, dec, _, _, root, _⟩ := paren_child_inference (T := T) (R := R) u256 S L "z"
    (a := x) (σ := .int IntTy.u256) (.name "x") rfl
  exact ⟨decode_empty_refused, dec, c, root⟩

end Solidity.Examples.Lowering.Total.SuccessfulExpr.ScalarInitializerChildInference.Tuple

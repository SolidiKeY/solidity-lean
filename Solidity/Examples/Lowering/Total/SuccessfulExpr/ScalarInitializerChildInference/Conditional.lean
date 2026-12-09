import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.ScalarInitializerChildInference.Conditional

/-! Kernel-checked successes and refusals for conditional scalar initializers.
Child equations are discharged by computation at the production fuel; these
check Source inference and producer spelling, not runtime or EVM behaviour. -/
namespace Solidity.Examples.Lowering.Total.SuccessfulExpr.ScalarInitializerChildInference.Conditional

open Source
open Solidity.Correctness.Lowering.Total
open Decode Decode.SuccessfulExpr Decode.SuccessfulExpr.ScalarInitializerChildInference.Conditional
open CallSpellExt

private def S : Source.Ctx := { env := ⟨[]⟩, scope := none, locals := [] }
private def L : List (String × STy) := [("x", .int IntTy.u256), ("b", .bool), ("y", .int IntTy.u8)]
private abbrev Γ : Source.Ctx := S.at L
private def b : Syn .expr := .ident "b"
private def x : Syn .expr := .ident "x"
private def y : Syn .expr := .ident "y"
private def u256 : Source.Elem := (Capture.ScalarKind.integer IntTy.u256).elem

/-- The raw ternary's carrier spelling is the canonical `.cond` of its children. -/
example {T R C} : ∃ sc sa sb, Syn.cond b x (num 1) = .cond sc sa sb ∧
    Nonempty (Input T R C (.name "b") sc) ∧ Nonempty (Input T R C (.name "x") sa) ∧
    Nonempty (Input T R C (.num 1) sb) :=
  spelling C (.existing (.ternary (.name "b") (.name "x") (.num 1)))

-- Typed branches: either branch may be selected at run time; inference is the same.
example : ∃ d, Typed.infer Γ (.cond b x x) = some ⟨.int IntTy.u256, d⟩ :=
  ⟨_, infer_cond rfl rfl rfl rfl⟩
example : ∃ d, Typed.infer Γ (.cond (.lit (.bool true)) x y) = some ⟨.int IntTy.u256, d⟩ :=
  ⟨_, infer_cond rfl rfl rfl rfl⟩
example : ∃ d, Typed.infer Γ (.cond (.lit (.bool false)) y x) = some ⟨.int IntTy.u256, d⟩ :=
  ⟨_, infer_cond rfl rfl rfl rfl⟩

-- Mixed literal and typed branches: the literal's mobile type joins the typed branch.
example : ∃ d, Typed.infer Γ (.cond b x (num 1)) = some ⟨.int IntTy.u256, d⟩ :=
  ⟨_, infer_cond rfl rfl rfl rfl⟩
example : ∃ d, Typed.infer Γ (.cond b (num 300) y) = some ⟨.int ⟨false, 16, by decide⟩, d⟩ :=
  ⟨_, infer_cond rfl rfl rfl rfl⟩
-- Two literals: both rational branches become mobile before unification.
example : ∃ d, Typed.infer Γ (.cond b (num 1) (num 300)) = some ⟨.int ⟨false, 16, by decide⟩, d⟩ :=
  ⟨_, infer_cond rfl rfl rfl rfl⟩

-- The declaration `uint256 z = b ? y : 1` converts the common type implicitly.
example : ∃ sd, StmtD.inferSimple S (k := .body) L
    (.declVar (.varDecl (.elem u256) none "z") (.some (.cond b y (num 1)))) =
      some ⟨("z", .int IntTy.u256) :: L, sd⟩ :=
  ⟨_, (decl_cond S L "z" rfl rfl (τ := .int IntTy.u8) rfl rfl rfl rfl).1 rfl⟩
-- `uint8 z = b ? x : 1` is refused: the common type uint256 does not narrow.
example : StmtD.inferSimple S (k := .body) L
    (.declVar (.varDecl (.elem (Capture.ScalarKind.integer IntTy.u8).elem) none "z")
      (.some (.cond b x (num 1)))) = none :=
  (decl_cond S L "z" rfl rfl (τ := .int IntTy.u256) rfl rfl rfl rfl).2 rfl

-- Refusals: a non-boolean test, a failing test, and branches with no common type.
example : Typed.infer Γ (.cond x x x) = none :=
  inferN_cond_nonbool (σ := .int IntTy.u256) rfl (by decide)
example : Typed.infer Γ (.cond (.ident "missing") x x) = none :=
  inferN_cond_test_refused rfl
example : Typed.infer Γ (.cond b x (.ident "missing")) = none :=
  inferN_cond_no_refused rfl rfl rfl
example : Typed.infer Γ (.cond b x b) = none :=
  inferN_cond_no_common rfl rfl rfl rfl
-- A negative literal has a signed mobile type, which does not unify with uint256.
example : Typed.infer Γ (.cond b x (.unaryPrefix .neg (num 1))) = none :=
  inferN_cond_no_common rfl rfl rfl rfl

end Solidity.Examples.Lowering.Total.SuccessfulExpr.ScalarInitializerChildInference.Conditional

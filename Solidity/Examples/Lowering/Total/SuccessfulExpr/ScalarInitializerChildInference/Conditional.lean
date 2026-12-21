import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulStmt.Steps
import Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.Nat
import Solidity.Correctness.Lowering.Total.Decode.Callee.Parameters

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

example : Typed.infer Γ (.cond b (.ident "missing") x) = none :=
  inferN_cond_yes_refused rfl rfl

/-- Every successful producer capture of `b ? x : 1` keeps the memo, and Source infers
its canonical spelling at the production fuel as `uint256`. -/
example [FreshNames] {T : Tables} {R : Registry} {C : Contract} {scope locals next memo out locals' next' memo'}
    (run : captureExpr C (.ternary (.name "b") (.name "x") (.num 1)) scope (locals, next) memo =
      .ok ((out, (locals', next')), memo')) :
    memo' = memo ∧ ∃ d, Typed.infer Γ (.cond b x (num 1)) = some ⟨.int IntTy.u256, d⟩ := by
  obtain ⟨hm, _, _, sc, sa, sb, eq, _, _, _, infer⟩ := capture_cond (T := T) (R := R) C S L
    (.existing (.ternary (.name "b") (.name "x") (.num 1))) run
  cases eq
  exact ⟨hm, _, infer rfl rfl rfl rfl⟩

/-- In a checked `c ? a : b` whose first branch is unchecked, the annotated tree keeps the
checked root and test and the unchecked branch below its two conversions. -/
example {sc sa sb : Syn .expr} {τa τb τ : STy} (dc : Typed Γ sc .bool) (da : Typed Γ sa τa)
    (db : Typed Γ sb τb) (common : STy.common? Γ.isBase Γ.mapFree τa.mobile τb.mobile = some τ) :
    ∃ built : AnnotatedExpr.Expr Γ.env Γ.tys τ, built.erase = (Typed.cond dc da db common).toR ∧
      built.mode [] = true ∧ built.mode [0] = true ∧ built.mode [1, 0, 0] = false ∧
      built.mode [2, 0, 0] = true := by
  obtain ⟨erase, _, _, _, root, test, yes, no, _⟩ :=
    annotated_cond dc da db common (fun _ => true) (fun _ => false) (fun _ => true) true
  exact ⟨_, erase, root, test [], yes [], no []⟩

end Solidity.Examples.Lowering.Total.SuccessfulExpr.ScalarInitializerChildInference.Conditional

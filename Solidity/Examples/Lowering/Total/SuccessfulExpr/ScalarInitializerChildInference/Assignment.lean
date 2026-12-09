import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.ScalarInitializerChildInference.Assignment

/-! Kernel-checked successes and refusals for scalar initializers rooted in an assignment
expression. Child equations are discharged by computation at the production fuel; these check
Source inference, producer spelling and annotation modes, not runtime or EVM behaviour. -/
namespace Solidity.Examples.Lowering.Total.SuccessfulExpr.ScalarInitializerChildInference.Assignment

open Source
open Solidity.Correctness.Lowering.Total
open Decode Decode.SuccessfulExpr Decode.SuccessfulExpr.ScalarInitializerChildInference.Assignment
open CallSpellExt

private def S : Source.Ctx := { env := ⟨[]⟩, scope := none, locals := [] }
private def L : List (String × STy) := [("x", .int IntTy.u256), ("b", .bool), ("y", .int IntTy.u8)]
private abbrev Γ : Source.Ctx := S.at L
private def b : Syn .expr := .ident "b"
private def x : Syn .expr := .ident "x"
private def y : Syn .expr := .ident "y"
private abbrev u256 : STy := .int IntTy.u256
private abbrev u8 : STy := .int IntTy.u8

/-! Canonical spellings of the raw roots. -/
example {T R C} : ∃ sa sb, Syn.assign .assign x y = .assign .assign sa sb ∧
    Nonempty (Input T R C (.name "x") sa) ∧ Nonempty (Input T R C (.name "y") sb) :=
  spelling_assign C (.existing (.assign (.name "x") (.name "y")))
example {T R C} : ∃ f sa sb, Decode.assignOp .add = some f ∧ Syn.assign .add x y = .assign f sa sb ∧
    Nonempty (Input T R C (.name "x") sa) ∧ Nonempty (Input T R C (.name "y") sb) :=
  spelling_compound C (.existing (.opAssign rfl (.name "x") (.name "y")))
/-- Unchecked `x += y`, as the producer expands it: the value keeps the wrapping tag's spelling. -/
example {T R C} : ∃ sa sa₂ sb, WrapOp.add.assignSyntax x y = .assign .assign sa (WrapOp.add.syntax sa₂ sb) ∧
    Nonempty (Input T R C (.name "x") sa) ∧ Nonempty (Input T R C (.name "x") sa₂) ∧
    Nonempty (Input T R C (.name "y") sb) :=
  spelling_wrapping C .add
    (WrappingAssign.expanded_input ⟨.existing (.name "x"), .existing (.name "y")⟩)
example {T R C} : ∃ sa, Syn.unarySuffix .inc x = stepSyntax .postInc sa ∧
    Nonempty (Input T R C (.name "x") sa) :=
  spelling_step C (.postInc (.existing (.name "x")))
/-- Refusal: no carrier spells unchecked `x += y` as a compound assignment. -/
example {T R C s} (input : Input T R C (.opAssign .addW (.name "x") (.name "y")) s) : False :=
  spelling_compound_wrapping_refused C .add input

/-! Successes at the production fuel. -/
-- `x = y`: uint8 converts to the target; the assignment has the target type.
example : ∃ d, Typed.infer Γ (.assign .assign x y) = some ⟨u256, d⟩ :=
  ⟨_, infer_assign (τ := u256) (σ := u8) rfl rfl rfl rfl⟩
-- `x = 7`: a literal value keeps its rational type below the conversion.
example : ∃ d, Typed.infer Γ (.assign .assign x (num 7)) = some ⟨u256, d⟩ :=
  ⟨_, infer_assign (τ := u256) (σ := .rational 7) rfl rfl rfl rfl⟩
-- `x += y`, `x <<= y`, `y *= 2`: each operator's own fit check.
example : ∃ d, Typed.infer Γ (.assign .add x y) = some ⟨u256, d⟩ :=
  ⟨_, infer_compound .add (by decide) (τ := u256) (σ := u8) rfl rfl rfl⟩
example : ∃ d, Typed.infer Γ (.assign .shl x y) = some ⟨u256, d⟩ :=
  ⟨_, infer_compound .shl (by decide) (τ := u256) (σ := u8) rfl rfl rfl⟩
example : ∃ d, Typed.infer Γ (.assign .mul y (num 2)) = some ⟨u8, d⟩ :=
  ⟨_, infer_compound .mul (by decide) (τ := u8) (σ := .rational 2) rfl rfl rfl⟩
/-- Unchecked `x += y`: the expanded wrapping value is inferred from both operand reads. -/
example : ∃ l d converts allowed, Typed.infer Γ (WrapOp.add.assignSyntax x y) =
    some ⟨u256, .assign l d converts allowed⟩ :=
  let ⟨d, h⟩ := infer_wrapping .add (by decide) (τ := u256) (τa := u256) (σ := u8) (υ := u256)
    rfl rfl rfl rfl rfl rfl rfl rfl
  ⟨_, d, _, _, h⟩
-- Unchecked `y *= y` and `x **= y`.
example : ∃ l d converts allowed, Typed.infer Γ (WrapOp.mul.assignSyntax y y) =
    some ⟨u8, .assign l d converts allowed⟩ :=
  let ⟨d, h⟩ := infer_wrapping .mul (by decide) (τ := u8) (τa := u8) (σ := u8) (υ := u8)
    rfl rfl rfl rfl rfl rfl rfl rfl
  ⟨_, d, _, _, h⟩
example : ∃ d, Typed.infer Γ (WrapOp.pow.assignSyntax x y) = some ⟨u256, d⟩ :=
  ⟨_, infer_wrapping_pow (τ := u256) (σ := u8) rfl rfl rfl rfl rfl rfl rfl rfl⟩
/-- Suffix increment `x++`, and the other three kinds. -/
example : ∃ l, Typed.infer Γ (.unarySuffix .inc x) = some ⟨u256, stepTyped .postInc l rfl⟩ :=
  ⟨_, infer_step .postInc (τ := u256) rfl rfl⟩
example : ∃ d, Typed.infer Γ (.unarySuffix .dec y) = some ⟨u8, d⟩ :=
  ⟨_, infer_step .postDec (τ := u8) rfl rfl⟩
example : ∃ d, Typed.infer Γ (.unaryPrefix .inc x) = some ⟨u256, d⟩ :=
  ⟨_, infer_step .preInc (τ := u256) rfl rfl⟩
example : ∃ d, Typed.infer Γ (.unaryPrefix .dec x) = some ⟨u256, d⟩ :=
  ⟨_, infer_step .preDec (τ := u256) rfl rfl⟩

/-- `uint256 z = (x = y)` reads the assignment root through its production equation. -/
example : ∃ sd, StmtD.inferSimple S (k := .body) L
    (.declVar (.varDecl (.elem (Capture.ScalarKind.integer IntTy.u256).elem) none "z")
      (.some (.assign .assign x y))) = some ⟨("z", u256) :: L, sd⟩ :=
  (Capture.ScalarKind.integer IntTy.u256).infer_decl S L "z"
    (infer_assign (τ := u256) (σ := u8) rfl rfl rfl rfl)
/-- `uint8 z = x++` is refused by the declared-type conversion, not by the root. -/
example : StmtD.inferSimple S (k := .body) L
    (.declVar (.varDecl (.elem (Capture.ScalarKind.integer IntTy.u8).elem) none "z")
      (.some (.unarySuffix .inc x))) = none :=
  Capture.infer_declInit_conversion_refused S L "z" rfl rfl
    (infer_step .postInc (τ := u256) rfl rfl) rfl

/-! Refusals. -/
-- An unresolved or non-lvalue target, and an unresolved value.
example : Typed.infer Γ (.assign .assign (.ident "missing") x) = none := inferN_target_refused _ rfl
example : Typed.infer Γ (.assign .add (num 1) x) = none := inferN_target_refused _ rfl
example : Typed.infer Γ (.assign .sub x (.ident "missing")) = none :=
  inferN_value_refused _ (τ := u256) rfl rfl
-- `y = x`: uint256 neither converts to uint8 nor copies into it.
example : Typed.infer Γ (.assign .assign y x) = none :=
  inferN_assign_unconvertible (τ := u8) (σ := u256) rfl rfl rfl rfl
-- `y += x` and `x += b`: the original compound refusal.
example : Typed.infer Γ (.assign .add y x) = none :=
  inferN_compound_refused .add (by decide) (τ := u8) (σ := u256) rfl rfl rfl
example : Typed.infer Γ (.assign .add x b) = none :=
  inferN_compound_refused .add (by decide) (τ := u256) (σ := .bool) rfl rfl rfl
-- `b++`, `--b` and `missing++`.
example : Typed.infer Γ (.unarySuffix .inc b) = none := inferN_step_refused .postInc (τ := .bool) rfl rfl
example : Typed.infer Γ (.unaryPrefix .dec b) = none := inferN_step_refused .preDec (τ := .bool) rfl rfl
example : Typed.infer Γ (.unarySuffix .inc (.ident "missing")) = none :=
  inferN_step_target_refused .postInc rfl

/-- Every successful capture of the raw `x++` keeps the memo, and Source infers its canonical
suffix spelling at the production fuel as `uint256`. -/
example [FreshNames] {T : Tables} {R : Registry} {C : Contract}
    {scope locals next memo out locals' next' memo'}
    (run : captureExpr C (.incDec .postInc (.name "x")) scope (locals, next) memo =
      .ok ((out, (locals', next')), memo')) :
    memo' = memo ∧ ∃ d, Typed.infer Γ (.unarySuffix .inc x) = some ⟨u256, d⟩ := by
  obtain ⟨⟨hm, _, _⟩, sa, eq, _, infer⟩ := capture_step (T := T) (R := R) C S L
    (.postInc (.existing (.name "x"))) run
  cases eq
  exact ⟨hm, _, infer (τ := u256) rfl rfl⟩

/-- An unchecked compound under a checked target index and an unchecked value: the annotated
node keeps its own flag and each child's modes. -/
example {a v : Syn .expr} {τ σ : STy} (l : LVal Γ a τ) (d : Typed Γ v σ)
    (fits : AssignOp.add.fits Γ.isBase Γ.mapFree σ τ = true) :
    ∃ built : AnnotatedExpr.Expr Γ.env Γ.tys τ, built.erase = (Typed.compound l d fits).toR ∧
      built.mode [] = false ∧ built.mode [0, 1] = true ∧ built.mode [1] = false := by
  obtain ⟨erase, _, root, target, value⟩ :=
    (annotated_value_slot l d (fun _ => true) (fun _ => false) false).2 .add fits
  exact ⟨_, erase, root, target [1], value []⟩

/-- Suffix increment returns the old value after writing the new one, in the node's own mode. -/
example {a : Syn .expr} {τ : STy} (l : LVal Γ a τ) (numeric : τ.isNumeric = true)
    (G : Source.Glob Γ.env) (F : Source.Fr) (n : Nat) :
    ∃ built : AnnotatedExpr.Expr Γ.env Γ.tys τ,
      built.erase = (stepTyped .postInc l numeric).toR ∧
      built.eval G F (n + 1) none true = Source.withLibraryCalldata true τ (do
        let loc ← Source.evalLoc G {F with checked := false} n (fun _ => false) l.toR none true
        let old ← Source.readLoc {F with checked := false} loc
        let new ← Source.EM.lift (Source.incDecVal false true old)
        Source.writeLoc {F with checked := false} n loc new
        pure (.val old)) := by
  obtain ⟨erase, _, _, eval⟩ := annotated_step .postInc l numeric (fun _ => false) false
  exact ⟨_, erase, eval G F n none true⟩

end Solidity.Examples.Lowering.Total.SuccessfulExpr.ScalarInitializerChildInference.Assignment

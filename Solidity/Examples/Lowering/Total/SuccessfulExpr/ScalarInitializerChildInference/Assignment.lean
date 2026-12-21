import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulStmt.Steps
import Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.Nat
import Solidity.Correctness.Lowering.Total.Decode.Callee.Parameters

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
/-- Unchecked `x += y`, as the producer expands it: the value keeps the wrapping tag's spelling. -/
example {T R C} : ∃ sa sa₂ sb, WrapOp.add.assignSyntax x y = wrapped .add sa sa₂ sb ∧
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
-- `x += y`: the operator's own fit check.
example : ∃ d, Typed.infer Γ (.assign .add x y) = some ⟨u256, d⟩ :=
  ⟨_, infer_compound .add (by decide) (τ := u256) (σ := u8) rfl rfl rfl⟩
/-- Unchecked `x += y`: the expanded wrapping value is inferred from both operand reads. -/
example : ∃ d, Typed.infer Γ (WrapOp.add.assignSyntax x y) = some ⟨u256, d⟩ :=
  let ⟨_, h⟩ := infer_wrapping .add (by decide) (τ := u256) (τa := u256) (σ := u8) (υ := u256)
    rfl rfl rfl rfl rfl rfl rfl rfl
  ⟨_, h⟩
-- Unchecked `x **= y`, and `x += 2` over a parenthesized target spelling of the read.
example : ∃ d, Typed.infer Γ (WrapOp.pow.assignSyntax x y) = some ⟨u256, d⟩ :=
  ⟨_, infer_wrapping_pow (τ := u256) (τa := u256) (σ := u8) rfl rfl rfl rfl rfl rfl rfl rfl⟩
example : ∃ d, Typed.infer Γ (wrapped .add x (.tuple (.some x) .nil) (num 2)) = some ⟨u256, d⟩ :=
  let ⟨_, h⟩ := infer_wrapping .add (by decide) (τ := u256) (τa := u256) (υ := u256)
    rfl rfl rfl rfl rfl rfl rfl rfl
  ⟨_, h⟩
-- Unchecked `x = 1 + 2`: the folded value keeps the constant-first branch.
example : ∃ d, Typed.infer Γ (wrapped .add x (num 1) (num 2)) = some ⟨u256, d⟩ :=
  let ⟨_, h⟩ := infer_wrapping_const .add (τ := u256) rfl rfl rfl rfl
  ⟨_, h⟩
/-- Suffix increment `x++`, then prefix `--y`. -/
example : ∃ l, Typed.infer Γ (.unarySuffix .inc x) = some ⟨u256, stepTyped .postInc l rfl⟩ :=
  ⟨_, infer_step .postInc (τ := u256) rfl rfl⟩
example : ∃ d, Typed.infer Γ (.unaryPrefix .dec y) = some ⟨u8, d⟩ :=
  ⟨_, infer_step .preDec (τ := u8) rfl rfl⟩

/-- `uint256 z = (x = y)` reads the assignment root through its production equation. -/
example : ∃ sd, StmtD.inferSimple S (k := .body) L
    (.declVar (.varDecl (.elem (Capture.ScalarKind.integer IntTy.u256).elem) none "z")
      (.some (.assign .assign x y))) = some ⟨("z", u256) :: L, sd⟩ :=
  (Capture.ScalarKind.integer IntTy.u256).infer_decl S L "z"
    (infer_assign (τ := u256) (σ := u8) rfl rfl rfl rfl)

/-! Refusals. -/
-- An unresolved target, and an unresolved value.
example : Typed.infer Γ (.assign .assign (.ident "missing") x) = none := inferN_target_refused _ rfl
example : Typed.infer Γ (.assign .sub x (.ident "missing")) = none :=
  inferN_value_refused _ (τ := u256) rfl rfl
-- `y = x`: uint256 neither converts to uint8 nor copies into it.
example : Typed.infer Γ (.assign .assign y x) = none :=
  inferN_assign_unconvertible (τ := u8) (σ := u256) rfl rfl rfl rfl
-- `y += x`: the original compound refusal.
example : Typed.infer Γ (.assign .add y x) = none :=
  inferN_compound_refused .add (by decide) (τ := u8) (σ := u256) rfl rfl rfl
-- `b++` and `missing++`.
example : Typed.infer Γ (.unarySuffix .inc b) = none := inferN_step_refused .postInc (τ := .bool) rfl rfl
example : Typed.infer Γ (.unarySuffix .inc (.ident "missing")) = none :=
  inferN_step_target_refused .postInc rfl

/-- Storage copy is accepted, and a convertible mapping assignment refused, from any child
equations with those verdicts. -/
example {a v : Syn .expr} {τ σ : STy} {l : LVal Γ a τ} {d : Typed Γ v σ}
    (target : LVal.inferN (fuel (.assign .assign a v)) Γ a = some ⟨τ, l⟩)
    (value : Typed.inferN (fuel (.assign .assign a v)) Γ v = some ⟨σ, d⟩) :
    (σ.implicit Γ.isBase Γ.mapFree τ = false → σ.copiesTo τ = true → Γ.namesLocal a = false →
      (Typed.infer Γ (.assign .assign a v)).isSome = true) ∧
    (σ.implicit Γ.isBase Γ.mapFree τ = true → Γ.assignRefused τ a = true →
      Typed.infer Γ (.assign .assign a v) = none) :=
  ⟨fun h c s => by rw [infer_assignCopy target value h c s]; rfl,
    fun h r => inferN_assign_mapping_refused target value h r⟩

/-- Every successful hoist of a folded `x += y` leaves the target `x` as its residual. -/
example [FreshNames] {T : Tables} {R : Registry} {C : Contract} {rc : ElabRec C} {e sc st st' m m' out}
    (folded : e.foldConst = .ok (.opAssign .add (.name "x") (.name "y")))
    (run : hoistWith C rc e sc st m = .ok ((out, st'), m')) : out.2 = .name "x" :=
  (hoist_compound (T := T) (R := R) C S L rc folded
    (.existing (.opAssign rfl (.name "x") (.name "y"))) run).2.1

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

/-- A checked assignment of an unchecked value: the inserted conversion takes the root's mode. -/
example {a v : Syn .expr} {τ σ : STy} (l : LVal Γ a τ) (d : Typed Γ v σ)
    (converts : σ.implicit Γ.isBase Γ.mapFree τ = true) (allowed : Γ.assignRefused τ a = false) :
    ∃ built : AnnotatedExpr.Expr Γ.env Γ.tys τ, built.erase = (Typed.assign l d converts allowed).toR ∧
      built.mode [1] = true ∧ built.mode [1, 0] = false := by
  obtain ⟨erase, _, _, conversion, _, value, _⟩ :=
    annotated_assign l d converts allowed (fun _ => true) (fun _ => false) true
  exact ⟨_, erase, conversion, value []⟩

/-- Suffix increment returns the old value after writing the new one, in the node's own mode. -/
example {a : Syn .expr} {τ : STy} (l : LVal Γ a τ) (numeric : τ.isNumeric = true)
    (G : Source.Glob Γ.env) (F : Source.Fr) (n : Nat) :
    ∃ built : AnnotatedExpr.Expr Γ.env Γ.tys τ,
      built.erase = (stepTyped .postInc l numeric).toR ∧
      built.eval G F (n + 1) none true = Source.withLibraryCalldata true τ (do
        let loc ← (AnnotatedExpr.LValue.mk l.toR fun _ => false).eval G {F with checked := false} n none true
        let old ← Source.readLoc {F with checked := false} loc
        let new ← Source.EM.lift (Source.incDecVal false true old)
        Source.writeLoc {F with checked := false} n loc new
        pure (.val old)) := by
  obtain ⟨erase, _, _, eval⟩ := annotated_step .postInc l numeric (fun _ => false) false
  exact ⟨_, erase, eval G F n none true⟩

end Solidity.Examples.Lowering.Total.SuccessfulExpr.ScalarInitializerChildInference.Assignment

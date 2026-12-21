import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr
import Solidity.Correctness.Lowering.Total.CalleeInference.Dispatch
import Solidity.Correctness.Lowering.Total.CalleeSelection
import Solidity.Correctness.Lowering.Total.ArithmeticInference.Steps
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulStmt.Steps
import Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.Nat

/-! Kernel-checked scalar initializers over `uint8 x; uint16 y; int8 i; bool c;`: one success
and one Source refusal per root family, mixed widths, literal operands, nesting by induction,
operand modes and the declaration verdicts read at production fuel. -/
namespace Solidity.Examples.Lowering.Total.SuccessfulExpr.ScalarInitializerChildInference.Arithmetic
open Source
open Solidity.Correctness.Lowering.Total
open Decode.SuccessfulExpr.ScalarInitializerChildInference Decode.SuccessfulExpr.Capture
open Decode.SuccessfulExpr.Normalize ArithmeticInference

private def S : Source.Ctx := { env := ⟨[]⟩, scope := none, locals := [] }
private def u8 : STy := .int IntTy.u8
private def u16 : STy := .int ⟨false, 16, by decide⟩
private def i8 : STy := .int ⟨true, 8, by decide⟩
private def L : List (String × STy) := [("x", u8), ("y", u16), ("i", i8), ("c", .bool)]
private abbrev Γ : Source.Ctx := S.at L

private def x : Syn .expr := .ident "x"
private def y : Syn .expr := .ident "y"
private def i : Syn .expr := .ident "i"
private def c : Syn .expr := .ident "c"
private def one : Syn .expr := Decode.num 1
private def dx : Typed Γ x u8 := ((Typed.inferN 2 Γ x).get (by rfl)).2
private def dy : Typed Γ y u16 := ((Typed.inferN 2 Γ y).get (by rfl)).2
private def di : Typed Γ i i8 := ((Typed.inferN 2 Γ i).get (by rfl)).2
private def dc : Typed Γ c .bool := ((Typed.inferN 2 Γ c).get (by rfl)).2
private def d1 : Typed Γ one (.rational (Q.ofInt 1)) := ((Typed.inferN 2 Γ one).get (by rfl)).2

private theorem leaf {a : Syn .expr} {τ : STy} {d : Typed Γ a τ} (size : a.nodes.length = 1)
    (step : ∀ n, Typed.inferN (n + 1) Γ a = some ⟨τ, d⟩) : Operand Γ a τ d := fun m bound => by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  exact step n
private theorem ox : Operand Γ x u8 dx := leaf rfl fun _ => rfl
private theorem oy : Operand Γ y u16 dy := leaf rfl fun _ => rfl
private theorem oi : Operand Γ i i8 di := leaf rfl fun _ => rfl
private theorem oc : Operand Γ c .bool dc := leaf rfl fun _ => rfl
private theorem o1 : Operand Γ one _ d1 := leaf rfl fun _ => rfl

/-! Arithmetic: mixed widths meet at the wider type; `bool + uint8` has no common type and
`x / 0` has a constant zero divisor. -/
private def sum : Syn .expr := .addSub .add x y
theorem sum_operand : Operand Γ sum u16 (.arith rfl dx dy rfl rfl rfl) :=
  .binary rfl ox oy fun _ l r => inferN_arith rfl rfl l r rfl rfl rfl
theorem mismatch : Typed.infer Γ (.addSub .add c x) = none :=
  inferN_binary_refused (k := .arith) (r := .incompatible) rfl rfl rfl
    (oc _ (by decide)) (ox _ (by decide)) rfl
example : Typed.infer Γ (.mulDivMod .div x (Decode.num 0)) = none :=
  inferN_binary_refused (k := .arith) (r := .zeroDivisor) (τb := .rational (Q.ofInt 0))
    (db := .const rfl rfl rfl) rfl rfl rfl (ox _ (by decide)) rfl rfl

/-! Comparison: ordered and equality roots, a constant pair, and an unordered operand type. -/
example : Typed.infer Γ (.order .lt x y) =
    some ⟨.bool, comparisonTyped false (da := dx) (db := dy) rfl rfl rfl⟩ :=
  (Operand.binary rfl ox oy fun _ l r => inferN_compare false rfl rfl rfl l r rfl rfl).infer
example : Typed.infer Γ (.order .lt one (Decode.num 2)) =
    some ⟨.bool, comparisonConstTyped false rfl rfl rfl⟩ := inferN_compare_const false rfl rfl rfl rfl
example : Typed.infer Γ (.order .lt c c) = none :=
  inferN_binary_refused (k := .order) (r := .incompatible) rfl rfl rfl
    (oc _ (by decide)) (oc _ (by decide)) rfl

/-! Bitwise: integers at the common width; `bool` has no bits. -/
example : Typed.infer Γ (.bitAnd x y) = some ⟨u16, .bit rfl dx dy rfl rfl⟩ :=
  (Operand.binary rfl ox oy fun _ l r => inferN_bit rfl rfl l r rfl rfl).infer
example : Typed.infer Γ (.bitOr c c) = none :=
  inferN_binary_refused (k := .bit) (r := .incompatible) rfl rfl rfl
    (oc _ (by decide)) (oc _ (by decide)) rfl

/-! Shift-like: the base keeps its own type against a wider amount; a literal base becomes
`uint256`; a signed amount is refused. -/
example : Typed.infer Γ (.shift .shl x y) = some ⟨u8, .shift rfl dx dy rfl rfl rfl⟩ :=
  (Operand.binary rfl ox oy fun _ l r => inferN_shift rfl rfl l r rfl rfl rfl).infer
example : Typed.infer Γ (.shift .shl one x) =
    some ⟨.int IntTy.u256, .shift rfl d1 dx rfl rfl rfl⟩ :=
  (Operand.binary rfl o1 ox fun _ l r => inferN_shift rfl rfl l r rfl rfl rfl).infer
example : Typed.infer Γ (.exp x y) = some ⟨u8, .exp rfl dx dy rfl rfl rfl⟩ :=
  (Operand.binary rfl ox oy fun _ l r => inferN_exp rfl rfl l r rfl rfl rfl).infer
example : Typed.infer Γ (.shift .sar x i) = none :=
  inferN_binary_refused (k := .shift) (r := .incompatible) rfl rfl rfl
    (ox _ (by decide)) (oi _ (by decide)) rfl

/-! Logical: exactly `bool` on both sides, with no conversion. -/
example : Typed.infer Γ (.and c c) = some ⟨.bool, .logic rfl dc dc⟩ :=
  (Operand.binary rfl oc oc fun _ l r => inferN_logical rfl l r).infer
example : Typed.infer Γ (.or x c) = none :=
  inferN_logical_refused rfl (ox _ (by decide)) (oc _ (by decide)) (fun h => nomatch h.1)

/-! Conversion: the signed cast spelling on an integer; `bool` converts to neither cast. -/
example : ∃ d, Typed.infer Γ (castSpelling true x) = some ⟨.int ⟨true, 256, by decide⟩, d⟩ :=
  have step := (Operand.convert ox fun _ l =>
    inferN_convert (el := Decode.intElem) (h := by decide) l rfl).infer
  ⟨_, step⟩
example (signed : Bool) : Typed.infer Γ (castSpelling signed c) = none := by
  cases signed <;> exact inferN_convert_refused (oc _ (by decide)) rfl

/-! Nesting is by induction on operands: `(x + y) < y`; a refused operand refuses its parent. -/
example : ∃ d, Typed.infer Γ (.order .lt sum y) = some ⟨.bool, d⟩ :=
  have step := (Operand.binary (s := .order .lt sum y) rfl sum_operand oy fun _ l r =>
    inferN_compare false (s := .order .lt sum y) (τ := u16) rfl rfl rfl l r rfl rfl).infer
  ⟨_, step⟩
example : Typed.infer Γ (.order .lt (.addSub .add c x) y) = none :=
  inferN_binary_child_refused (k := .order) rfl rfl rfl (.inl rfl)
example : Typed.infer Γ (.and (.addSub .add c x) c) = none :=
  inferN_logical_child_refused rfl (.inl rfl)
example : Typed.infer Γ (castSpelling false (.addSub .add c x)) = none :=
  inferN_convert_child_refused rfl

/-! Modes: an unchecked left and a checked right operand keep their own annotations. -/
example : ∃ built : Decode.AnnotatedExpr.Expr Γ.env Γ.tys u16,
    built.at [0, 0] = some ⟨u8, ⟨dx.toR, fun _ => false⟩⟩ ∧
    built.at [1, 0] = some ⟨u16, ⟨dy.toR, fun _ => true⟩⟩ ∧ built.mode [] = true ∧
    built.erase = (Typed.arith (e := sum) rfl dx dy rfl rfl rfl).toR :=
  let facts := (annotated_roots (s := sum) (τ := u16) (da := dx) (db := dy)
    (fun _ => false) (fun _ => true) true).1 rfl
  ⟨_, facts.1, facts.2.1, facts.2.2.1, facts.2.2.2.2.1 rfl rfl rfl⟩
example (G : Glob Γ.env) (F : Fr) (n : Nat) (p : FailureExecution.RuntimePlan) (known : Bool)
    (l r : Decode.AnnotatedExpr.Expr Γ.env Γ.tys u16) :
    (Decode.AnnotatedExpr.Expr.binary sum.binOpName true l r).eval G F (n + 2) p known =
      withLibraryCalldata known u16 (do
        let (a, b) ← match G.pipeline with
          | .legacy => do let b ← r.eval G F n p known; let a ← l.eval G F n p known; pure (a, b)
          | .viaIR => do let a ← l.eval G F n p known; let b ← r.eval G F n p known; pure (a, b)
        return .val (← EM.lift (binVal true sum.binOpName (← getV a) (← getV b)))) :=
  Decode.AnnotatedExpr.Expr.eval_binary G F n _ (logical_iff (s := sum) rfl) true l r p known

example := annotated_logical (s := .and c c) (da := dc) (db := dc) rfl (fun _ => false) (fun _ => true) true
/-- `x < y`: the local comparison node erases to the inferred derivation. -/
example := compare_erase (s := .order .lt x y) (τ := u16) (da := dx) (db := dy) false rfl rfl rfl
  (fun _ => false) (fun _ => true) true
example (l r : Decode.AnnotatedExpr.Expr Γ.env Γ.tys u16) : (compareNode .lt true l r).at [0] = some ⟨u16, l⟩ ∧
    (compareNode .lt true l r).at [1] = some ⟨u16, r⟩ ∧ (compareNode .lt true l r).mode [] = true :=
  let spec := compare_spec .lt true l r; ⟨spec.1, spec.2.1, spec.2.2.1⟩
/-! Declarations at production fuel: `uint16 z = x + y` is accepted, `uint8 z = x + y` is
refused by conversion, and a refused initializer refuses every declaration of it. -/
private def decl (k : ScalarKind) (a : Syn .expr) : Syn .simple :=
  .declVar (.varDecl (.elem k.elem) none "z") (.some a)
theorem widened : ∃ sd, StmtD.inferSimple S (k := .body) L (decl (.integer ⟨false, 16, by decide⟩) sum) =
    some ⟨("z", u16) :: L, sd⟩ :=
  ScalarDeclResult.accepted (initializer_result _ S L "z" "se1" sum_operand.infer).1
theorem narrowed : StmtD.inferSimple S (k := .body) L (decl (.integer IntTy.u8) sum) = none :=
  ScalarDeclResult.refused (initializer_result _ S L "z" "se1" sum_operand.infer).1
/-- `uint16 z = se1` over the capture slot is accepted with the same verdict. -/
example : ∃ sd, StmtD.inferSimple S (k := .body) (("se1", u16) :: L)
    (decl (.integer ⟨false, 16, by decide⟩) (.ident "se1")) =
      some ⟨("z", u16) :: ("se1", u16) :: L, sd⟩ :=
  ScalarDeclResult.accepted (initializer_result _ S L "z" "se1" sum_operand.infer).2.2.2
example (k : ScalarKind) : StmtD.inferSimple S (k := .body) L (decl k (.addSub .add c x)) = none :=
  initializer_refused S L "z" _ _ mismatch

/-- Every successful capture run of the unchanged `x + y` and `uint256(x)` initializers. -/
example (C : Contract) [FreshNames] (T : Decode.Tables) (R : CallSpellExt.Registry)
    (k : ScalarKind) {sc locals next memo out locals' next' memo'}
    (run : captureExpr C (.binop .add (.name "x") (.name "y")) sc (locals, next) memo =
      .ok ((out, (locals', next')), memo')) :
    CaptureResult C k S L "z" (.binop .add (.name "x") (.name "y")) sum u16
      locals next memo out locals' next' memo' :=
  (capture_binary_initializer (T := T) (R := R) C k S L "z" (f := Syn.addSub .add) rfl
    (.name "x") (.name "y") ox oy (d := .arith rfl dx dy rfl rfl rfl)
    (fun _ l r => inferN_arith rfl rfl l r rfl rfl rfl) run).2.2
example (C : Contract) [FreshNames] (T : Decode.Tables) (R : CallSpellExt.Registry)
    (k : ScalarKind) {sc locals next memo out locals' next' memo'}
    (run : captureExpr C (.unop .toUint (.name "x")) sc (locals, next) memo =
      .ok ((out, (locals', next')), memo')) :
    CaptureResult C k S L "z" (.unop .toUint (.name "x")) (castSpelling false x)
      (.int IntTy.u256) locals next memo out locals' next' memo' :=
  (capture_cast_initializer (T := T) (R := R) C k S L "z" false (.name "x") ox rfl run).2
end Solidity.Examples.Lowering.Total.SuccessfulExpr.ScalarInitializerChildInference.Arithmetic

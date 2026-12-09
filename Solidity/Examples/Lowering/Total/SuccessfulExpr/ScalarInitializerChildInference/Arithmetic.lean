import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.ScalarInitializerChildInference.Arithmetic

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

/-- Leaves are operands at every positive fuel; the composition supplies them by induction. -/
private theorem leaf {a : Syn .expr} {τ : STy} {d : Typed Γ a τ} (size : a.nodes.length = 1)
    (step : ∀ n, Typed.inferN (n + 1) Γ a = some ⟨τ, d⟩) : Operand Γ a τ d := fun m bound => by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  exact step n
private theorem ox : Operand Γ x u8 dx := leaf rfl fun _ => rfl
private theorem oy : Operand Γ y u16 dy := leaf rfl fun _ => rfl
private theorem oi : Operand Γ i i8 di := leaf rfl fun _ => rfl
private theorem oc : Operand Γ c .bool dc := leaf rfl fun _ => rfl
private theorem o1 : Operand Γ one _ d1 := leaf rfl fun _ => rfl

/-! Arithmetic: mixed widths meet at the wider type; a literal takes the other operand's. -/
private def sum : Syn .expr := .addSub .add x y
theorem sum_operand : Operand Γ sum u16 (.arith rfl dx dy rfl rfl rfl) :=
  .binary rfl ox oy fun _ l r => inferN_arith rfl rfl l r rfl rfl rfl
example : ∃ d, Typed.infer Γ (.addSub .add x one) = some ⟨u8, d⟩ :=
  ⟨_, (Operand.binary (s := .addSub .add x one) (dt := .arith rfl dx d1 rfl rfl rfl) rfl ox o1
    fun _ l r => inferN_arith rfl rfl l r rfl rfl rfl).infer⟩
/-- `bool + uint8` has no common type; `x / 0` has a constant zero divisor. -/
example : Typed.infer Γ (.addSub .add c x) = none :=
  inferN_binary_refused (k := .arith) (r := .incompatible) rfl rfl rfl
    (Operand.predecessor (s := .addSub .add c x) rfl oc ox).1
    (Operand.predecessor (s := .addSub .add c x) rfl oc ox).2 rfl
example : Typed.infer Γ (.mulDivMod .div x (Decode.num 0)) = none :=
  inferN_binary_refused (k := .arith) (r := .zeroDivisor) (τb := .rational (Q.ofInt 0))
    (db := .const rfl rfl rfl) rfl rfl rfl (ox _ (by decide)) rfl rfl

/-! Comparison: ordered and equality roots, a constant pair, and an unordered operand type. -/
example : Typed.infer Γ (.order .lt x y) =
    some ⟨.bool, comparisonTyped false (da := dx) (db := dy) rfl rfl rfl⟩ :=
  (Operand.binary rfl ox oy fun _ l r => inferN_compare false rfl rfl rfl l r rfl rfl).infer
example : Typed.infer Γ (.equality .eq c c) =
    some ⟨.bool, comparisonTyped true (da := dc) (db := dc) rfl rfl rfl⟩ :=
  (Operand.binary rfl oc oc fun _ l r => inferN_compare true rfl rfl rfl l r rfl rfl).infer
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
`uint256`; a signed amount and a non-integer base are refused. -/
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
example : Typed.infer Γ (.exp c x) = none :=
  inferN_binary_refused (k := .exp) (r := .incompatible) rfl rfl rfl
    (oc _ (by decide)) (ox _ (by decide)) rfl

/-! Logical: exactly `bool` on both sides, with no conversion. -/
example : Typed.infer Γ (.and c c) = some ⟨.bool, .logic rfl dc dc⟩ :=
  (Operand.binary rfl oc oc fun _ l r => inferN_logical rfl l r).infer
example : Typed.infer Γ (.or x c) = none :=
  inferN_logical_refused rfl (ox _ (by decide)) (oc _ (by decide)) (fun h => nomatch h.1)

/-! Conversion: both cast spellings on an integer; `bool` converts to neither. -/
example (signed : Bool) : ∃ d, Typed.infer Γ (castSpelling signed x) =
    some ⟨(if signed then Decode.intElem else Decode.uintElem).ty .memory, d⟩ :=
  by
  cases signed
  · have step := (Operand.convert ox fun _ l =>
      inferN_convert (el := Decode.uintElem) (h := by decide) l rfl).infer
    exact ⟨_, step⟩
  · have step := (Operand.convert ox fun _ l =>
      inferN_convert (el := Decode.intElem) (h := by decide) l rfl).infer
    exact ⟨_, step⟩
example (signed : Bool) : Typed.infer Γ (castSpelling signed c) = none := by
  cases signed <;> exact inferN_convert_refused (oc _ (by decide)) rfl

/-! Nesting is by induction on operands: `(x + y) < y` and `uint256(x + y)`. -/
example : ∃ d, Typed.infer Γ (.order .lt sum y) = some ⟨.bool, d⟩ :=
  have step := (Operand.binary (s := .order .lt sum y) rfl sum_operand oy fun _ l r =>
    inferN_compare false (s := .order .lt sum y) (τ := u16) rfl rfl rfl l r rfl rfl).infer
  ⟨_, step⟩
example : ∃ d, Typed.infer Γ (castSpelling false sum) = some ⟨.int IntTy.u256, d⟩ :=
  have step := (Operand.convert sum_operand fun _ l =>
    inferN_convert (el := Decode.uintElem) (h := by decide) l rfl).infer
  ⟨_, step⟩
/-- A refused operand refuses its parent: `(c + x) < y`. -/
example : Typed.infer Γ (.order .lt (.addSub .add c x) y) = none :=
  inferN_binary_child_refused (k := .order) rfl rfl rfl (.inl rfl)

/-! Modes: an unchecked left operand and a checked right operand under a checked root. -/
example : ∃ built : Decode.AnnotatedExpr.Expr Γ.env Γ.tys u16,
    built.erase = (Typed.arith (e := sum) rfl dx dy rfl rfl rfl).toR ∧
    built.mode [] = true ∧ built.mode [0, 0] = false ∧ built.mode [1, 0] = true :=
  ⟨_, (annotated_roots (s := sum) (da := dx) (db := dy) (fun _ => false) (fun _ => true) true).1
    rfl rfl rfl rfl, rfl, rfl, rfl⟩
example : (sum.binOpName = .and || sum.binOpName = .or) = false := logical_iff (s := sum) rfl

/-! Declarations at production fuel: `uint16 z = x + y` is accepted, `uint8 z = x + y` is
refused by conversion, and a refused initializer refuses every declaration of it. -/
private def decl (k : ScalarKind) (a : Syn .expr) : Syn .simple :=
  .declVar (.varDecl (.elem k.elem) none "z") (.some a)
theorem widened : ∃ sd, StmtD.inferSimple S (k := .body) L (decl (.integer ⟨false, 16, by decide⟩) sum) =
    some ⟨("z", u16) :: L, sd⟩ :=
  ScalarDeclResult.accepted (initializer_result _ S L "z" "se1" sum_operand.infer).1
theorem narrowed : StmtD.inferSimple S (k := .body) L (decl (.integer IntTy.u8) sum) = none :=
  ScalarDeclResult.refused (initializer_result _ S L "z" "se1" sum_operand.infer).1
/-- The capture `uint16 se1 = x + y` and `uint16 z = se1` are both accepted. -/
example : (∃ sd, StmtD.inferSimple S (k := .body) L
      (.declVar (.varDecl (.elem (ScalarKind.integer ⟨false, 16, by decide⟩).elem) none "se1")
        (.some sum)) = some ⟨("se1", u16) :: L, sd⟩) ∧
    ∃ sd, StmtD.inferSimple S (k := .body) (("se1", u16) :: L)
      (decl (.integer ⟨false, 16, by decide⟩) (.ident "se1")) =
        some ⟨("z", u16) :: ("se1", u16) :: L, sd⟩ :=
  let result := initializer_result (.integer ⟨false, 16, by decide⟩) S L "z" "se1" sum_operand.infer
  ⟨result.2.2.1 _ rfl, ScalarDeclResult.accepted result.2.2.2⟩
example (k : ScalarKind) : StmtD.inferSimple S (k := .body) L (decl k (.addSub .add c x)) = none :=
  initializer_refused S L "z" _ _ (inferN_binary_refused (k := .arith) (r := .incompatible) rfl rfl rfl
    (Operand.predecessor (s := .addSub .add c x) rfl oc ox).1
    (Operand.predecessor (s := .addSub .add c x) rfl oc ox).2 rfl)

/-- Every successful capture run of an initializer spelled `x + y` carries these verdicts. -/
example (C : Contract) [FreshNames] (k : ScalarKind) (e : RawExpr)
    {sc locals next memo out locals' next' memo'}
    (run : captureExpr C e sc (locals, next) memo = .ok ((out, (locals', next')), memo')) :
    memo' = memo ∧ Outcome C e locals next out locals' next' ∧
      InitializerResult k S L "z" (toString (Var.fresh "se" next)) sum u16 :=
  let result := capture_initializer C k S L "z" e sum_operand.infer run
  ⟨result.1, result.2.1, result.2.2.2⟩
end Solidity.Examples.Lowering.Total.SuccessfulExpr.ScalarInitializerChildInference.Arithmetic

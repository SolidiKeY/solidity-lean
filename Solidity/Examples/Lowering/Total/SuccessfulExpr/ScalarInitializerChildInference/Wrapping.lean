import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr
import Solidity.Correctness.Lowering.Total.ArithmeticInference.Steps
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulStmt.Steps
import Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.Nat
import Solidity.Correctness.Lowering.Total.Decode.Callee.Parameters

/-! Kernel-checked wrapping scalar initializers over `uint8 x; uint8 w; int8 i; int8 j; bool c;`:
one success per wrapping operation at an unsigned and a signed width, a checked child under an
unchecked root, Source refusals, and the declaration verdicts read at production fuel. -/
namespace Solidity.Examples.Lowering.Total.SuccessfulExpr.ScalarInitializerChildInference.Wrapping
open Source
open Solidity.Correctness.Lowering.Total
open Decode.SuccessfulExpr Decode.SuccessfulExpr.ScalarInitializerChildInference.Wrapping
open Decode.SuccessfulExpr.Capture

private def S : Source.Ctx := { env := ⟨[]⟩, scope := none, locals := [] }
private def u8 : STy := .int IntTy.u8
private def i8 : STy := .int ⟨true, 8, by decide⟩
private def L : List (String × STy) :=
  [("x", u8), ("w", u8), ("i", i8), ("j", i8), ("c", .bool)]
private abbrev Γ : Source.Ctx := S.at L

private def x : Syn .expr := .ident "x"
private def w : Syn .expr := .ident "w"
private def i : Syn .expr := .ident "i"
private def j : Syn .expr := .ident "j"
private def c : Syn .expr := .ident "c"
private def dx : Typed Γ x u8 := ((Typed.inferN 2 Γ x).get (by rfl)).2
private def dw : Typed Γ w u8 := ((Typed.inferN 2 Γ w).get (by rfl)).2
private def di : Typed Γ i i8 := ((Typed.inferN 2 Γ i).get (by rfl)).2
private def dj : Typed Γ j i8 := ((Typed.inferN 2 Γ j).get (by rfl)).2
private def dc : Typed Γ c .bool := ((Typed.inferN 2 Γ c).get (by rfl)).2

private theorem leaf {a : Syn .expr} {τ : STy} {d : Typed Γ a τ}
    (step : ∀ n, Typed.inferN (n + 1) Γ a = some ⟨τ, d⟩) : Operand Γ a τ d := fun m bound => by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  exact step n
private theorem ox : Operand Γ x u8 dx := leaf fun _ => rfl
private theorem ow : Operand Γ w u8 dw := leaf fun _ => rfl
private theorem oi : Operand Γ i i8 di := leaf fun _ => rfl
private theorem oj : Operand Γ j i8 dj := leaf fun _ => rfl
private theorem oc : Operand Γ c .bool dc := leaf fun _ => rfl

/-- `+ - *` wrapping roots at a common width, through the production `Typed.infer`. -/
private theorem arith (op : WrapOp) (hp : op ≠ .pow) {a b : Syn .expr} {τ : STy}
    {da : Typed Γ a τ} {db : Typed Γ b τ} (oa : Operand Γ a τ da) (ob : Operand Γ b τ db)
    (common : STy.common? Γ.isBase Γ.mapFree τ τ = some τ) (numeric : τ.isNumeric = true)
    (constant : (op.syntax a b).const = none) :
    Operand Γ (op.syntax a b) τ (.arith (arith_binOp hp a b) da db common numeric
      (by rw [divMod]; rfl)) :=
  .wrapping op oa ob fun _ l r => inferN_arith op hp constant l r common numeric

/-! One success per operation: unsigned `uint8` and signed `int8` keep their exact width. -/
example : Typed.infer Γ (WrapOp.add.syntax x w) = some ⟨u8, .arith rfl dx dw rfl rfl rfl⟩ :=
  (arith .add (by decide) ox ow rfl rfl rfl).infer
example : Typed.infer Γ (WrapOp.sub.syntax x w) = some ⟨u8, .arith rfl dx dw rfl rfl rfl⟩ :=
  (arith .sub (by decide) ox ow rfl rfl rfl).infer
example : Typed.infer Γ (WrapOp.mul.syntax x w) = some ⟨u8, .arith rfl dx dw rfl rfl rfl⟩ :=
  (arith .mul (by decide) ox ow rfl rfl rfl).infer
example : Typed.infer Γ (WrapOp.add.syntax i j) = some ⟨i8, .arith rfl di dj rfl rfl rfl⟩ :=
  (arith .add (by decide) oi oj rfl rfl rfl).infer
example : Typed.infer Γ (WrapOp.sub.syntax i j) = some ⟨i8, .arith rfl di dj rfl rfl rfl⟩ :=
  (arith .sub (by decide) oi oj rfl rfl rfl).infer
example : Typed.infer Γ (WrapOp.mul.syntax i j) = some ⟨i8, .arith rfl di dj rfl rfl rfl⟩ :=
  (arith .mul (by decide) oi oj rfl rfl rfl).infer
/-- Power keeps the base's type, unsigned or signed; the exponent keeps its own. -/
example : Typed.infer Γ (WrapOp.pow.syntax x w) = some ⟨u8, .exp rfl dx dw rfl rfl rfl⟩ :=
  (Operand.wrapping .pow ox ow fun _ l r => inferN_pow l r rfl rfl rfl).infer
example : Typed.infer Γ (WrapOp.pow.syntax i x) = some ⟨i8, .exp rfl di dx rfl rfl rfl⟩ :=
  (Operand.wrapping .pow oi ox fun _ l r => inferN_pow l r rfl rfl rfl).infer
/-- Operand order is kept: `w - x` is a different derivation from `x - w`. -/
example : Typed.infer Γ (WrapOp.sub.syntax w x) = some ⟨u8, .arith rfl dw dx rfl rfl rfl⟩ :=
  (arith .sub (by decide) ow ox rfl rfl rfl).infer

/-! Refusals: mismatched signedness, non-integer operands, a signed or `bool` exponent, and a
refused operand. -/
example : Typed.infer Γ (WrapOp.add.syntax x i) = none :=
  inferN_mismatch .add (by decide) rfl (ox _ (by decide)) (oi _ (by decide)) rfl
example : Typed.infer Γ (WrapOp.mul.syntax c x) = none :=
  inferN_mismatch .mul (by decide) rfl (oc _ (by decide)) (ox _ (by decide)) rfl
example : Typed.infer Γ (WrapOp.sub.syntax c c) = none :=
  inferN_nonnumeric .sub (by decide) rfl (oc _ (by decide)) (oc _ (by decide)) rfl rfl
example : Typed.infer Γ (WrapOp.pow.syntax x i) = none :=
  inferN_pow_refused rfl (ox _ (by decide)) (oi _ (by decide)) rfl
example : Typed.infer Γ (WrapOp.pow.syntax c x) = none :=
  inferN_pow_refused rfl (oc _ (by decide)) (ox _ (by decide)) rfl
example : Typed.infer Γ (WrapOp.add.syntax (WrapOp.add.syntax x i) w) = none :=
  inferN_child_refused .add rfl (.inl rfl)

/-! A checked child `x + w` under the unchecked root `(x + w) +W w`: the root's mode is `false`,
while the child keeps its own checked annotation at its original position. -/
private def sum : Syn .expr := .addSub .add x w
private def dsum : Typed Γ sum u8 := .arith rfl dx dw rfl rfl rfl
private theorem osum : Operand Γ sum u8 dsum :=
  .wrapping .add ox ow fun _ l r => inferN_arith .add (by decide) rfl l r rfl rfl
example : Typed.infer Γ (WrapOp.add.syntax sum w) = some ⟨u8, .arith rfl dsum dw rfl rfl rfl⟩ :=
  (arith .add (by decide) osum ow rfl rfl rfl).infer
example : ∃ built : Decode.AnnotatedExpr.Expr Γ.env Γ.tys u8,
    built.at [0, 0] = some ⟨u8, ⟨dsum.toR, fun _ => true⟩⟩ ∧
    built.at [1, 0] = some ⟨u8, ⟨dw.toR, fun _ => false⟩⟩ ∧
    built.mode [] = false ∧ built.mode [0] = true ∧
    built.erase = (Typed.arith (e := WrapOp.add.syntax sum w) rfl dsum dw rfl rfl rfl).toR :=
  let facts := annotated_arith (a := sum) (b := w) (da := dsum) (db := dw) .add (by decide)
    (fun _ => true) (fun _ => false) true rfl rfl
  ⟨_, facts.1, facts.2.1, facts.2.2.1, facts.2.2.2.1, facts.2.2.2.2.2.2.2.1⟩
/-- `(x + w) **W x`: the checked base keeps its mode below the base conversion; the root alone
is unchecked. -/
example : ∃ built : Decode.AnnotatedExpr.Expr Γ.env Γ.tys u8,
    built.at [0, 0] = some ⟨u8, ⟨dsum.toR, fun _ => true⟩⟩ ∧
    built.at [1] = some ⟨u8, ⟨dx.toR, fun _ => false⟩⟩ ∧
    built.mode [] = false ∧ built.mode [0, 0] = true ∧ built.mode [1] = false ∧
    built.erase = (Typed.exp (e := WrapOp.pow.syntax sum x) rfl dsum dx rfl rfl rfl).toR :=
  let facts := annotated_pow (a := sum) (b := x) (da := dsum) (db := dx)
    (fun _ => true) (fun _ => false) true rfl rfl rfl
  ⟨_, facts.1, facts.2.1, facts.2.2.1, facts.2.2.2.2.1 [], facts.2.2.2.2.2.1 [],
    facts.2.2.2.2.2.2.1⟩

/-! Nesting and constants: a wrapping operand under a wrapping root; a whole-constant root takes
the constant-first branch; two constants whose power does not fold are refused. -/
example : Typed.infer Γ (WrapOp.mul.syntax (WrapOp.sub.syntax i j) i) =
    some ⟨i8, .arith rfl (.arith rfl di dj rfl rfl rfl) di rfl rfl rfl⟩ :=
  (arith .mul (by decide) (arith .sub (by decide) oi oj rfl rfl rfl) oi rfl rfl rfl).infer
example : Typed.infer Γ (WrapOp.add.syntax (Decode.num 2) (Decode.num 3)) =
    some ⟨.rational (Q.ofInt 5), .const rfl rfl rfl⟩ := inferN_const .add rfl
private def half : Syn .expr := .mulDivMod .div (Decode.num 1) (Decode.num 2)
example : Typed.infer Γ (WrapOp.pow.syntax (Decode.num 2) half) = none :=
  inferN_powW_unfolded (a := Decode.num 2) (b := half)
    (da := .const (q := Q.ofInt 2) rfl rfl rfl) (db := .const (q := (half.const).get rfl) rfl rfl rfl)
    rfl rfl rfl rfl rfl

/-! Declarations at production fuel: `uint8 z = x +W w` is accepted, `int8 z = x +W w` is
refused by conversion, and a refused initializer refuses every declaration of it. -/
private def decl (k : ScalarKind) (a : Syn .expr) : Syn .simple :=
  .declVar (.varDecl (.elem k.elem) none "z") (.some a)
example : ∃ sd, StmtD.inferSimple S (k := .body) L
    (decl (.integer IntTy.u8) (WrapOp.add.syntax x w)) = some ⟨("z", u8) :: L, sd⟩ :=
  ScalarDeclResult.accepted (initializer_result _ S L "z" "se1"
    (arith .add (by decide) ox ow rfl rfl rfl).infer).1
example : StmtD.inferSimple S (k := .body) L
    (decl (.integer ⟨true, 8, by decide⟩) (WrapOp.add.syntax x w)) = none :=
  ScalarDeclResult.refused (initializer_result _ S L "z" "se1"
    (arith .add (by decide) ox ow rfl rfl rfl).infer).1
example (k : ScalarKind) : StmtD.inferSimple S (k := .body) L
    (decl k (WrapOp.add.syntax x i)) = none :=
  initializer_refused S L "z" _ _
    (inferN_mismatch .add (by decide) rfl (ox _ (by decide)) (oi _ (by decide)) rfl)

/-- Every successful capture run of the unchanged `x +W w` and `i **W x` initializers. -/
example (C : Contract) [FreshNames] (T : Decode.Tables) (R : CallSpellExt.Registry)
    (k : ScalarKind) {sc locals next memo out locals' next' memo'}
    (run : captureExpr C (.binop .addW (.name "x") (.name "w")) sc (locals, next) memo =
      .ok ((out, (locals', next')), memo')) :
    Nonempty (Input T R C (.binop .addW (.name "x") (.name "w")) (WrapOp.add.syntax x w)) ∧
      memo' = memo ∧
      InitializerResult k S L "z" (toString (Var.fresh "se" next)) (WrapOp.add.syntax x w) u8 :=
  let r := capture_arith_initializer C k S L "z" .add (by decide) (.existing (.name "x"))
    (.existing (.name "w")) ox ow rfl rfl rfl run
  ⟨r.1, r.2.2.1, r.2.2.2.2⟩
/-- A raw checked `x + w` under the raw unchecked root: the carrier keeps the ordinary decoded
child beneath the wrapping tag, and the root reads the child's own derivation. -/
example (C : Contract) [FreshNames] (T : Decode.Tables) (R : CallSpellExt.Registry)
    (k : ScalarKind) {sc locals next memo out locals' next' memo'}
    (run : captureExpr C (.binop .addW (.binop .add (.name "x") (.name "w")) (.name "w"))
      sc (locals, next) memo = .ok ((out, (locals', next')), memo')) :
    Nonempty (Input T R C (.binop .addW (.binop .add (.name "x") (.name "w")) (.name "w"))
      (WrapOp.add.syntax sum w)) ∧
      Operand Γ (WrapOp.add.syntax sum w) u8 (.arith rfl dsum dw rfl rfl rfl) ∧
      InitializerResult k S L "z" (toString (Var.fresh "se" next)) (WrapOp.add.syntax sum w) u8 :=
  let r := capture_arith_initializer C k S L "z" .add (by decide)
    (.binary (f := Syn.addSub .add) rfl (.existing (.name "x")) (.existing (.name "w")))
    (.existing (.name "w")) osum ow rfl rfl rfl run
  ⟨r.1, r.2.1, r.2.2.2.2⟩
example (C : Contract) [FreshNames] (T : Decode.Tables) (R : CallSpellExt.Registry)
    (k : ScalarKind) {sc locals next memo out locals' next' memo'}
    (run : captureExpr C (.binop .powW (.name "i") (.name "x")) sc (locals, next) memo =
      .ok ((out, (locals', next')), memo')) :
    Nonempty (Input T R C (.binop .powW (.name "i") (.name "x")) (WrapOp.pow.syntax i x)) ∧
      Operand Γ (WrapOp.pow.syntax i x) i8 (.exp rfl di dx rfl rfl rfl) ∧ memo' = memo ∧
      InitializerResult k S L "z" (toString (Var.fresh "se" next)) (WrapOp.pow.syntax i x) i8 :=
  let r := capture_pow_initializer C k S L "z" (.existing (.name "i")) (.existing (.name "x"))
    oi ox rfl rfl rfl run
  ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.2⟩
/-- `x **W i` evaluates through `WrapOp.apply .pow`: the `int8` amount is read first, then the
`uint8` base is shifted unchecked (`apply_pow`). -/
example {D : Source.Layout} (vx : Source.Val D u8) (vi : Source.RVal D i8) :
    WrapOp.pow.apply vx vi = (do Source.shiftVal false .exp (← vi.amount) vx) := apply_pow vx vi
end Solidity.Examples.Lowering.Total.SuccessfulExpr.ScalarInitializerChildInference.Wrapping

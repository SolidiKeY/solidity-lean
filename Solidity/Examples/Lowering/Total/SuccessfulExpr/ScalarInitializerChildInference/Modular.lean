import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.ScalarInitializerChildInference.Modular

/-! Kernel-checked modular scalar initializers over `uint8 x; uint256 y; int8 i; bool c;`:
`addmod` and `mulmod` successes at `uint256`, a nested operand by induction, the Source refusals
(non-integer and signed operands, constant zero modulus, wrong arity, refused operand), operand
modes and the declaration verdicts read at production fuel. -/
namespace Solidity.Examples.Lowering.Total.SuccessfulExpr.ScalarInitializerChildInference.Modular
open Source
open Solidity.Correctness.Lowering.Total
open Decode.SuccessfulExpr.ScalarInitializerChildInference.Modular Decode.SuccessfulExpr.Capture

private def S : Source.Ctx := { env := ⟨[]⟩, scope := none, locals := [] }
private def u8 : STy := .int IntTy.u8
private def u256 : STy := .int IntTy.u256
private def i8 : STy := .int ⟨true, 8, by decide⟩
private def L : List (String × STy) := [("x", u8), ("y", u256), ("i", i8), ("c", .bool)]
private abbrev Γ : Source.Ctx := S.at L

private def x : Syn .expr := .ident "x"
private def y : Syn .expr := .ident "y"
private def i : Syn .expr := .ident "i"
private def c : Syn .expr := .ident "c"
private def seven : Syn .expr := Decode.num 7
private def dx : Typed Γ x u8 := ((Typed.inferN 2 Γ x).get (by rfl)).2
private def dy : Typed Γ y u256 := ((Typed.inferN 2 Γ y).get (by rfl)).2
private def di : Typed Γ i i8 := ((Typed.inferN 2 Γ i).get (by rfl)).2
private def dc : Typed Γ c .bool := ((Typed.inferN 2 Γ c).get (by rfl)).2
private def d7 : Typed Γ seven (.rational (Q.ofInt 7)) := ((Typed.inferN 2 Γ seven).get (by rfl)).2

private theorem leaf {a : Syn .expr} {τ : STy} {d : Typed Γ a τ} (size : a.nodes.length = 1)
    (step : ∀ n, Typed.inferN (n + 1) Γ a = some ⟨τ, d⟩) : Operand Γ a τ d := fun m bound => by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  exact step n
private theorem ox : Operand Γ x u8 dx := leaf rfl fun _ => rfl
private theorem oy : Operand Γ y u256 dy := leaf rfl fun _ => rfl
private theorem oi : Operand Γ i i8 di := leaf rfl fun _ => rfl
private theorem oc : Operand Γ c .bool dc := leaf rfl fun _ => rfl
private theorem o7 : Operand Γ seven _ d7 := leaf rfl fun _ => rfl

/-- Neither name is a local or a declaration here, so both select their builtin. -/
private theorem selected (op : ModOp) : Γ.resolve op.toStr = some (.builtin (builtin op)) :=
  resolve S L op (by cases op <;> rfl) (by cases op <;> rfl)

/-! Successes: a `uint8` and a `uint256` operand with a literal modulus, at `uint256`. -/
theorem addmod_operand :
    Operand Γ (spelling .addmod x y seven) u256 (typed .addmod (selected .addmod) dx dy d7 rfl) :=
  .modular .addmod (selected .addmod) ox oy o7 rfl
example : Typed.infer Γ (spelling .addmod x y seven) =
    some ⟨u256, typed .addmod (selected .addmod) dx dy d7 rfl⟩ := addmod_operand.infer
example : Typed.infer Γ (spelling .mulmod y x seven) =
    some ⟨u256, typed .mulmod (selected .mulmod) dy dx d7 rfl⟩ :=
  (Operand.modular .mulmod (selected .mulmod) oy ox o7 rfl).infer

/-! Nesting is by induction: `mulmod(addmod(x, y, 7), y, 7)`. -/
example : ∃ d, Typed.infer Γ (spelling .mulmod (spelling .addmod x y seven) y seven) =
    some ⟨u256, d⟩ :=
  ⟨_, (Operand.modular .mulmod (selected .mulmod) addmod_operand oy o7 rfl).infer⟩

/-! Refusals: a `bool` or signed operand, a constant zero modulus, two arguments, and a
refused operand. -/
example : Typed.infer Γ (spelling .addmod c y seven) = none :=
  inferN_operands_refused (n := 6) .addmod (selected .addmod) (oc _ (by decide)) (oy _ (by decide))
    (o7 _ (by decide)) rfl
example : Typed.infer Γ (spelling .mulmod x i seven) = none :=
  inferN_operands_refused (n := 6) .mulmod (selected .mulmod) (ox _ (by decide)) (oi _ (by decide))
    (o7 _ (by decide)) rfl
example (op : ModOp) : Typed.infer Γ (spelling op x y (Decode.num 0)) = none :=
  inferN_operands_refused (n := 6) (dk := ((Typed.inferN 2 Γ (Decode.num 0)).get (by rfl)).2)
    op (selected op) (ox _ (by decide)) (oy _ (by decide)) rfl rfl
example (op : ModOp) :
    Typed.infer Γ (.call (.ident op.toStr) (.positional (.cons x (.cons y .nil)))) = none :=
  inferN_arity_refused (n := 8) op (selected op) rfl (by decide)
example : Typed.infer Γ (spelling .addmod (spelling .mulmod c y seven) y seven) = none :=
  inferN_child_refused .addmod (selected .addmod) (.inl rfl)

/-! Modes: an unchecked first and a checked last operand under a checked root keep their own
annotations; the annotated root erases to the inferred derivation. -/
example : let built := (Decode.AnnotatedExpr.Expr.builtin true (builtin .addmod)
      (operands ⟨dx.toR, fun _ => false⟩ ⟨dy.toR, fun _ => true⟩ ⟨d7.toR, fun _ => true⟩)
      (show (builtin .addmod).callTy Γ.isBase Γ.mapFree [u8, u256, _] = some u256 from rfl))
    built.at [0, 0] = some ⟨u8, ⟨dx.toR, fun _ => false⟩⟩ ∧ built.mode [] = true ∧
      built.mode [0, 1, 1, 0] = true ∧
      built.erase = (typed .addmod (selected .addmod) dx dy d7 rfl).toR :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! Declarations at production fuel: `uint256 z = addmod(x, y, 7)` is accepted and
`uint8 z = addmod(x, y, 7)` is refused, before and after the capture. -/
example : ∃ sd, StmtD.inferSimple S (k := .body) L
    (.declVar (.varDecl (.elem (ScalarKind.integer IntTy.u256).elem) none "z")
      (.some (spelling .addmod x y seven))) = some ⟨("z", u256) :: L, sd⟩ :=
  ((initializer_result (.integer IntTy.u256) S L "z" "se0" addmod_operand.infer).1).accepted
example : StmtD.inferSimple S (k := .body) L
    (.declVar (.varDecl (.elem (ScalarKind.integer IntTy.u8).elem) none "z")
      (.some (spelling .addmod x y seven))) = none :=
  ((initializer_result (.integer IntTy.u8) S L "z" "se0" addmod_operand.infer).1).refused
example : StmtD.inferSimple S (k := .body) (("se0", u256) :: L)
    (.declVar (.varDecl (.elem (ScalarKind.integer IntTy.u8).elem) none "z") (.some (.ident "se0"))) =
      none :=
  ((initializer_result (.integer IntTy.u8) S L "z" "se0" addmod_operand.infer).2.2.2).refused
example (t : Syn .typeName) : StmtD.inferSimple S (k := .body) L
    (.declVar (.varDecl t none "z") (.some (spelling .addmod c y seven))) = none :=
  initializer_refused S L "z" t none
    (inferN_operands_refused (n := 6) .addmod (selected .addmod) (oc _ (by decide))
      (oy _ (by decide)) (o7 _ (by decide)) rfl)
end Solidity.Examples.Lowering.Total.SuccessfulExpr.ScalarInitializerChildInference.Modular

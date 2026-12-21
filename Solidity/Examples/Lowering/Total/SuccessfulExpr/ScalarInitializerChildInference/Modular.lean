import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr
import Solidity.Correctness.Lowering.Total.CalleeInference.Dispatch
import Solidity.Correctness.Lowering.Total.CalleeSelection
import Solidity.Correctness.Lowering.Total.ArithmeticInference.Steps
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulStmt.Steps
import Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.Nat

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

/-! The call type: `uint256` over three convertible operands; the spelling names the builtin. -/
example (op : ModOp) : (builtin op).name = op.toStr := builtin_name op
example : u256 = .int IntTy.u256 :=
  (callTy_some (op := .addmod) (isBase := Γ.isBase) (mapFree := Γ.mapFree)
    (σs := [u8, u256, .rational (Q.ofInt 7)]) (τ := u256) rfl).1

/-! Modes: an unchecked first and a checked last operand under a checked root keep their own
annotations; the annotated root erases to the inferred derivation. -/
private def ea : Decode.AnnotatedExpr.Expr Γ.env Γ.tys u8 := ⟨dx.toR, fun _ => false⟩
private def eb : Decode.AnnotatedExpr.Expr Γ.env Γ.tys u256 := ⟨dy.toR, fun _ => true⟩
private def ek : Decode.AnnotatedExpr.Expr Γ.env Γ.tys (.rational (Q.ofInt 7)) :=
  ⟨d7.toR, fun _ => true⟩
example : ∀ path, (Decode.AnnotatedExpr.Expr.builtin true (builtin .addmod) (operands ea eb ek)
    (show (builtin .addmod).callTy Γ.isBase Γ.mapFree [u8, u256, _] = some u256 from rfl)).mode
      (0 :: 0 :: path) = false :=
  (annotated (ea := ea) (eb := eb) (ek := ek) true .addmod rfl).2.2.2.2.1
example : (Decode.AnnotatedExpr.Expr.builtin false (builtin .mulmod)
    (operands (⟨dx.toR, fun _ => true⟩ : Decode.AnnotatedExpr.Expr Γ.env Γ.tys u8)
      ⟨dy.toR, fun _ => false⟩ ⟨d7.toR, fun _ => true⟩) rfl).erase =
    (typed .mulmod (selected .mulmod) dx dy d7 rfl).toR :=
  annotated_erase false .mulmod (selected .mulmod) rfl _ _ _

/-! Order: the arguments are evaluated first, reversed on legacy and as written on via-IR. -/
example (G : Glob Γ.env) (F : Fr) (n : Nat) (m : Decode.AnnotatedExpr.Mode) (op : ModOp)
    (p : FailureExecution.RuntimePlan) (known : Bool) (legacy : G.pipeline = .legacy) :
    ∃ K, Decode.AnnotatedExpr.evalBuiltin G F (n + 1) m (builtin op) (operands ea eb ek).term
      u256 p known = (Decode.AnnotatedExpr.Args.eval ⟨(operands ea eb ek).term, m⟩ G F n p known
        true) >>= K := by
  simpa [legacy] using evalBuiltin_args G F n m op (operands ea eb ek).term u256 p known
example (G : Glob Γ.env) (F : Fr) (n : Nat) (p : FailureExecution.RuntimePlan) (known : Bool) :
    (operands ea eb ek).eval G F (n + 4) p known true = (do
      let vs ← (do
        let vs ← (do let vk ← ek.eval G F (n + 1) p known; pure (.cons vk .nil))
        let vb ← eb.eval G F (n + 2) p known; pure (.cons vb vs))
      let va ← ea.eval G F (n + 3) p known; pure (.cons va vs)) :=
  args_eval_legacy (ea := ea) (eb := eb) (ek := ek) G F n p known
example (G : Glob Γ.env) (F : Fr) (n : Nat) (p : FailureExecution.RuntimePlan) (known : Bool) :
    ∃ rest, (operands ea eb ek).eval G F (n + 4) p known false =
      (do let va ← ea.eval G F (n + 3) p known; let vs ← rest; pure (.cons va vs)) :=
  ⟨_, args_eval_viaIR (ea := ea) (eb := eb) (ek := ek) G F n p known⟩

/-! Capture: an actual run of `addmod(x, y, 7)` keeps memo and spells the canonical call. -/
example (C : Contract) [FreshNames] (T : Decode.Tables) (R : CallSpellExt.Registry)
    {sc : ElabScope} {locals : ECtx} {next memo out locals' next' memo'}
    (run : captureExpr C (.modular .addmod (.name "x") (.name "y") (.num 7)) sc (locals, next)
      memo = .ok ((out, (locals', next')), memo')) :
    Nonempty (Decode.SuccessfulExpr.Input T R C (.modular .addmod (.name "x") (.name "y") (.num 7))
      (spelling .addmod x y seven)) ∧ memo' = memo :=
  let r := capture_modular_initializer (T := T) (R := R) C (.integer IntTy.u256) S L "z" .addmod
    (.existing (.name "x")) (.existing (.name "y")) (.existing (.num 7)) ox oy o7
    (selected .addmod) rfl run
  ⟨r.1, r.2.2.1⟩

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

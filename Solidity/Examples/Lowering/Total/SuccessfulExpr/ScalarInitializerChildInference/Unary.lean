import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulStmt.Steps
import Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.Nat
import Solidity.Correctness.Lowering.Total.Decode.Callee.Parameters
import Solidity.Correctness.Lowering.Total.ArithmeticInference.Steps

/-! Kernel-checked successes and refusals for scalar initializers rooted in `-`, `!` or `~`.
Operand equations are discharged by computation at the production fuel; these check Source
inference and producer spelling, not runtime or EVM behaviour. -/
namespace Solidity.Examples.Lowering.Total.SuccessfulExpr.ScalarInitializerChildInference.Unary

open Source
open Solidity.Correctness.Lowering.Total
open Decode Decode.SuccessfulExpr Decode.SuccessfulExpr.ScalarInitializerChildInference.Unary
open CallSpellExt

private def i256 : IntTy := ⟨true, 256, by decide⟩
private def i8 : IntTy := ⟨true, 8, by decide⟩
private def S : Source.Ctx := { env := ⟨[]⟩, scope := none, locals := [] }
private def f18 : FixTy := ⟨true, 128, 18, by decide⟩
private def L : List (String × STy) :=
  [("i", .int i256), ("u", .int IntTy.u256), ("b", .bool), ("w", .fixedBytes 4 (by decide)),
    ("q", .fixed f18)]
private abbrev Γ : Source.Ctx := S.at L
private def i : Syn .expr := .ident "i"
private def u : Syn .expr := .ident "u"
private def b : Syn .expr := .ident "b"
private def w : Syn .expr := .ident "w"
private def q : Syn .expr := .ident "q"
private def miss : Syn .expr := .ident "missing"

/-- Every carrier of the raw `-i` or `~u` is spelled as the Source prefix operator over a
carrier of the operand. -/
example {T R C} {s : Syn .expr} (input : Input T R C (.unop .neg (.name "i")) s) :
    ∃ s', s = .unaryPrefix .neg s' ∧ Nonempty (Input T R C (.name "i") s') :=
  spelling C rfl input
example {T R C} {s : Syn .expr} (input : Input T R C (.unop .bnot (.name "u")) s) :
    ∃ s', s = .unaryPrefix .bitNot s' ∧ Nonempty (Input T R C (.name "u") s') :=
  spelling C rfl input
-- Casts are not value prefix operators: no spelling is produced for them.
example : prefixOp .toInt = none := rfl

-- Successes keep the operand's type: signedness and width.
example : ∃ d, Typed.infer Γ (.unaryPrefix .neg i) = some ⟨.int i256, d⟩ :=
  ⟨_, infer_step rfl rfl (.neg _ rfl)⟩
example : ∃ d, Typed.infer Γ (.unaryPrefix .neg q) = some ⟨.fixed f18, d⟩ :=
  ⟨_, infer_step rfl rfl (.negFixed _)⟩
-- `~` of a fixed-point operand is refused: fixed types are not bits.
example : Typed.infer Γ (.unaryPrefix .bitNot q) = none :=
  infer_refused (σ := .fixed f18) rfl rfl rfl
example : ∃ d, Typed.infer Γ (.unaryPrefix .not b) = some ⟨.bool, d⟩ :=
  ⟨_, infer_step rfl rfl (.not _)⟩
example : ∃ d, Typed.infer Γ (.unaryPrefix .bitNot u) = some ⟨.int IntTy.u256, d⟩ :=
  ⟨_, infer_step rfl rfl (.bitNot _ rfl)⟩
example : ∃ d, Typed.infer Γ (.unaryPrefix .bitNot w) = some ⟨.fixedBytes 4 (by decide), d⟩ :=
  ⟨_, infer_step rfl rfl (.bitNot _ rfl)⟩
-- Nesting: the inner root's production equation is the outer operand's equation.
example : ∃ d, Typed.infer Γ (.unaryPrefix .bitNot (.unaryPrefix .neg i)) = some ⟨.int i256, d⟩ :=
  ⟨_, infer_step rfl (infer_step rfl rfl (.neg _ rfl)) (.bitNot _ rfl)⟩
example : ∃ d, Typed.infer Γ (.unaryPrefix .not (.unaryPrefix .not b)) = some ⟨.bool, d⟩ :=
  ⟨_, infer_step rfl (infer_step rfl rfl (.not _)) (.not _)⟩

-- Source refusals: unsigned negation, `!` of an integer, `~` of a `bool`.
example : Typed.infer Γ (.unaryPrefix .neg u) = none :=
  infer_refused (σ := .int IntTy.u256) rfl rfl rfl
example : Typed.infer Γ (.unaryPrefix .neg b) = none :=
  infer_refused (σ := .bool) rfl rfl trivial
example : Typed.infer Γ (.unaryPrefix .not u) = none :=
  infer_refused (σ := .int IntTy.u256) rfl rfl (fun h => nomatch h)
example : Typed.infer Γ (.unaryPrefix .bitNot b) = none :=
  infer_refused (σ := .bool) rfl rfl rfl
-- A refused operand refuses the root, also below a nested operator.
example : Typed.infer Γ (.unaryPrefix .neg miss) = none := infer_child_refused trivial rfl rfl
example : Typed.infer Γ (.unaryPrefix .not (.unaryPrefix .not miss)) = none :=
  infer_child_refused trivial rfl (infer_child_refused trivial rfl rfl)
-- A negated numeral is constant: it stays with the parent's constant-folding case.
example : (Syn.unaryPrefix .neg (.lit (.num (.dec 1 0 0))) : Syn .expr).const ≠ none := by decide

-- `int256 z = -i` is accepted; `int8 z = -i` is refused, since int256 does not narrow.
example : ∃ sd, StmtD.inferSimple S (k := .body) L
    (.declVar (.varDecl (.elem (.int true 256 (by decide))) none "z") (.some (.unaryPrefix .neg i))) =
      some ⟨("z", .int i256) :: L, sd⟩ :=
  ⟨_, (decl_unary S L "z" rfl rfl rfl rfl (.neg _ rfl)).1 rfl⟩
example : StmtD.inferSimple S (k := .body) L
    (.declVar (.varDecl (.elem (.int true 8 (by decide))) none "z") (.some (.unaryPrefix .neg i))) =
      none :=
  (decl_unary S L "z" rfl rfl rfl rfl (.neg _ rfl)).2 rfl
-- `uint256 z = -u` is refused with its operator.
example : StmtD.inferSimple S (k := .body) L
    (.declVar (.varDecl (.elem (.int false 256 (by decide))) none "z") (.some (.unaryPrefix .neg u))) =
      none :=
  decl_refused S L "z" _ _ (infer_refused (σ := .int IntTy.u256) rfl rfl rfl)

/-- Every successful producer capture of `-i` keeps the memo, and Source infers its canonical
spelling at the production fuel as `int256`. -/
example [FreshNames] {T : Tables} {R : Registry} {C : Contract}
    {scope locals next memo out locals' next' memo'}
    (run : captureExpr C (.unop .neg (.name "i")) scope (locals, next) memo =
      .ok ((out, (locals', next')), memo')) :
    memo' = memo ∧ ∃ d, Typed.infer Γ (.unaryPrefix .neg i) = some ⟨.int i256, d⟩ := by
  obtain ⟨hm, _, _, s', eq, _, infer⟩ := capture_unary (T := T) (R := R) C S L (op := .neg) rfl
    (.neg (.existing (.name "i"))) run
  cases eq
  exact ⟨hm, _, (infer rfl).1 rfl (.neg _ rfl)⟩

/-- A checked `-` over an unchecked operand keeps both modes in the annotated tree. -/
example {a : Syn .expr} {t : IntTy} (d : Typed Γ a (.int t)) (signed : t.signed = true) :
    ∃ built : AnnotatedExpr.Expr Γ.env Γ.tys (.int t),
      built.erase = (Typed.neg d signed).toR ∧ built.mode [] = true ∧ built.mode [0] = false := by
  obtain ⟨erase, _, root, child, _⟩ := annotated_unary (.neg d signed) (fun _ => false) true
  exact ⟨_, erase, root, child []⟩

end Solidity.Examples.Lowering.Total.SuccessfulExpr.ScalarInitializerChildInference.Unary

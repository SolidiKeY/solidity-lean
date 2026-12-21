import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulStmt.Steps
import Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.Nat
import Solidity.Correctness.Lowering.Total.Decode.Callee.Parameters

/-! Kernel-checked controls for new-array roots at scalar initializers: the actual
scalar capture refuses `new uint256[](n)` with its exact message, Source refuses the
scalar declaration `uint256 z = new uint256[](n)` (with or without an inferable
length), and the array-typed declaration `uint256[] memory a = new uint256[](n)` is
accepted from the named length equation. These check producer refusal and Source
inference, not runtime or EVM behaviour. -/
namespace Solidity.Examples.Lowering.Total.SuccessfulExpr.ScalarInitializerChildInference.NonScalar

open Source
open Solidity.Correctness.Lowering.Total
open Decode Decode.SuccessfulExpr Decode.SuccessfulExpr.ScalarInitializerChildInference.NonScalar
open CallSpellExt

private def S : Source.Ctx := { env := ⟨[]⟩, scope := none, locals := [] }
private def L : List (String × STy) := [("n", .int IntTy.u256), ("b", .bool)]
private abbrev Γ : Source.Ctx := S.at L
private def u256 : Source.Elem := (Capture.ScalarKind.integer IntTy.u256).elem
private def arrTy : Syn .typeName := .array (.elem u256) .none
private def len : Syn .expr := .ident "n"
private def raw : RawExpr := .newArr (.array (.named "uint256")) (.name "n")

/-- The raw allocation's only carrier spelling is the canonical `new` call. -/
example {T R C} {s} (input : Input T R C raw s) :
    ∃ t n', s = newSyn t n' ∧ T.typeName (.array (.named "uint256")) = some t ∧
      Nonempty (Input T R C (.name "n") n') :=
  spelling C input

-- Producer: the actual scalar capture refuses the new-array root at every state.
example (C : Contract) [FreshNames] (sc : ElabScope) (locals : ECtx) (next : Nat)
    (memo : CallMemo) :
    captureExpr C raw sc (locals, next) memo = .error "`new` stands only on the right of `=`" :=
  capture_refused C _ _ sc locals next memo
example (C : Contract) [FreshNames] (locals : ECtx) :
    synth C locals.toNCtx (.newArr (.named "bytes") (.num 4)) = .error refusal :=
  synth_newArr C _ _ _
-- Hence no capture of the new-array root succeeds.
example (C : Contract) [FreshNames] (sc : ElabScope) (locals : ECtx) (next : Nat)
    (memo : CallMemo) {out : SProg C × RawExpr} {locals' : ECtx} {next' : Nat}
    {memo' : CallMemo} :
    captureExpr C raw sc (locals, next) memo ≠ .ok ((out, (locals', next')), memo') :=
  capture_no_success C _ _ sc locals next memo
-- Declaration side: a scalar check of the hoisted memory local is refused.
example (C : Contract) [FreshNames] (Γ : NCtx) (R : RefTy)
    (bound : Γ.lookupTy (Var.ofName "mv") = some (.mem R)) (v : Val C Γ.ctx .uint) :
    check C Γ .uint (.name "mv") ≠ .ok v :=
  check_mem_name_refused C Γ _ "mv" R bound v

-- Source root: `new uint256[](n)` infers the memory array from the named length equation.
example : ∃ d, Typed.infer Γ (newSyn arrTy len) =
    some ⟨.array .memory (.int IntTy.u256) none, d⟩ :=
  ⟨_, infer_newArr rfl rfl rfl rfl⟩
-- A literal length also enters only through its child equation.
example : ∃ d, Typed.infer Γ (newSyn arrTy (num 2)) =
    some ⟨.array .memory (.int IntTy.u256) none, d⟩ :=
  ⟨_, infer_newArr rfl rfl rfl rfl⟩

-- Scalar declaration: refused with an inferable length, a boolean length and a missing one.
example : StmtD.inferSimple S (k := .body) L
    (.declVar (.varDecl (.elem u256) none "z") (.some (newSyn arrTy len))) = none :=
  decl_scalar_refused S L "z" (.integer IntTy.u256) arrTy len
example : StmtD.inferSimple S (k := .body) L
    (.declVar (.varDecl (.elem .bool) none "z") (.some (newSyn arrTy (.ident "b")))) = none :=
  decl_scalar_refused S L "z" .boolean arrTy (.ident "b")
example : StmtD.inferSimple S (k := .body) L
    (.declVar (.varDecl (.elem u256) none "z") (.some (newSyn arrTy (.ident "missing")))) = none :=
  decl_scalar_refused S L "z" (.integer IntTy.u256) arrTy (.ident "missing")
-- The same refusal, computed directly by the actual Source inferencer.
example : StmtD.inferSimple S (k := .body) L
    (.declVar (.varDecl (.elem u256) none "z") (.some (newSyn arrTy len))) = none := rfl

-- Valid array-typed control: `uint256[] memory a = new uint256[](n)` is accepted.
example : ∃ sd, StmtD.inferSimple S (k := .body) L
    (.declVar (.varDecl arrTy (some .memory) "a") (.some (newSyn arrTy len))) =
      some ⟨("a", .array .memory (.int IntTy.u256) none) :: L, sd⟩ :=
  ⟨_, decl_array S L "a" rfl rfl rfl rfl rfl rfl rfl⟩

end Solidity.Examples.Lowering.Total.SuccessfulExpr.ScalarInitializerChildInference.NonScalar

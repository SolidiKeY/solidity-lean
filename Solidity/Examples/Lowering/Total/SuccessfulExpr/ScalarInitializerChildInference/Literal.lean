import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulStmt.Steps
import Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.Nat
import Solidity.Correctness.Lowering.Total.CalleeInference.Dispatch
import Solidity.Correctness.Lowering.Total.CalleeSelection
import Solidity.Correctness.Lowering.Total.ArithmeticInference.Steps

/-! Scalar initializers rooted in literals, environment reads and producer-folded constants:
kernel-checked producer folds, Source successes and the Source refusals (oversized literal,
fractional value at an integer type, negative value at an unsigned type, `msg.value` outside a
payable context) at the production context. Raw numerals carry a `Nat`, so a hex literal
reaches the producer as its value; its control is written in hex. -/
namespace Solidity.Examples.Lowering.Total.SuccessfulExpr.ScalarInitializerChildInference.Literal
open Source
open Solidity.Correctness.Lowering.Total
open Decode.SuccessfulExpr Decode.SuccessfulExpr.ScalarInitializerChildInference CallSpellExt
open Decode.SuccessfulExpr.Capture (ScalarKind ScalarDeclResult)

private def S : Source.Ctx := { env := (Syn.unit .nil).env, scope := none, locals := [] }
private def L : List (String × STy) := []
private def u8 : ScalarKind := .integer IntTy.u8
private def i8 : ScalarKind := .integer ⟨true, 8, by decide⟩

/-- The producer's fold of a raw rational tree, read off `constRat?`. -/
private def folded {e lit : RawExpr} {an ad : Int} {a : Syn .expr}
    (raw : e.constRat? = some (an, ad)) (fold : e.foldConst = .ok lit) (kind : ScalarKind)
    (C : Contract) [FreshNames] (T : Decode.Tables) (R : Registry)
    (spelled : ExprX T R lit a) :=
  scalarInit_folded (T := T) (R := R) C S L (sc := { funs := [] }) (locals := []) (next := 0)
    (memo := {}) raw fold spelled kind "z"

/-! ### Successes -/

/-- Decimal: `uint8 z = 200` folds to itself and is accepted. -/
example (C : Contract) [FreshNames] (T : Decode.Tables) (R : Registry) :
    ∃ sd, Source.StmtD.inferSimple S (k := .body) L
      (.declVar (.varDecl (.elem u8.elem) none "z") (.some (litSyn 200))) = some ⟨("z", u8.ty) :: L, sd⟩ :=
  ((folded (e := .num 200) rfl rfl u8 C T R (.num _)).2.2.2.2.2.2.2).accepted

/-- Hex-written value: `uint8 z = 0xff`, the widest accepted `uint8`. The raw numeral carries
the value 255, so its only spelling is the decimal literal; Source's hex-literal path is not
reached by the producer's numerals. -/
example (C : Contract) [FreshNames] (T : Decode.Tables) (R : Registry) :
    (∀ a, ExprX T R (.num 0xff) a → a = .lit (.num (.dec 255 0 0))) ∧
    ∃ sd, Source.StmtD.inferSimple S (k := .body) L
      (.declVar (.varDecl (.elem u8.elem) none "z") (.some (litSyn 0xff))) = some ⟨("z", u8.ty) :: L, sd⟩ :=
  ⟨fun _ h => spell_num h, ((folded (e := .num 0xff) rfl rfl u8 C T R (.num _)).2.2.2.2.2.2.2).accepted⟩

/-- Boolean: `bool z = true` bypasses capture, infers at `bool` and is accepted. -/
example (C : Contract) [FreshNames] (T : Decode.Tables) (R : Registry) :
    Typed.infer (S.at L) (.lit (.bool true)) = some ⟨.bool, .bool true⟩ ∧
      ∃ sd, Source.StmtD.inferSimple S (k := .body) L
        (.declVar (.varDecl (.elem ScalarKind.boolean.elem) none "z") (.some (.lit (.bool true)))) =
          some ⟨("z", ScalarKind.boolean.ty) :: L, sd⟩ :=
  let r := scalarInit_bool (T := T) (R := R) C S L (sc := { funs := [] }) (locals := []) (next := 0)
    (memo := {}) (.bool true) .boolean "z"
  ⟨r.2.2.1, r.2.2.2.accepted⟩

/-- Folded negation: the producer folds `-(2 * 3)` to the literal `-6`; `int8 z = -6` is
inferred at rational `-6` and accepted. -/
example (C : Contract) [FreshNames] (T : Decode.Tables) (R : Registry) :
    (RawExpr.unop .neg (.binop .mul (.num 2) (.num 3))).foldConst = .ok (.unop .neg (.num 6)) ∧
      (∃ d, Typed.infer (S.at L) (litSyn (-6)) = some ⟨.rational (Q.ofInt (-6)), d⟩) ∧
      ∃ sd, Source.StmtD.inferSimple S (k := .body) L
        (.declVar (.varDecl (.elem i8.elem) none "z") (.some (litSyn (-6)))) =
          some ⟨("z", i8.ty) :: L, sd⟩ :=
  let r := folded (e := .unop .neg (.binop .mul (.num 2) (.num 3))) rfl rfl i8 C T R (spell_litRaw (-6))
  ⟨rfl, ⟨_, r.2.2.2.2.2.1⟩, r.2.2.2.2.2.2.2.accepted⟩

/-- `int8 z = -(2 * 3)` at the user's own spelling: Source infers the producer's folded value
and accepts the declaration. -/
example (T : Decode.Tables) (R : Registry) :
    let orig : Syn .expr := .unaryPrefix .neg (.mulDivMod .mul (Decode.num 2) (Decode.num 3))
    ∃ sd, Source.StmtD.inferSimple S (k := .body) L
      (.declVar (.varDecl (.elem i8.elem) none "z") (.some orig)) = some ⟨("z", i8.ty) :: L, sd⟩ := by
  intro orig
  rcases scalarInit_folded_original (T := T) (R := R) S L
      (e := .unop .neg (.binop .mul (.num 2) (.num 3))) rfl rfl
      (.neg (.binop rfl (.num 2) (.num 3) rfl)) i8 "z" with refused | ⟨_, _, _, verdict⟩
  · exact absurd (congrArg Option.isSome refused) (by decide)
  · exact verdict.accepted

/-- `-0` folds to the plain numeral `0`. -/
example : (RawExpr.unop .neg (.num 0)).foldConst = .ok (.num 0) := rfl

/-- Environment read: `uint256 z = block.timestamp` through the magic-member spelling. -/
example (C : Contract) [FreshNames] (R : Registry) {T : Decode.Tables} {k : EnvKey}
    {sc locals next memo out locals1 next1 memo1}
    (run : captureExpr C (.env k) sc (locals, next) memo = .ok ((out, (locals1, next1)), memo1))
    (table : T.env k = some (.member (.ident "block") "timestamp")) :
    ∃ d, Typed.infer (S.at L) (.member (.ident "block") "timestamp") =
        some ⟨.int IntTy.u256, d⟩ ∧
      ∃ sd, Source.StmtD.inferSimple S (k := .body) L
        (.declVar (.varDecl (.elem (ScalarKind.integer IntTy.u256).elem) none "z")
          (.some (.member (.ident "block") "timestamp"))) =
            some ⟨("z", (ScalarKind.integer IntTy.u256).ty) :: L, sd⟩ :=
  let r := scalarInit_envMagic (R := R) C S L run (.env table) table rfl rfl rfl rfl
    (.integer IntTy.u256) "z"
  ⟨_, r.2.2.1, r.2.2.2.accepted⟩

/-- `address z = msg.sender` through the magic-member spelling. -/
example (C : Contract) [FreshNames] (R : Registry) {T : Decode.Tables} {k : EnvKey}
    {sc locals next memo out locals1 next1 memo1}
    (run : captureExpr C (.env k) sc (locals, next) memo = .ok ((out, (locals1, next1)), memo1))
    (table : T.env k = some (.member (.ident "msg") "sender")) :
    ∃ sd, Source.StmtD.inferSimple S (k := .body) L
      (.declVar (.varDecl (.elem (ScalarKind.address false).elem) none "z")
        (.some (.member (.ident "msg") "sender"))) =
          some ⟨("z", (ScalarKind.address false).ty) :: L, sd⟩ :=
  (scalarInit_envMagic (R := R) C S L run (.env table) table rfl rfl rfl rfl
    (.address false) "z").2.2.2.accepted

private def K : Source.Ctx := { S with scope := some "K" }

/-- `address z = address(this)` inside contract `K`. -/
example (C : Contract) [FreshNames] (R : Registry) {T : Decode.Tables} {k : EnvKey}
    {sc locals next memo out locals1 next1 memo1}
    (run : captureExpr C (.env k) sc (locals, next) memo = .ok ((out, (locals1, next1)), memo1))
    (table : T.env k = some Decode.thisAddress) :
    ∃ sd, Source.StmtD.inferSimple K (k := .body) L
      (.declVar (.varDecl (.elem (ScalarKind.address false).elem) none "z")
        (.some Decode.thisAddress)) = some ⟨("z", (ScalarKind.address false).ty) :: L, sd⟩ :=
  (scalarInit_selfAddress (R := R) C K L run (.env table) table rfl rfl
    (.address false) "z").2.2.2.accepted

/-- `uint256 z = address(this).balance` inside `K`; `uint8 z = address(this).balance` is refused. -/
example (C : Contract) [FreshNames] (R : Registry) {T : Decode.Tables} {k : EnvKey}
    {sc locals next memo out locals1 next1 memo1}
    (run : captureExpr C (.env k) sc (locals, next) memo = .ok ((out, (locals1, next1)), memo1))
    (table : T.env k = some Decode.thisBalance) :
    (∃ sd, Source.StmtD.inferSimple K (k := .body) L
      (.declVar (.varDecl (.elem (ScalarKind.integer IntTy.u256).elem) none "z")
        (.some Decode.thisBalance)) = some ⟨("z", (ScalarKind.integer IntTy.u256).ty) :: L, sd⟩) ∧
    Source.StmtD.inferSimple K (k := .body) L
      (.declVar (.varDecl (.elem u8.elem) none "z") (.some Decode.thisBalance)) = none :=
  ⟨(scalarInit_selfBalanceRead (R := R) C K L run (.env table) table rfl rfl
    (.integer IntTy.u256) "z").2.2.2.accepted,
   (scalarInit_selfBalanceRead (R := R) C K L run (.env table) table rfl rfl u8 "z").2.2.2.refused⟩

/-! ### Refusals -/

/-- Oversized: `uint8 z = 256` is refused by Source's range check. -/
example (C : Contract) [FreshNames] (T : Decode.Tables) (R : Registry) :
    Source.StmtD.inferSimple S (k := .body) L
      (.declVar (.varDecl (.elem u8.elem) none "z") (.some (litSyn 256))) = none :=
  ((folded (e := .num 256) rfl rfl u8 C T R (.num _)).2.2.2.2.2.2.2).refused

/-- Negative at unsigned: `uint8 z = -1` is refused. -/
example (C : Contract) [FreshNames] (T : Decode.Tables) (R : Registry) :
    Source.StmtD.inferSimple S (k := .body) L
      (.declVar (.varDecl (.elem u8.elem) none "z") (.some (litSyn (-1)))) = none :=
  ((folded (e := .unop .neg (.num 1)) rfl rfl u8 C T R (.neg (.num _))).2.2.2.2.2.2.2).refused

/-- Oversized signed: `int8 z = 128` is refused while `int8 z = -128` is accepted. -/
example (C : Contract) [FreshNames] (T : Decode.Tables) (R : Registry) :
    Source.StmtD.inferSimple S (k := .body) L
      (.declVar (.varDecl (.elem i8.elem) none "z") (.some (litSyn 128))) = none ∧
    ∃ sd, Source.StmtD.inferSimple S (k := .body) L
      (.declVar (.varDecl (.elem i8.elem) none "z") (.some (litSyn (-128)))) =
        some ⟨("z", i8.ty) :: L, sd⟩ :=
  ⟨((folded (e := .num 128) rfl rfl i8 C T R (.num _)).2.2.2.2.2.2.2).refused,
    ((folded (e := .unop .neg (.num 128)) rfl rfl i8 C T R (.neg (.num _))).2.2.2.2.2.2.2).accepted⟩

/-- Fractional at an integer type: `uint8 z = 1 / 2` is refused by the producer and by Source. -/
example (T : Decode.Tables) (R : Registry) :
    (RawExpr.binop .div (.num 1) (.num 2)).foldConst = .error "a non-integral rational constant" ∧
      Source.StmtD.inferSimple S (k := .body) L
        (.declVar (.varDecl (.elem u8.elem) none "z")
          (.some (.mulDivMod .div (Decode.num 1) (Decode.num 2)))) = none :=
  scalarInit_fraction_refused (T := T) (R := R) S L (e := .binop .div (.num 1) (.num 2)) rfl
    (.binop rfl (.num 1) (.num 2) rfl) (by decide) IntTy.u8 "z"

/-- `msg.value` outside a payable context is refused. -/
example : Typed.infer ({ S with msgValue := false }.at L) (.member (.ident "msg") "value") = none :=
  scalarInit_msgValue_refused { S with msgValue := false } L rfl rfl

end Solidity.Examples.Lowering.Total.SuccessfulExpr.ScalarInitializerChildInference.Literal

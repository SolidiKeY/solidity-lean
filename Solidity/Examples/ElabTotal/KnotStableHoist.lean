import Solidity.Correctness.Elab.KnotStable.Hoist
import Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.Leaves

/-! Kernel-checked production applications of decoder, arithmetic and conversion stability.
These checks retain an arbitrary well-founded measure and full run equality;
they do not establish recursive Hoist stability or a concrete rank. -/
namespace Solidity.Examples.ElabTotal.KnotStableHoist

variable {C : Contract} [FreshNames]
  {α : Type} [WellFoundedRelation α]
  [DecidableRel (WellFoundedRelation.rel (α := α))]

/-- The actual public decoder rejects zero arguments without invoking a recursive callback.
Only the function table is fixed; every other scope field and both state
layers remain arbitrary in the equality of complete runs. -/
theorem publicDecode_noArguments (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let scope := { sc with funs := [] }
    let e : RawExpr := .call "abi.decode" []
    (knotF C
      (ElabV2.cut μ (μ (.hoist e) scope) (knotWith μ C)) (.hoist e)).run scope =
      (knotF C (knotWith μ C) (.hoist e)).run scope := by
  dsimp only
  apply ElabKnotLaws.Hoist.decodeBadArity_dispatch
  change (true = true) ∧ (true = true) ∧ (0 : Nat) ≠ 2
  decide

/-- Two arguments select the wrong-count refusal for the internal decoder,
whose production shape needs four; this exercises its distinct name/arity
branch rather than using the public decoder's two-argument shape. -/
theorem internalDecode_twoArguments (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let scope := { sc with funs := [] }
    let e : RawExpr := .call abiDecodeName [.num 0, .num 0]
    (knotF C
      (ElabV2.cut μ (μ (.hoist e) scope) (knotWith μ C)) (.hoist e)).run scope =
      (knotF C (knotWith μ C) (.hoist e)).run scope := by
  dsimp only
  apply ElabKnotLaws.Hoist.decodeBadArity_dispatch
  change (true = true) ∧ (true = true) ∧ (2 : Nat) ≠ 4
  decide

/-- The actual public decoder rejects a tuple type even with its expected
argument count. This full-run equality keeps every published measure arbitrary
and requires no decrease for the internal call that the refusal never reaches. -/
theorem publicDecode_tupleType (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let scope := { sc with funs := [] }
    let e : RawExpr := .call "abi.decode" [.name "payload", .tuple [.name "uint256"]]
    (knotF C
      (ElabV2.cut μ (μ (.hoist e) scope) (knotWith μ C)) (.hoist e)).run scope =
      (knotF C (knotWith μ C) (.hoist e)).run scope := by
  dsimp only
  apply ElabKnotLaws.Hoist.publicDecodeTuple_dispatch
  change (true = true) ∧ ("abi.decode" = "abi.decode")
  exact ⟨rfl, rfl⟩

/-- The actual internal decoder refuses a nonnumeric offset even with four
arguments, preserving the complete run for an arbitrary published measure. -/
theorem internalDecode_nonnumericOffset (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let scope := { sc with funs := [] }
    let e : RawExpr := .call abiDecodeName [.name "payload", .name "uint256", .name "offset", .num 1]
    (knotF C
      (ElabV2.cut μ (μ (.hoist e) scope) (knotWith μ C)) (.hoist e)).run scope =
      (knotF C (knotWith μ C) (.hoist e)).run scope := by
  dsimp only
  apply ElabKnotLaws.Hoist.internalDecodeMalformed_dispatch
  change (true = true) ∧ (abiDecodeName = abiDecodeName) ∧ True
  exact ⟨rfl, rfl, True.intro⟩

/-- The actual internal decoder refuses a nonnumeric length even with four
arguments, preserving the complete run for an arbitrary published measure. -/
theorem internalDecode_nonnumericLength (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let scope := { sc with funs := [] }
    let e : RawExpr := .call abiDecodeName [.name "payload", .name "uint256", .num 0, .name "length"]
    (knotF C
      (ElabV2.cut μ (μ (.hoist e) scope) (knotWith μ C)) (.hoist e)).run scope =
      (knotF C (knotWith μ C) (.hoist e)).run scope := by
  dsimp only
  apply ElabKnotLaws.Hoist.internalDecodeMalformed_dispatch
  change (true = true) ∧ (abiDecodeName = abiDecodeName) ∧ True
  exact ⟨rfl, rfl, True.intro⟩

/-- The actual x + 1 dispatch preserves the complete run for arbitrary scope and measure. -/
theorem addition_name_literal (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let e : RawExpr := .binop .add (.name "x") (.num 1)
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  dsimp only
  apply ElabKnotLaws.Hoist.leafBinary_dispatch
  change (false = false) ∧ (false = false) ∧ True ∧ True
  exact ⟨rfl, rfl, True.intro, True.intro⟩

/-- A tuple operand exercises the production refusal path while retaining complete run equality. -/
theorem addition_tuple_operand (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let e : RawExpr := .binop .add (.tuple [.name "item"]) (.name "x")
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  dsimp only
  apply ElabKnotLaws.Hoist.leafBinary_dispatch
  change (false = false) ∧ (false = false) ∧ True ∧ True
  exact ⟨rfl, rfl, True.intro, True.intro⟩

/-- The actual 5 % 2 call remains a binary expression after folding and uses leaf dispatch. -/
theorem modulus_literals (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let e : RawExpr := .binop .mod (.num 5) (.num 2)
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  dsimp only
  apply ElabKnotLaws.Hoist.leafBinary_dispatch
  change (false = false) ∧ (false = false) ∧ True ∧ True
  exact ⟨rfl, rfl, True.intro, True.intro⟩

/-- The actual address() conversion refuses zero arguments before any callback.
The published measure and all other scope fields remain arbitrary; the equality
preserves errors and both state layers in the complete run. -/
theorem address_noArguments (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let contract := C
    let scope := { sc with funs := [] }
    let e : RawExpr := .call "address" []
    (knotF contract (ElabV2.cut μ (μ (.hoist e) scope) (knotWith μ contract)) (.hoist e)).run scope =
      (knotF contract (knotWith μ contract) (.hoist e)).run scope := by
  dsimp only
  apply ElabKnotLaws.Hoist.conversionBadArity_dispatch
  exact ⟨rfl, by decide⟩

/-- The actual E() enum conversion refuses zero arguments with the selected enum table.
The published measure and all other scope fields remain arbitrary; the equality
preserves errors and both state layers in the complete run. -/
theorem enum_noArguments (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let contract := ({ vars := [], enums := [("E", ["A", "B"])] } : Contract)
    let scope := { sc with funs := [] }
    let e : RawExpr := .call "E" []
    (knotF contract (ElabV2.cut μ (μ (.hoist e) scope) (knotWith μ contract)) (.hoist e)).run scope =
      (knotF contract (knotWith μ contract) (.hoist e)).run scope := by
  dsimp only
  apply ElabKnotLaws.Hoist.conversionBadArity_dispatch
  exact ⟨rfl, by decide⟩

/-- The actual uint16(1, 2) cast refuses two arguments before hoisting either operand.
The published measure and all other scope fields remain arbitrary; the equality
preserves errors and both state layers in the complete run. -/
theorem cast_twoArguments (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let contract := ({ vars := [] } : Contract)
    let scope := { sc with funs := [] }
    let e : RawExpr := .call "uint16" [.num 1, .num 2]
    (knotF contract (ElabV2.cut μ (μ (.hoist e) scope) (knotWith μ contract)) (.hoist e)).run scope =
      (knotF contract (knotWith μ contract) (.hoist e)).run scope := by
  dsimp only
  apply ElabKnotLaws.Hoist.conversionBadArity_dispatch
  have hn : narrowTy? "uint16" = some (.uint, 16) :=
    (Correctness.Lowering.Total.FunctionTypeRoundTrip.narrowTy?_mk _).trans (by decide)
  have hc : castTy? "uint16" = some (.uint, 16) := by
    unfold castTy?
    rw [hn]
  constructor
  · change (ElabAgree.Conversion.select _ _ "uint16" _).isSome = true
    rw [ElabAgree.Conversion.select, hc]
    rfl
  · decide

end Solidity.Examples.ElabTotal.KnotStableHoist

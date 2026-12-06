import Solidity.Correctness.Elab.KnotStable.Hoist

/-! Kernel-checked production applications of decoder stability.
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

end Solidity.Examples.ElabTotal.KnotStableHoist

import Solidity.Correctness.Elab.KnotStable.Hoist

/-! Kernel-checked production applications of decoder wrong-count stability.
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

end Solidity.Examples.ElabTotal.KnotStableHoist

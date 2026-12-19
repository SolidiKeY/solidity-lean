import Solidity.Correctness.Elab.KnotStable.HoistModularRefusal

/-! Kernel-checked production applications of the zero-modulus refusal. The
operands are recursive (effectful) expressions; the checks retain an arbitrary
well-founded measure and full run equality, and claim no recursive stability. -/
namespace Solidity.Examples.ElabTotal.KnotStableHoistModular

variable {C : Contract} [FreshNames]
  {α : Type} [WellFoundedRelation α]
  [DecidableRel (WellFoundedRelation.rel (α := α))]

/-- `addmod(x++, f(y), 0)` refuses before evaluating either recursive operand. -/
theorem addmod_zeroNumeral (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let e : RawExpr := .modular .addmod (.incDec .postInc (.name "x"))
      (.call "f" [.name "y"]) (.num 0)
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  dsimp only
  apply ElabKnotLaws.Hoist.zeroModulus_dispatch
  rfl

/-- `mulmod(f(), g(), 1 - 1)`: an exact zero constant modulus also refuses first. -/
theorem mulmod_zeroConstant (μ : ElabV2.Call → ElabScope → α) (sc : ElabScope) :
    let e : RawExpr := .modular .mulmod (.call "f" []) (.call "g" [])
      (.binop .sub (.num 1) (.num 1))
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  dsimp only
  apply ElabKnotLaws.Hoist.zeroModulus_dispatch
  exact ⟨1, rfl, by decide⟩

end Solidity.Examples.ElabTotal.KnotStableHoistModular

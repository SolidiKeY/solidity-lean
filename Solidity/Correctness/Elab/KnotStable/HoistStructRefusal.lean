import Solidity.Correctness.Elab.KnotStable.HoistConditional
import Solidity.Syntax.Elab.CallMeasure

namespace Solidity.ElabKnotLaws.Hoist

open Semantics ElabAgree.HoistConditional

attribute [local irreducible] hoistWith

/-- A builtin struct literal with the wrong number of arguments refuses before
any field is hoisted, for arbitrary (possibly recursive) arguments. The guards
are the production call routing that reaches the struct arm: no dedicated shape,
no bytes literal, no earlier builtin, no conversion, and an unshadowed struct.
The struct's own reached-site premise is vacuous at a wrong arity, so no
callback or decrease premise is needed; matching arities remain open. -/
theorem structBadArity_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.call f args) =>
        ElabAgree.Conversion.dedicated f args = false ∧ (RawExpr.call f args).bytesLit? = none ∧
          (sc.funs.all (·.1 != f) && ElabAgree.Conversion.earlierBuiltin f) = false ∧
          ElabAgree.Conversion.select C sc f args = none ∧
          (sc.funs.all (·.1 != f) && !(C.structFields f).isEmpty) = true ∧
          (C.structFields f).length ≠ args.length
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  cases folded_to : e.foldConst with
  | error err => simp only [folded_to] at selected
  | ok folded =>
    cases folded with
    | call f args =>
      simp only [folded_to] at selected
      obtain ⟨generic, bytes, earlier, conversion, hstruct, bad⟩ := selected
      rcases ElabHoist.foldConst_same_or_lit e (.call f args) folded_to with rfl | lit
      · funext st memo
        exact (struct_entry_cut_run μ (μ (.hoist (.call f args)) sc) (knotWith μ C)
          f args sc st memo generic bytes earlier conversion hstruct
          (fun same => absurd (beq_iff_eq.mp same) bad)).symm
      · cases lit
    | _ => simp only [folded_to] at selected

end Solidity.ElabKnotLaws.Hoist

import Solidity.Correctness.Elab.KnotStable.HoistConditional
import Solidity.Syntax.Elab.CallMeasure

namespace Solidity.ElabKnotLaws.Hoist

open Semantics ElabAgree.HoistConditional ElabAgree.HoistFunctionValue

attribute [local irreducible] hoistWith

/-- A call through a value refuses before any callback when it names no callee,
or when its callee is a numeral or boolean literal, which is a function value in
no context. Every reached-site premise of the landed `#callValue` producer is
vacuous then, so the cutoff and the measured knot agree on the complete run for
arbitrary (possibly recursive) arguments. Function-valued callees remain open. -/
theorem callValueRefusal_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.call f args) => f = callValueName ∧ lookupBy callValueName C.enums = none ∧
          (sc.funs.all (·.1 != callValueName) && !(C.structFields callValueName).isEmpty) = false ∧
          match args with
          | [] | .num _ :: _ | .bool _ :: _ => True
          | _ => False
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  cases folded_to : e.foldConst with
  | error err => simp only [folded_to] at selected
  | ok folded =>
    cases folded with
    | call f args =>
      simp only [folded_to] at selected
      obtain ⟨rfl, enums, struct, callee⟩ := selected
      rcases ElabHoist.foldConst_same_or_lit e (.call callValueName args) folded_to with rfl | lit
      · funext st memo
        have literal : ∀ h rest, args = h :: rest → ∀ Γ, fnTyOfExpr C Γ h = none := by
          intro h rest hargs Γ
          subst hargs
          cases h <;> simp only at callee <;>
            simp only [fnTyOfExpr, extMember?, widthPath?, Option.bind_eq_bind, Option.bind_none]
        refine (callValue_cut_run C μ (μ (.hoist (.call callValueName args)) sc) (knotWith μ C)
          sc st memo args (Entry.callValue C sc args enums struct) ?_ ?_ ?_ ?_ ?_).symm
        · intro b hb; subst hb; simp only at callee
        · intro b _ _ _ _ _ hb; subst hb; simp only at callee
        · intro g rest hg; subst hg; simp only at callee
        · intro h rest _ _ ty _ _ _ hargs _ hty
          rw [literal h rest hargs] at hty; cases hty
        · intro h rest _ _ ty _ _ _ _ _ hargs _ hty
          rw [literal h rest hargs] at hty; cases hty
      · cases lit
    | _ => simp only [folded_to] at selected

end Solidity.ElabKnotLaws.Hoist

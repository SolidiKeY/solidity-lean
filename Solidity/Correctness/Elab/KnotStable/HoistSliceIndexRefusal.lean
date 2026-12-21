import Solidity.Correctness.Elab.KnotStable.HoistConditional
import Solidity.Correctness.Elab.KnotStable.HoistArithmeticConditional
import Solidity.Correctness.Elab.HoistSliceIndexCongruence
import Solidity.Syntax.Elab.CallMeasure

namespace Solidity.ElabKnotLaws.Hoist

open Semantics ElabAgree.HoistConditional

attribute [local irreducible] hoistWith

/-- The dedicated slice-index arm refuses its tuple index before capture,
length processing or offset addition, preserving the complete run. -/
theorem sliceIndexTupleRefusal_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.call "#sliceIndex" [_, .num _, .tuple _, _]) => True
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  split at selected <;> try contradiction
  rename_i off n ts past folded_to
  have original : RawExpr.call "#sliceIndex" [off, .num n, .tuple ts, past] = e := by
    rcases ElabHoist.foldConst_same_or_lit e
        (.call "#sliceIndex" [off, .num n, .tuple ts, past]) folded_to with same | lit
    · exact same
    · cases lit
  subst e
  have refused (K : ElabAgree.DecodeKnot C) :
      (ElabAgree.callBodyRec C K).hoist (.tuple ts) =
        throw "a tuple is the right-hand side of a tuple assignment or of a `return`" := by
    funext scope st memo
    rw [structural_entry]
    change hoistWith C (ElabAgree.callBodyRec C K) (.tuple ts) scope st memo = _
    unfold hoistWith
    rfl
  funext st memo
  change hoistWith C _ (.call "#sliceIndex" [off, .num n, .tuple ts, past]) sc st memo =
    hoistWith C _ (.call "#sliceIndex" [off, .num n, .tuple ts, past]) sc st memo
  apply ElabAgree.hoistWith_sliceIndex_agree C _ _ sc off (.num n) (.tuple ts) past
  · intro s m
    rw [refused, refused]
  · intro kh Γ fresh hk _ _ _
    rcases hk with ⟨s, m, s', m', h⟩
    rw [refused] at h
    cases h
  · intro s m
    simp only [ElabAgree.Arithmetic.closed_num_eq]
  · intro kh xv hk _
    rcases hk with ⟨s, m, s', m', h⟩
    rw [refused] at h
    cases h

end Solidity.ElabKnotLaws.Hoist

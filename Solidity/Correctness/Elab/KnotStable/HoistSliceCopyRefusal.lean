import Solidity.Correctness.Elab.KnotStable.HoistConditional
import Solidity.Correctness.Elab.HoistSliceCopyCongruence
import Solidity.Syntax.Elab.CallMeasure

namespace Solidity.ElabKnotLaws.Hoist

open Semantics ElabAgree.HoistConditional

attribute [local irreducible] hoistWith

/-- The dedicated slice-copy arm preserves shared fresh capture, including
its errors and resulting state, then refuses a tuple view before any recursive
callback or evaluation of tuple-contained effects. -/
theorem sliceCopyTupleRefusal_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.call "#sliceCopy" [.tuple _]) => True
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  split at selected <;> try contradiction
  rename_i ts folded_to
  have original : RawExpr.call "#sliceCopy" [.tuple ts] = e := by
    rcases ElabHoist.foldConst_same_or_lit e
        (.call "#sliceCopy" [.tuple ts]) folded_to with same | lit
    · exact same
    · cases lit
  subst e
  funext st memo
  change hoistWith C _ (.call "#sliceCopy" [.tuple ts]) sc st memo =
    hoistWith C _ (.call "#sliceCopy" [.tuple ts]) sc st memo
  apply ElabAgree.hoistWith_sliceCopy_agree C _ _ sc (.tuple ts)
  · intro t opened _ hopen
    change Except.error "internal: a slice descriptor" = Except.ok opened at hopen
    contradiction
  · intro t opened P Γ E p L j r copy hopen
    change Except.error "internal: a slice descriptor" = Except.ok opened at hopen
    contradiction

end Solidity.ElabKnotLaws.Hoist

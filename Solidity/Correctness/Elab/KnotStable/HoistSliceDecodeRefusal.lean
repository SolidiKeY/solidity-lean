import Solidity.Correctness.Elab.KnotStable.HoistConditional
import Solidity.Correctness.Elab.HoistViewCongruence
import Solidity.Syntax.Elab.CallMeasure

namespace Solidity.ElabKnotLaws.Hoist

open Semantics ElabAgree.HoistConditional

attribute [local irreducible] hoistWith

/-- The dedicated slice-decode arm preserves shared fresh capture, including
its errors and resulting state, then refuses a tuple view before any recursive
callback or evaluation of tuple-contained or trailing-argument effects. -/
theorem sliceDecodeTupleRefusal_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.call "#sliceDecode" (.tuple _ :: _)) => True
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  split at selected <;> try contradiction
  rename_i ts rest folded_to
  have original : RawExpr.call "#sliceDecode" (.tuple ts :: rest) = e := by
    rcases ElabHoist.foldConst_same_or_lit e
        (.call "#sliceDecode" (.tuple ts :: rest)) folded_to with same | lit
    · exact same
    · cases lit
  subst e
  have noopen (out : SliceView × List RawStmt)
      (ho : ElabAgree.Out sc (ElabAgree.sliceDecodeOpen (.tuple ts)) out) : False := by
    obtain ⟨fresh, _, opened⟩ :=
      ElabAgree.sliceDecodeOpen_origin sc (.tuple ts) out ho
    simp [inlineSliceOpen] at opened
  funext st memo
  change hoistWith C _ (.call "#sliceDecode" (.tuple ts :: rest)) sc st memo =
    hoistWith C _ (.call "#sliceDecode" (.tuple ts :: rest)) sc st memo
  apply ElabAgree.hoistWith_sliceDecode_agree C _ _ sc (.tuple ts) rest
  · intro opened ho
    exact (noopen opened ho).elim
  · intro out ho
    unfold ElabAgree.sliceDecodePrefix at ho
    obtain ⟨opened, hopen, _⟩ := ElabAgree.Out.bind ho
    exact (noopen opened hopen).elim

end Solidity.ElabKnotLaws.Hoist

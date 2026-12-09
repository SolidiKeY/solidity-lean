import Solidity.Correctness.Elab.KnotStable.HoistConditional
import Solidity.Correctness.Elab.KnotStable.HoistArithmeticConditional
import Solidity.Correctness.Elab.HoistViewCongruence
import Solidity.Syntax.Elab.CallMeasure

namespace Solidity.ElabKnotLaws.Hoist

open Semantics ElabAgree.HoistConditional

attribute [local irreducible] hoistWith

/-- The dedicated bytes-index arm preserves the shared numeric-base capture,
including its errors and returned state, then refuses its tuple index before
byte extraction or evaluation of tuple-contained effects. -/
theorem bytesIndexTupleIndexRefusal_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.call "#bytesIndex" [.num _, .tuple _, .num _]) => True
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  split at selected <;> try contradiction
  rename_i b ts n folded_to
  have original : RawExpr.call "#bytesIndex" [.num b, .tuple ts, .num n] = e := by
    rcases ElabHoist.foldConst_same_or_lit e
        (.call "#bytesIndex" [.num b, .tuple ts, .num n]) folded_to with same | lit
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
  change hoistWith C _ (.call "#bytesIndex" [.num b, .tuple ts, .num n]) sc st memo =
    hoistWith C _ (.call "#bytesIndex" [.num b, .tuple ts, .num n]) sc st memo
  apply ElabAgree.hoistWith_bytesIndex_agree C _ _ sc (.num b) (.tuple ts) n
  · intro s m
    simp only [ElabAgree.Arithmetic.closed_num_eq]
  · intro s m
    rw [refused, refused]
  · intro bh ih bc ic _ hi _ _
    rcases hi with ⟨s, m, s', m', h⟩
    rw [refused] at h
    cases h

end Solidity.ElabKnotLaws.Hoist

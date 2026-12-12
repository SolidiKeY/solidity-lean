import Solidity.Correctness.Elab.KnotStable.HoistConditional
import Solidity.Correctness.Elab.KnotStable.HoistArithmeticConditional
import Solidity.Correctness.Elab.HoistViewCongruence
import Solidity.Syntax.Elab.CallMeasure

namespace Solidity.ElabKnotLaws.Hoist

open Semantics ElabAgree.HoistConditional

attribute [local irreducible] hoistWith

/-- A zero-offset descriptor opens with an empty prelude. Its numeric or tuple
endpoint is the actual resumed length expression. Shared fresh-capture errors
and resulting state are retained, and tuple-contained effects are not run. -/
theorem sliceDescriptorLength_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.call "#sliceLength" [.call "#sliceDesc" [.name _, .num 0, endpoint]]) =>
          match endpoint with
          | .num .. | .tuple .. => True
          | _ => False
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  split at selected <;> try contradiction
  rename_i base endpoint folded_to
  have original : RawExpr.call "#sliceLength"
      [.call "#sliceDesc" [.name base, .num 0, endpoint]] = e := by
    rcases ElabHoist.foldConst_same_or_lit e
        (.call "#sliceLength" [.call "#sliceDesc" [.name base, .num 0, endpoint]])
        folded_to with same | lit
    · exact same
    · cases lit
  subst e
  let view : RawExpr := .call "#sliceDesc" [.name base, .num 0, endpoint]
  let v : SliceView := ⟨base, .num 0, endpoint⟩
  have opening (out : SliceView × List RawStmt)
      (ho : ElabAgree.Out sc (ElabAgree.sliceDecodeOpen view) out) : out = (v, []) := by
    obtain ⟨fresh, _, opened⟩ := ElabAgree.sliceDecodeOpen_origin sc view out ho
    change Except.ok (v, []) = Except.ok out at opened
    exact (Except.ok.inj opened).symm
  have length : v.len = endpoint := by
    cases endpoint <;> rfl
  have child (K L : ElabAgree.DecodeKnot C) :
      ElabAgree.Agree sc ((ElabAgree.callBodyRec C K).hoist endpoint)
        ((ElabAgree.callBodyRec C L).hoist endpoint) := by
    cases endpoint <;> try contradiction
    case num n =>
      intro st memo
      simp only [ElabAgree.Arithmetic.closed_num_eq]
    case tuple ts =>
      have refused (J : ElabAgree.DecodeKnot C) :
          (ElabAgree.callBodyRec C J).hoist (.tuple ts) =
            throw "a tuple is the right-hand side of a tuple assignment or of a `return`" := by
        funext scope st memo
        rw [structural_entry]
        change hoistWith C (ElabAgree.callBodyRec C J) (.tuple ts) scope st memo = _
        unfold hoistWith
        rfl
      intro st memo
      rw [refused, refused]
  funext st memo
  change hoistWith C _ (.call "#sliceLength" [view]) sc st memo =
    hoistWith C _ (.call "#sliceLength" [view]) sc st memo
  apply ElabAgree.hoistWith_sliceLength_agree C _ _ sc view
  · intro out ho
    rw [opening out ho]
    intro s m
    rfl
  · intro out ho
    unfold ElabAgree.sliceDecodePrefix at ho
    obtain ⟨opened, hopen, ho⟩ := ElabAgree.Out.bind ho
    rw [opening opened hopen] at ho
    obtain ⟨P, _, hret⟩ := ElabAgree.Out.bind ho
    rw [ElabAgree.Out.pure_value hret]
    rw [show (v, P).fst.len = endpoint from length]
    exact child (ElabV2.cut μ (μ (.hoist (.call "#sliceLength" [view])) sc)
      (knotWith μ C)) (knotWith μ C)

/-- Numeric descriptor endpoints resume the actual truncated subtraction.
This preserves the internal production run, including fresh-capture errors
and state; it does not assert source-level validity of reversed bounds. -/
theorem sliceDescriptorNumericLength_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.call "#sliceLength" [.call "#sliceDesc" [.name _, .num _, .num _]]) => True
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  split at selected <;> try contradiction
  rename_i base off fin folded_to
  have original : RawExpr.call "#sliceLength"
      [.call "#sliceDesc" [.name base, .num off, .num fin]] = e := by
    rcases ElabHoist.foldConst_same_or_lit e
        (.call "#sliceLength" [.call "#sliceDesc" [.name base, .num off, .num fin]])
        folded_to with same | lit
    · exact same
    · cases lit
  subst e
  let view : RawExpr := .call "#sliceDesc" [.name base, .num off, .num fin]
  let v : SliceView := ⟨base, .num off, .num fin⟩
  have opening (out : SliceView × List RawStmt)
      (ho : ElabAgree.Out sc (ElabAgree.sliceDecodeOpen view) out) : out = (v, []) := by
    obtain ⟨fresh, _, opened⟩ := ElabAgree.sliceDecodeOpen_origin sc view out ho
    change Except.ok (v, []) = Except.ok out at opened
    exact (Except.ok.inj opened).symm
  have length : v.len = .num (fin - off) := by
    cases off <;> rfl
  have child (K L : ElabAgree.DecodeKnot C) :
      ElabAgree.Agree sc ((ElabAgree.callBodyRec C K).hoist (.num (fin - off)))
        ((ElabAgree.callBodyRec C L).hoist (.num (fin - off))) := by
    intro s m
    simp only [ElabAgree.Arithmetic.closed_num_eq]
  funext st memo
  change hoistWith C _ (.call "#sliceLength" [view]) sc st memo =
    hoistWith C _ (.call "#sliceLength" [view]) sc st memo
  apply ElabAgree.hoistWith_sliceLength_agree C _ _ sc view
  · intro out ho
    rw [opening out ho]
    intro s m
    rfl
  · intro out ho
    unfold ElabAgree.sliceDecodePrefix at ho
    obtain ⟨opened, hopen, ho⟩ := ElabAgree.Out.bind ho
    rw [opening opened hopen] at ho
    obtain ⟨P, _, hret⟩ := ElabAgree.Out.bind ho
    rw [ElabAgree.Out.pure_value hret]
    rw [show (v, P).fst.len = .num (fin - off) from length]
    exact child (ElabV2.cut μ (μ (.hoist (.call "#sliceLength" [view])) sc)
      (knotWith μ C)) (knotWith μ C)

/-- Zero-offset descriptors resume their actual name, boolean or environment
endpoint. Shared opening errors and state are preserved; internal-path
stability does not establish source admission or bounds validity. -/
theorem sliceDescriptorLeafLength_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.call "#sliceLength" [.call "#sliceDesc" [.name _, .num 0, endpoint]]) =>
          match endpoint with
          | .name .. | .bool .. | .env .. => True
          | _ => False
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  split at selected <;> try contradiction
  rename_i base endpoint folded_to
  have original : RawExpr.call "#sliceLength"
      [.call "#sliceDesc" [.name base, .num 0, endpoint]] = e := by
    rcases ElabHoist.foldConst_same_or_lit e
        (.call "#sliceLength" [.call "#sliceDesc" [.name base, .num 0, endpoint]])
        folded_to with same | lit
    · exact same
    · cases lit
  subst e
  let view : RawExpr := .call "#sliceDesc" [.name base, .num 0, endpoint]
  let v : SliceView := ⟨base, .num 0, endpoint⟩
  have opening (out : SliceView × List RawStmt)
      (ho : ElabAgree.Out sc (ElabAgree.sliceDecodeOpen view) out) : out = (v, []) := by
    obtain ⟨fresh, _, opened⟩ := ElabAgree.sliceDecodeOpen_origin sc view out ho
    change Except.ok (v, []) = Except.ok out at opened
    exact (Except.ok.inj opened).symm
  have length : v.len = endpoint := by
    cases endpoint <;> rfl
  have child (cutoff : α) :
      ElabAgree.Agree sc
        ((ElabAgree.callBodyRec C (ElabV2.cut μ cutoff (knotWith μ C))).hoist endpoint)
        ((ElabAgree.callBodyRec C (knotWith μ C)).hoist endpoint) := by
    intro st memo
    have leaf_run := leaf_cut_run μ cutoff (knotWith μ C) endpoint endpoint sc st memo
    cases endpoint <;> try contradiction
    all_goals
      simp only [structural_entry]
      exact leaf_run rfl trivial
  funext st memo
  change hoistWith C _ (.call "#sliceLength" [view]) sc st memo =
    hoistWith C _ (.call "#sliceLength" [view]) sc st memo
  apply ElabAgree.hoistWith_sliceLength_agree C _ _ sc view
  · intro out ho
    rw [opening out ho]
    intro s m
    rfl
  · intro out ho
    unfold ElabAgree.sliceDecodePrefix at ho
    obtain ⟨opened, hopen, ho⟩ := ElabAgree.Out.bind ho
    rw [opening opened hopen] at ho
    obtain ⟨P, _, hret⟩ := ElabAgree.Out.bind ho
    rw [ElabAgree.Out.pure_value hret]
    rw [show (v, P).fst.len = endpoint from length]
    exact child (μ (.hoist (.call "#sliceLength" [view])) sc)

end Solidity.ElabKnotLaws.Hoist

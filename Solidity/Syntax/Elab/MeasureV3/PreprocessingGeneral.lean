import Solidity.Syntax.Elab.MeasureV3.Preprocessing

/-!
# Byte preprocessing heights for arbitrary fresh names

Staging module for the statement-height bounds that
`Solidity.Correctness.Elab.KnotEdges` proves for every `FreshNames` instance.
The statements are exactly those of `KnotEdges`; the composing consolidation
moves them into `MeasureV3.Preprocessing`. Function preprocessing reuses
`ElabV3.fnPure_weighted_height_fresh`. The recursive byte-expression bound
`bytesPure_weighted_height_fresh` is not staged here: the byte statement and
whole-stage bounds take it as the premise `byteHeight`.
-/

namespace Solidity.ElabV3.PreprocessingGeneral

open Semantics
open ElabCallHeight (implicitByteCast_height)

private theorem byteBind_ok {α β : Type} {x : Except String α}
    {f : α → Except String β} {b : β} (run : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error err => cases run
  | ok a => exact ⟨a, rfl, run⟩

section FunctionPreprocessing

variable [FreshNames]

/-- Both branches of the actual function pass bound the whole statement at the
context read by that pass, including the direct callee's cost. -/
theorem fnStmt_entry_stmtHeight_fresh (C : Contract) (Γ : ECtx) (s out : RawStmt)
    (run : (match s with
      | .call (.name f) args => if f == callValueName then do
          let e ← fnPure C Γ (.call f args)
          pure (RawStmt.call (.name f) (match e with | .call _ as => as | _ => args))
        else s.mapExprsM (fnPure C Γ)
      | _ => s.mapExprsM (fnPure C Γ)) = .ok out) :
    ElabV2.stmtHeight out ≤ 12 * ElabV2.stmtHeight s + 9 := by
  have mapped (a b : RawStmt) (h : a.mapExprsM (fnPure C Γ) = .ok b) :
      ElabV2.stmtHeight b ≤ 12 * ElabV2.stmtHeight a + 9 :=
    RawStmt.mapExprsM_stmtHeight (fnPure C Γ) a b h 12 0 (by decide)
      (fun a b h => by simpa only [Nat.add_zero] using fnPure_weighted_height_fresh C Γ a b h)
  split at run
  next f args =>
    split at run
    · obtain ⟨e, he, finish⟩ := byteBind_ok run
      cases finish
      have measured := fnPure_weighted_height_fresh C Γ _ e he
      have reserve := ElabV3.call_cost_le f
      cases e <;> simp only [ElabV2.stmtHeight, ElabCallHeight.height] at measured ⊢ <;> omega
    · exact mapped _ _ run
  next => exact mapped _ _ run

end FunctionPreprocessing

/-- Byte statement preprocessing bounds the maximum of its own expressions for
any fresh-name spelling, given the recursive byte-expression bound. An
expected-width conversion adds at most ten height units. -/
theorem bytesStmt_weighted_height_of_byteHeight [FreshNames] (C : Contract) (Γ : ECtx)
    (byteHeight : ∀ a b, bytesPure C Γ a = .ok b →
      ElabCallHeight.height b ≤ 16 * ElabCallHeight.height a)
    (s out : RawStmt) (h : bytesStmt C Γ s = .ok out) :
    ElabCallHeight.heights out.exprs ≤ 16 * ElabCallHeight.heights s.exprs + 10 := by
  unfold bytesStmt at h
  obtain ⟨m, hm, h⟩ := byteBind_ok h
  have hb := ElabV3.mapExprsM_weighted_height 16 (by decide) (bytesPure C Γ) byteHeight s m hm
  split at h
  case h_5 => cases h; omega
  all_goals
    obtain ⟨c, hc, h⟩ := byteBind_ok h
    cases h
    have := implicitByteCast_height C Γ _ _ _ c hc
    simp only [RawStmt.exprs, ElabCallHeight.heights, Option.toList_some] at hb ⊢
    omega

/-- At the actual byte and narrow preprocessing boundary before hoisting, the
recursive byte-expression bound suffices for the whole statement. Child blocks
remain unchanged, and the bound includes the outgoing direct callee's cost. -/
theorem bytesStmt_narrow_stmtHeight_of_byteHeight [FreshNames]
    (C : Contract) (Γb Γn : ECtx) (unc : Bool) (s mid out : RawStmt)
    (bytes : bytesStmt C Γb s = .ok mid)
    (narrow : mid.mapExprsM (narrowPure C unc Γn) = .ok out)
    (byteHeight : ∀ a b, bytesPure C Γb a = .ok b →
      ElabCallHeight.height b ≤ 16 * ElabCallHeight.height a) :
    ElabV2.stmtHeight out ≤ 176 * ElabV2.stmtHeight s + 119 := by
  have hb := bytesStmt_weighted_height_of_byteHeight C Γb byteHeight s mid bytes
  have hn := ElabV3.mapExprsM_weighted_height 11 (by decide) (narrowPure C unc Γn)
    (fun a b h => (ElabNarrowBounds.narrowPure_height_le_fresh C unc Γn a b h :
      ElabCallHeight.height b ≤ 11 * ElabCallHeight.height a)) mid out narrow
  have hs := ElabV2.exprs_le_stmtHeight s
  exact RawStmt.stmtHeight_le_of_blocks_eq (n := 176 * ElabV2.stmtHeight s + 110)
    ((RawStmt.mapExprsM_blocks _ mid out narrow).trans (RawStmt.bytesStmt_blocks C Γb s mid bytes))
    (by omega) (by omega)

/-- The whole function stage before hoisting: statement-entry function
preprocessing, then byte and narrow preprocessing, bounds the whole statement
height for any fresh-name spelling, given the recursive byte-expression bound.
Child blocks are unchanged by these passes. -/
theorem fnStmt_bytes_narrow_stmtHeight_of_byteHeight [FreshNames]
    (C : Contract) (Γf Γb Γn : ECtx) (unc : Bool) (s f mid out : RawStmt)
    (entry : (match s with
      | .call (.name g) args => if g == callValueName then do
          let e ← fnPure C Γf (.call g args)
          pure (RawStmt.call (.name g) (match e with | .call _ as => as | _ => args))
        else s.mapExprsM (fnPure C Γf)
      | _ => s.mapExprsM (fnPure C Γf)) = .ok f)
    (bytes : bytesStmt C Γb f = .ok mid)
    (narrow : mid.mapExprsM (narrowPure C unc Γn) = .ok out)
    (byteHeight : ∀ a b, bytesPure C Γb a = .ok b →
      ElabCallHeight.height b ≤ 16 * ElabCallHeight.height a) :
    ElabV2.stmtHeight out ≤ 2112 * ElabV2.stmtHeight s + 1703 := by
  have := fnStmt_entry_stmtHeight_fresh C Γf s f entry
  have := bytesStmt_narrow_stmtHeight_of_byteHeight C Γb Γn unc f mid out bytes narrow byteHeight
  omega

/-! The `KnotEdges` statements, verbatim, follow from the staged theorems. -/

section KnotEdgesStatements

variable [FreshNames]

example (C : Contract) (Γ : ECtx) (s out : RawStmt)
    (run : (match s with
      | .call (.name f) args => if f == callValueName then do
          let e ← fnPure C Γ (.call f args)
          pure (RawStmt.call (.name f) (match e with | .call _ as => as | _ => args))
        else s.mapExprsM (fnPure C Γ)
      | _ => s.mapExprsM (fnPure C Γ)) = .ok out) :
    ElabV2.stmtHeight out ≤ 12 * ElabV2.stmtHeight s + 9 :=
  fnStmt_entry_stmtHeight_fresh C Γ s out run

example (C : Contract) (Γb Γn : ECtx) (unc : Bool) (s mid out : RawStmt)
    (bytes : bytesStmt C Γb s = .ok mid)
    (narrow : mid.mapExprsM (narrowPure C unc Γn) = .ok out)
    (byteHeight : ∀ a b, bytesPure C Γb a = .ok b →
      ElabCallHeight.height b ≤ 16 * ElabCallHeight.height a) :
    ElabV2.stmtHeight out ≤ 176 * ElabV2.stmtHeight s + 119 :=
  bytesStmt_narrow_stmtHeight_of_byteHeight C Γb Γn unc s mid out bytes narrow byteHeight

end KnotEdgesStatements

end Solidity.ElabV3.PreprocessingGeneral

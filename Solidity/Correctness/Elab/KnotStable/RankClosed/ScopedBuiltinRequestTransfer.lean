import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryDepthHoist
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryLevelHoist
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryRank
import Solidity.Correctness.Elab.KnotStable.RankClosed.RankInsert

/-!
# The two guarded builtin expression requests

`recover_iff` and `slot_iff` give the transfer at the rank with opened-slice depth before the
leading charge and spread before the payment. They give the exact comparisons to supply at
ties, with an arbitrary last component and arbitrary spread charges. At `erc7201`, spread
ties because all five synthesized calls are unary. At `ecrecover`, a spread tie test only
needs the name comparison for lists of two or more arguments. `recover_added_iff` and
`slot_added_iff` give the same conditions when depth is added to the leading charge.
`recover_last` and `slot_last` discharge the last comparison when it is `CallTrailing.last`
over a base that follows the refined potential.
-/

namespace Solidity.ElabKnotLaws.RankClosed.ScopedBuiltinRequestTransfer
open Semantics ElabV2 ElabV3 ElabAgree HoistBuiltinDecreases
open DispatchReserve (Light Scheme scheme scheme_call scheme_light value charged)
open EntryDepthHoist (paid paid_bare paid_dispatch paid_low)
open EntryEnumNames (spread wide wides)
open RankInsert (Low inserted added)
open ScopedEntryRoute (ScopedRequest)
open StatementLexLift (stays_nat_iff)

variable {C : Contract} {sc : ElabScope} {d : ElabScope → String → Nat}
  {α : Type} [WellFoundedRelation α] {q : Call → ElabScope → α}
  {t : Call → ElabScope → Nat} {args : List RawExpr} {a : RawExpr}

local notation "recoverIn" => Call.hoist (RawExpr.call "ecrecover" args)
local notation "recoverOut" => Call.hoist (RawExpr.call "abi.encode" args)
local notation "slotIn" => Call.hoist (RawExpr.call "erc7201" [a])
local notation "slotOut" => Call.hoist (erc7201Synth a)
local notation "lead" => value EntryRank.leading
local notation "pay" => value RaisedEntry.payment

/-- At a light scheme, the shared operand cancels and all five call charges remain. -/
theorem slot_charge_iff {S : ElabScope → Scheme} (light : Light (S sc)) :
    value S slotOut sc ≤ value S slotIn sc ↔
      2 * (S sc).w.call "uint256" + 2 * (S sc).w.call "keccak256" +
        (S sc).w.call "abi.encode" ≤ (S sc).w.call "erc7201" := by
  rw [EntryScoped.slot_value light]
  simp only [value, exprPotential, exprPotentials, Nat.max_zero]
  omega

/-- The spread comparison depends on the new head only at wide arities. -/
theorem recover_spread_iff :
    spread d recoverOut sc ≤ spread d recoverIn sc ↔
      (2 ≤ args.length → d sc "abi.encode" ≤ d sc "ecrecover") := by
  by_cases wideArgs : 2 ≤ args.length
  · simp only [spread, charged, LoopCodings.most, wide, Nat.max_zero, if_true, wideArgs,
      true_implies, Nat.add_le_add_iff_right]
  · simp only [spread, charged, LoopCodings.most, wide, Nat.max_zero, if_false,
      wideArgs, false_implies, Nat.zero_add, Nat.le_refl]

/-- Every call in the actual masking expression has one argument. -/
theorem slot_spread : spread d slotOut sc = spread d slotIn sc := by
  simp only [spread, charged, LoopCodings.most, erc7201Synth, wide, wides,
    List.length_cons, List.length_nil, show ¬ 2 ≤ 1 by decide, if_false,
    Nat.zero_add, Nat.max_zero]

/-- The guarded source head pays for the encoding at the landed reserved spread charges. -/
theorem recover_reserved_spread (free : RaisedEntry.Undeclared sc "ecrecover") :
    spread DecodeDeclaredSlice.reservedV2 recoverOut sc ≤
      spread DecodeDeclaredSlice.reservedV2 recoverIn sc := by
  apply (recover_spread_iff (d := DecodeDeclaredSlice.reservedV2)).mpr
  intro _
  rw [EntryEnumNames.charged_one (f := "ecrecover") (by decide) free]
  exact EntryEnumNames.reservedV2_le_one sc "abi.encode"

private theorem recover_depth (free : RaisedEntry.Undeclared sc "ecrecover") :
    EntryDepthHoist.level recoverOut sc ≤ EntryDepthHoist.level recoverIn sc := by
  apply (EntryScoped.recover_iff (S := fun sc => scheme (paid sc) (paid sc) .leading) args).mpr
  simp only [scheme_call]
  rw [paid_dispatch (.inr free) (not_or.mpr ⟨RaisedEntry.unwritten rfl (by decide), by decide⟩)]
  exact paid_low sc "abi.encode"

private theorem slot_depth (free : RaisedEntry.Undeclared sc "erc7201") :
    EntryDepthHoist.level slotOut sc ≤ EntryDepthHoist.level slotIn sc := by
  have word : TryPushCodings.Written "uint256" :=
    .primitive (.inr (.inl (by unfold castTy?; cases narrowTy? "uint256" <;> rfl)))
  apply (slot_charge_iff (S := fun sc => scheme (paid sc) (paid sc) .leading) (scheme_light ..)).mpr
  simp only [scheme_call, paid_bare (.inl word), paid_bare (.inl (.fixed
    (by decide : "keccak256" ∈ TryPushCodings.fixedNames))), Nat.mul_zero, Nat.zero_add]
  rw [paid_dispatch (.inr free) (not_or.mpr ⟨RaisedEntry.unwritten rfl (by decide), by decide⟩)]
  exact paid_low sc "abi.encode"

private theorem entry (C : Contract) :
    ScopedEntryRoute.MemberScoped C (fun _ _ => False) (EntryRank.rank (FreshCallValue.refined C)) ∧
    ScopedEntryRoute.EarlyScoped (fun _ _ => False) (EntryRank.rank (FreshCallValue.refined C)) :=
  EntryScoped.entry_fields nofun nofun nofun

private theorem recover_base (free : RaisedEntry.Undeclared sc "ecrecover") :
    Low (EntryRank.rank (FreshCallValue.refined C)) recoverOut sc recoverIn sc :=
  (entry C).1.request sc _ _ (ScopedRequest.ecrecover args free)

private theorem slot_base (free : RaisedEntry.Undeclared sc "erc7201") :
    Low (EntryRank.rank (FreshCallValue.refined C)) slotOut sc slotIn sc :=
  (entry C).2.request sc _ _ ⟨fun _ => free, EarlyRequest.erc7201 a⟩

/-- The guarded member request at the inserted rank. The spread inequality is needed
only at a depth and leading tie. The last component drops only if payment ties as well. -/
theorem recover_iff (C : Contract) (free : RaisedEntry.Undeclared sc "ecrecover") :
    Low (inserted EntryDepthHoist.level lead (spread d) pay q) recoverOut sc recoverIn sc ↔
      (EntryDepthHoist.level recoverOut sc = EntryDepthHoist.level recoverIn sc → lead recoverOut sc = lead recoverIn sc →
        (2 ≤ args.length → d sc "abi.encode" ≤ d sc "ecrecover") ∧
        (spread d recoverOut sc = spread d recoverIn sc → pay recoverOut sc = pay recoverIn sc →
          Low q recoverOut sc recoverIn sc)) := by
  rw [RankInsert.inserted_iff (recover_base (C := C) free), stays_nat_iff, and_iff_right (recover_depth free)]
  simp only [stays_nat_iff, recover_spread_iff]

/-- The guarded early request at the inserted rank. Spread always ties at this request. -/
theorem slot_iff (C : Contract) (free : RaisedEntry.Undeclared sc "erc7201") :
    Low (inserted EntryDepthHoist.level lead (spread d) pay q) slotOut sc slotIn sc ↔
      (EntryDepthHoist.level slotOut sc = EntryDepthHoist.level slotIn sc → lead slotOut sc = lead slotIn sc →
        pay slotOut sc = pay slotIn sc → Low q slotOut sc slotIn sc) := by
  rw [RankInsert.inserted_iff (slot_base (C := C) free), stays_nat_iff, and_iff_right (slot_depth free)]
  simp only [stays_nat_iff, slot_spread, Nat.le_refl, true_and, true_implies]

/-- The guarded member request has the same exact conditions with the two front counts added. -/
theorem recover_added_iff (free : RaisedEntry.Undeclared sc "ecrecover") :
    Low (added EntryDepthHoist.level lead (spread d) pay q) recoverOut sc recoverIn sc ↔
      Low (inserted EntryDepthHoist.level lead (spread d) pay q) recoverOut sc recoverIn sc :=
  RankInsert.added_iff_inserted (recover_depth free)
    ((EntryScoped.recover_iff args).mpr ((EntryScoped.leading_meets EntryScoped.raised_names sc).recover free))

/-- The guarded early request has the same exact conditions with the two front counts added. -/
theorem slot_added_iff (free : RaisedEntry.Undeclared sc "erc7201") :
    Low (added EntryDepthHoist.level lead (spread d) pay q) slotOut sc slotIn sc ↔
      Low (inserted EntryDepthHoist.level lead (spread d) pay q) slotOut sc slotIn sc :=
  RankInsert.added_iff_inserted (slot_depth free)
    (EntryScoped.early_le (EntryScoped.leading_meets EntryScoped.raised_names sc)
      (fun _ => free) (.erc7201 a))

/-- The trailing charge does not prevent the decrease of the guarded encoding request. -/
theorem recover_last [FreshNames] (base : CallTrailing.Follows C t)
    (_free : RaisedEntry.Undeclared sc "ecrecover") :
    CallTrailing.last C t recoverOut sc < CallTrailing.last C t recoverIn sc := by
  have request : MemberRequest C (.call "ecrecover" args) (.call "abi.encode" args) := .ecrecover args
  have low : FreshCallValue.refined C recoverOut sc < FreshCallValue.refined C recoverIn sc :=
    (RefinedPotential.refined_bounds C).request sc _ _ request
  exact CallTrailing.transfer base (base _ _ _ _ low) (Nat.le_of_lt low)
    (EntryLevelHoist.route_level (R := fun _ _ => False) nofun (.member request))

/-- The trailing charge does not prevent the decrease to the actual masking expression. -/
theorem slot_last [FreshNames] (base : CallTrailing.Follows C t)
    (_free : RaisedEntry.Undeclared sc "erc7201") :
    CallTrailing.last C t slotOut sc < CallTrailing.last C t slotIn sc := by
  have request := EarlyRequest.erc7201 a
  have low : FreshCallValue.refined C slotOut sc < FreshCallValue.refined C slotIn sc :=
    (RefinedPotential.refined_early C).request sc _ _ request
  exact CallTrailing.transfer base (base _ _ _ _ low) (Nat.le_of_lt low)
    (EntryLevelHoist.route_level (R := fun _ _ => False) nofun (.early request))


end Solidity.ElabKnotLaws.RankClosed.ScopedBuiltinRequestTransfer

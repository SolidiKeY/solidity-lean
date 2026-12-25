import Solidity.Correctness.Elab.KnotStable.HoistBuiltinDecreases.Decodings
import Solidity.Correctness.Elab.KnotStable.HoistBuiltinDecreases.Slices

/-!
# The call entry, in any well-founded order

Every route of `CallEntryBelow` before the ordinary tail (`CallTailBelow`), at
`ElabV3.weightedRank C p` with the call's own rank as cutoff: arrays, byte
literals, slices, hashes, early built-ins, encodings and decoding. `CallBounds`
collects what a potential owes them, all raw syntax. The tail stays a hypothesis,
as does that the knot's hoisted outputs lie in `R` (`OutputsWithin`). This defines
no `rankV3` and does not prove `Solidity.Goals.elabKernelTotal`.
-/
namespace Solidity.ElabAgree.HoistBuiltinDecreases
open Semantics HoistConditional
variable {C : Contract} {R : RawExpr → RawExpr → Prop}
  {α : Type} [WellFoundedRelation α] {p : ElabV2.Call → ElabScope → α}

/-- The bounds of every route before the tail. -/
structure CallBounds (C : Contract) (R : RawExpr → RawExpr → Prop)
    (p : ElabV2.Call → ElabScope → α) :
    Prop where
  trans : Transitive α
  structural : BuiltinBoundsV2 (MemberRequest C) (Generated R) p
  early : BuiltinBoundsV2 EarlyRequest (EarlyGenerated R) p
  encode : BuiltinBoundsV2 EncodeInput (EncodeGenerated R) p
  decode : BuiltinBoundsV2 DecodeRequest (DecodeGenerated R) p
  slice : BuiltinBoundsV2 (SliceRequest R) (SliceGenerated R) p

variable [FreshNames]

/-- **The call entry**, from the bounds and the decreases of the ordinary tail. -/
theorem callEntry_belowV2 (B : CallBounds C R p) {k : DecodeKnot C} (out : OutputsWithin R k)
    (f : String) (args : List RawExpr) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (tail : Conversion.dedicated f args = false → (RawExpr.call f args).bytesLit? = none →
      (sc.funs.all (·.1 != f) = true → Conversion.earlierBuiltin f = false) →
      CallTailBelow (ElabV3.weightedRank C p)
        (ElabV3.weightedRank C p (.hoist (.call f args)) sc) k f args sc st memo) :
    CallEntryBelow (ElabV3.weightedRank C p)
      (ElabV3.weightedRank C p (.hoist (.call f args)) sc) k f args sc st memo := by
  unfold CallEntryBelow
  split
  · subst f; exact array_belowV2 B.structural k args sc st memo
  split
  · exact sliceEntry_below B.trans B.structural B.slice out f args sc st memo ‹_› ‹_›
  split
  · exact bytesLiteral_belowV2 B.structural k f args _ ‹_› sc st memo
  have tail := tail (Bool.eq_false_iff.mpr ‹_›) ‹_›
  by_cases builtin : sc.funs.all (·.1 != f) = true
  case neg =>
    unfold GenericCallBelow
    rw [if_neg builtin]; exact tail fun h => (builtin h).elim
  by_cases early : (f.startsWith "#bytesPrefix" || f == "erc7201") = true
  · exact genericCall_early B.trans B.structural B.early out f args sc st memo builtin early
  by_cases encode : isEncoder f = true
  · exact genericCall_encoding B.trans B.structural B.encode out f args sc st memo builtin encode
  by_cases decode : f = "abi.decode" ∨ f = abiDecodeName
  · exact genericCall_decoding B.trans B.structural B.decode out f args sc st memo builtin decode
  unfold GenericCallBelow
  rw [if_pos builtin, if_neg early]
  split
  · rename_i kind h
    have name : f = kind.toStr := by
      unfold HashKind.ofName? at h
      split at h <;> cases h <;> rfl
    subst name
    exact hash_belowV2 B.trans B.structural out kind args sc st memo
  · rename_i hash
    rw [if_neg (by simpa only [isEncoder, Bool.or_assoc] using encode),
      if_neg (by simpa only [Bool.or_eq_true, beq_iff_eq] using decode)]
    refine tail fun _ => ?_
    simp only [Bool.or_eq_true, beq_iff_eq, not_or, isEncoder,
      Bool.not_eq_true] at early encode decode
    simp [Conversion.earlierBuiltin, isHashName, hash, early, encode, decode]

end Solidity.ElabAgree.HoistBuiltinDecreases

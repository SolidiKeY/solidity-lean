import Solidity.Correctness.Elab.KnotStable.HoistBuiltinDecreases.Decode
import Solidity.Correctness.Elab.KnotStable.HoistBuiltinDecreases.Slices
import Solidity.Correctness.Elab.KnotStable.RankCompose

/-!
# The call entry of the Hoist arm, with two routes left open

`callEntry_below` and `genericCall_below` give `CallEntryBelow` and `GenericCallBelow` at
`ElabV3.weightedRank C p` with the call's own rank as cutoff, for every reader, state and memo,
the second only at a call that is neither a dedicated shape nor a byte literal, from

* `CallBounds C R p`: a transitive order; the structural bounds, at every expression; and those
  of the early built-ins, slices and `abi.decode`. They name no knot, but the slices' and the
  decoder's range over outputs of `inlineSliceOpen`, `abiWordAt` and `abiReadGen`;
* `OutputsWithin R k`: the hoisted outputs of the knot `k` lie in `R`;
* `EncodingRoute` and `TailRoute`: the encoders and the call tail, **hypotheses here**.

Under the first two, `OpenRoutes` is equivalent to the last two (`openRoutes_iff`). Its fields
`slices` and `decode` follow from the first two alone, by `slices_route` and
`Decode.decode_route`. That a knot and a potential meet the first two together is not proved here.

`RankCompose` imports `HoistBuiltinDecreases.lean`, so this cannot sit there. It names no final
potential, defines no `rankV3` and does not prove `Solidity.Goals.elabKernelTotal`.
-/
namespace Solidity.ElabAgree.HoistBuiltinDecreases.CallEntry
open Semantics HoistConditional ElabKnotLaws.RankCompose
variable {C : Contract} {R : RawExpr → RawExpr → Prop}
  {α : Type} [WellFoundedRelation α] {p : ElabV2.Call → ElabScope → α}

/-- What `callEntry_below` asks of a potential besides the encoders and the call tail. `structural`
is at every expression: operands, named calls, `ecrecover`, powers, short circuits, conditionals,
assignments, arrays, byte literals and hashes. `early` is `#bytesPrefix<n>` and `erc7201`, `slice`
the slice and byte-index calls, `decode` both decoders; the last asks for what
`RankPotential.potential` misses at a named byte string decoded as `int256`
(`RankClosed.SliceDecodeCosts.int256_fails`, on the costs of that block). -/
structure CallBounds (C : Contract) [FreshNames] (R : RawExpr → RawExpr → Prop)
    (p : ElabV2.Call → ElabScope → α) : Prop where
  trans : Transitive α
  structural : BuiltinBoundsV2 (MemberRequest C) (Generated R) p
  early : BuiltinBoundsV2 EarlyRequest (EarlyGenerated R) p
  slice : BuiltinBoundsV2 (SliceRequest R) (SliceGenerated R) p
  decode : BuiltinBoundsV2 (Decode.DecodeRequest C) (Decode.DecodeGenerated C R) p

variable [FreshNames]

/-- The encoders and the two concatenations: the statement of `OpenRoutes.encoding`.
Open here. `et3r-rank-closed-builtin-routes` is to discharge it from the result of
`et3r-hoist-builtin-encodings`. -/
abbrev EncodingRoute (C : Contract) (p : ElabV2.Call → ElabScope → α) (k : DecodeKnot C) : Prop :=
  ∀ f args sc st memo, sc.funs.all (·.1 != f) = true →
    (f == "abi.encodeWithSelector" || f == "abi.encodeWithSignature" || f == "abi.encodeCall" ||
      f == "abi.encode" || f == "abi.encodePacked" || f == "string.concat" ||
      f == "bytes.concat") = true →
    EncodingEntryBelow (ElabV3.weightedRank C p)
      (ElabV3.weightedRank C p (.hoist (.call f args)) sc) k f args sc st memo

/-- Conversions, struct literals and function calls: the statement of `OpenRoutes.tail`.
Open here. -/
abbrev TailRoute (C : Contract) (p : ElabV2.Call → ElabScope → α) (k : DecodeKnot C) : Prop :=
  ∀ f args sc st memo, Conversion.dedicated f args = false →
    (RawExpr.call f args).bytesLit? = none →
    (sc.funs.all (·.1 != f) && Conversion.earlierBuiltin f) = false →
    CallTailBelow (ElabV3.weightedRank C p)
      (ElabV3.weightedRank C p (.hoist (.call f args)) sc) k f args sc st memo

/-- **The field `OpenRoutes.slices`**, `sliceEntry_below` at the bounds and
the admitted outputs. -/
theorem slices_route (B : CallBounds C R p) {k : DecodeKnot C} (out : OutputsWithin R k) :
    ∀ f args sc st memo, f ≠ "#array" → Conversion.dedicated f args = true →
      SliceEntryBelow (ElabV3.weightedRank C p)
        (ElabV3.weightedRank C p (.hoist (.call f args)) sc) k f args sc st memo :=
  sliceEntry_below B.trans B.structural B.slice out

/-- **`OpenRoutes` is the encoder route and the call tail**, given bounds and admitted outputs. -/
theorem openRoutes_iff (B : CallBounds C R p) {k : DecodeKnot C} (out : OutputsWithin R k) :
    OpenRoutes C p k ↔ EncodingRoute C p k ∧ TailRoute C p k :=
  ⟨fun o => ⟨o.encoding, o.tail⟩, fun ⟨encoding, tail⟩ =>
    { slices := slices_route B out
      encoding
      decode := Decode.decode_route B.trans B.structural B.decode out
      tail }⟩

/-- **The generic calls** (no dedicated shape, no byte literal), given the bounds, admitted
outputs, the encoder route and the call tail. -/
theorem genericCall_below (B : CallBounds C R p) {k : DecodeKnot C} (out : OutputsWithin R k)
    (encoding : EncodingRoute C p k) (tail : TailRoute C p k) (f : String) (args : List RawExpr)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (generic : Conversion.dedicated f args = false)
    (literal : (RawExpr.call f args).bytesLit? = none) :
    GenericCallBelow (ElabV3.weightedRank C p)
      (ElabV3.weightedRank C p (.hoist (.call f args)) sc) k f args sc st memo :=
  genericCall_of_routes B.trans B.structural B.early out
    ((openRoutes_iff B out).mpr ⟨encoding, tail⟩) f args sc st memo generic literal

/-- **The call entry**, given the bounds, admitted outputs, encoder route and call tail. -/
theorem callEntry_below (B : CallBounds C R p) {k : DecodeKnot C} (out : OutputsWithin R k)
    (encoding : EncodingRoute C p k) (tail : TailRoute C p k) (f : String) (args : List RawExpr)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    CallEntryBelow (ElabV3.weightedRank C p)
      (ElabV3.weightedRank C p (.hoist (.call f args)) sc) k f args sc st memo :=
  callEntry_of_routes B.trans B.structural B.early out
    ((openRoutes_iff B out).mpr ⟨encoding, tail⟩) f args sc st memo

/-- info: 'Solidity.ElabAgree.HoistBuiltinDecreases.CallEntry.callEntry_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms callEntry_below

end Solidity.ElabAgree.HoistBuiltinDecreases.CallEntry

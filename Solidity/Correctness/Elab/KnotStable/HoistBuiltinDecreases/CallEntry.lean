import Solidity.Correctness.Elab.KnotStable.HoistBuiltinDecreases.Decode
import Solidity.Correctness.Elab.KnotStable.HoistBuiltinDecreases.Slices
import Solidity.Correctness.Elab.KnotStable.RankCompose

/-!
# The call entry of the Hoist arm, with two routes left open

`callEntry_below` and `genericCall_below` give `CallEntryBelow` and `GenericCallBelow` at
`ElabV3.weightedRank C p` with the call's own rank as cutoff, for every knot, reader, state
and memo, from

* `CallBounds C R p`: a transitive order and the inequalities of arrays, byte literals,
  hashes, early built-ins, slices and `abi.decode`, all on raw syntax;
* `OutputsWithin R k`: the knot's hoisted outputs lie in `R`;
* `EncodingRoute` and `TailRoute`: the encoders and the call tail, **hypotheses here**.

Under the first two, `OpenRoutes` is exactly the last two (`openRoutes_iff`). Its fields
`slices` and `decode` need neither: they are `slices_route` and `Decode.decode_route`.

This sits beside `HoistBuiltinDecreases.lean`, not in it, since `RankCompose` imports that
module. It names no final potential, defines no `rankV3` and does not prove
`Solidity.Goals.elabKernelTotal`.
-/
namespace Solidity.ElabAgree.HoistBuiltinDecreases.CallEntry
open Semantics HoistConditional ElabKnotLaws.RankCompose
variable {C : Contract} {R : RawExpr → RawExpr → Prop}
  {α : Type} [WellFoundedRelation α] {p : ElabV2.Call → ElabScope → α}

/-- What a potential owes the call entry before the encoders and the call tail. -/
structure CallBounds (C : Contract) [FreshNames] (R : RawExpr → RawExpr → Prop)
    (p : ElabV2.Call → ElabScope → α) : Prop where
  trans : Transitive α
  /-- The structural traversal, arrays, byte literals and hashes. -/
  structural : BuiltinBoundsV2 (MemberRequest C) (Generated R) p
  /-- `#bytesPrefix<n>` and `erc7201`. -/
  early : BuiltinBoundsV2 EarlyRequest (EarlyGenerated R) p
  /-- The slice and byte-index calls. -/
  slice : BuiltinBoundsV2 (SliceRequest R) (SliceGenerated R) p
  /-- `abi.decode` and the internal decoder. -/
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

/-- **The field `OpenRoutes.slices`**, from the bounds alone. -/
theorem slices_route (B : CallBounds C R p) {k : DecodeKnot C} (out : OutputsWithin R k) :
    ∀ f args sc st memo, f ≠ "#array" → Conversion.dedicated f args = true →
      SliceEntryBelow (ElabV3.weightedRank C p)
        (ElabV3.weightedRank C p (.hoist (.call f args)) sc) k f args sc st memo :=
  sliceEntry_below B.trans B.structural B.slice out

/-- **`OpenRoutes` is the encoder route and the call tail**, under the bounds. -/
theorem openRoutes_iff (B : CallBounds C R p) {k : DecodeKnot C} (out : OutputsWithin R k) :
    OpenRoutes C p k ↔ EncodingRoute C p k ∧ TailRoute C p k :=
  ⟨fun o => ⟨o.encoding, o.tail⟩, fun ⟨encoding, tail⟩ =>
    { slices := slices_route B out
      encoding
      decode := Decode.decode_route B.trans B.structural B.decode out
      tail }⟩

/-- **The generic calls**, given the encoder route and the call tail. -/
theorem genericCall_below (B : CallBounds C R p) {k : DecodeKnot C} (out : OutputsWithin R k)
    (encoding : EncodingRoute C p k) (tail : TailRoute C p k) (f : String) (args : List RawExpr)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (generic : Conversion.dedicated f args = false)
    (literal : (RawExpr.call f args).bytesLit? = none) :
    GenericCallBelow (ElabV3.weightedRank C p)
      (ElabV3.weightedRank C p (.hoist (.call f args)) sc) k f args sc st memo :=
  genericCall_of_routes B.trans B.structural B.early out
    ((openRoutes_iff B out).mpr ⟨encoding, tail⟩) f args sc st memo generic literal

/-- **The call entry**, given the encoder route and the call tail. -/
theorem callEntry_below (B : CallBounds C R p) {k : DecodeKnot C} (out : OutputsWithin R k)
    (encoding : EncodingRoute C p k) (tail : TailRoute C p k) (f : String) (args : List RawExpr)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    CallEntryBelow (ElabV3.weightedRank C p)
      (ElabV3.weightedRank C p (.hoist (.call f args)) sc) k f args sc st memo :=
  callEntry_of_routes B.trans B.structural B.early out
    ((openRoutes_iff B out).mpr ⟨encoding, tail⟩) f args sc st memo

/-- info: 'Solidity.ElabAgree.HoistBuiltinDecreases.CallEntry.openRoutes_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms openRoutes_iff

/-- info: 'Solidity.ElabAgree.HoistBuiltinDecreases.CallEntry.genericCall_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms genericCall_below

/-- info: 'Solidity.ElabAgree.HoistBuiltinDecreases.CallEntry.callEntry_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms callEntry_below

end Solidity.ElabAgree.HoistBuiltinDecreases.CallEntry

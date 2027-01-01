import Solidity.Correctness.Elab.KnotStable.RankClosed.BuiltinDecodeClosed
import Solidity.Correctness.Elab.KnotStable.RankClosed.DecodeDeclaredSlice
import Solidity.Correctness.Elab.KnotStable.RankClosed.EncoderGeneratedLeading
import Solidity.Correctness.Elab.KnotStable.RankClosed.RaisedEntry

/-!
# The encoder and decoder fields at arbitrary schemes

`rank A B q` is `pair (pair (value A) (value B)) q`: a leading and a payment scheme of
`DispatchReserve` that may read the scope, then any last component `q`. The fields
`RankCompose.OpenRoutes.encoding` and `.decode` follow here from comparisons at that rank. Neither asks
that a scheme is a landed one in any scope, as `BuiltinDecodeClosed.LandedOutside` does.

* `encoding_field`: at every knot, from `MemberScoped`, `OutputsWithin`, the comparison of the encoder
  inputs (`InputsBelow`) and that of the generated statements (`GeneratedBelow`).
* `encoding_field_paid`: where the leading scheme has call charges `u` that are `EncodingRoute.Paid`,
  whatever its heads, both comparisons are proved (`inputs_below`, `generated_below`). What is left is
  that outputs do not raise the count of `u`.
* `decode_field`: at every knot, from `MemberScoped`, `OutputsWithin` and `DecodeLexLift.DecodeBounds`.
  What the generated statements need of the enum names of `C` is part of the last.
* `encoding_field_measured`: at every measured knot it is enough that `u` is paid and free on the
  silent names. `encoding_field_entry` is the instance at `RaisedEntry.entry r u .leading`, for any
  such `u`, `leadV2` among them (`leadV2_paid`, `leadV2_silent`).
* `encoding_fieldV2`, `decode_fieldV2`: the fields at the call charges of `DecodeDeclaredSlice.leadV2`
  with the reserve at `#callValue`, for arbitrary heads. The first takes any payment scheme, and holds
  at every measured knot, where the counts of outputs are landed. The second takes the landed payment
  charges and the premises of `DecodeDeclaredSlice.decodeBounds`.

**Hypotheses that remain**, and the plan step that is to supply each:

* `member` and `out`: `et3r-rank-open-discharge`;
* `input` and `generated`: none at `RaisedEntry.entry` with `leadV2`, where they are proved; at another
  leading scheme the step that chooses it;
* `bounds` at the entry rank: `et3r-rank-closed-entry-encode-decode`, with the enum names from
  `et3r-rank-closed-entry-enum-names`;
* `enums`, `keep` and `last` of `decode_fieldV2` only: the enum names (`DecodeDeclaredSlice.enums_free`
  gives a sufficient condition), that `R` does not raise the count, which is left to the step that
  chooses `R`, `et3r-rank-open-discharge`, and the drop of `q` at the request, which `refined C` meets
  (`DecodeDeclaredSlice.decodeBounds_refined`).

The other two fields of `OpenRoutes` are not treated, and `Solidity.Goals.elabKernelTotal` stays open.
-/
namespace Solidity.ElabKnotLaws.RankClosed.EntryCoderFields
open Semantics ElabV2 ElabAgree ElabAgree.HoistConditional ElabAgree.HoistBuiltinDecreases
open ElabAgree.HoistBuiltinDecreases.Decode
open HoistBuiltinDecreases.Encodings (EncodeInput isEncoder)
open BuiltinDecodeClosed (front) open DecodeDeclaredSlice (leadV2 reservedV2)
open DecodeLexLift (DecodeBounds) open DispatchReserve (Scheme charge scheme value)
open EncodingRoute (Paid) open OutputCodings (count Silent) open ScopedEntryRoute (MemberScoped)

/-- The nested rank at a leading scheme `A`, a payment scheme `B` and a last component `q`. -/
noncomputable abbrev rank (A B : ElabScope → Scheme) (q : Call → ElabScope → Nat) :
    Call → ElabScope → (Nat × Nat) × Nat :=
  StatementLexLift.pair (front A B) q

/-- In each scope that does not declare the encoder, its inputs are hoisted below the call:
`BuiltinEncodingClosed.InputsBelow` at any rank. -/
def InputsBelow (p : Call → ElabScope → (Nat × Nat) × Nat) : Prop :=
  ∀ sc f args a, sc.funs.all (·.1 != f) = true → isEncoder f = true →
    EncodeInput (.call f args) a →
    WellFoundedRelation.rel (p (.hoist a) sc) (p (.hoist (.call f args)) sc)

variable [FreshNames] {C : Contract} {R : RawExpr → RawExpr → Prop} {A B : ElabScope → Scheme}
  {q : Call → ElabScope → Nat} {u head : ElabScope → String → Nat} {k : DecodeKnot C}

/-- In each scope that does not declare the encoder, the statements it reaches at `k` are below the
call. -/
def GeneratedBelow (C : Contract) (p : Call → ElabScope → (Nat × Nat) × Nat) (k : DecodeKnot C) :
    Prop :=
  ∀ sc f args, sc.funs.all (·.1 != f) = true → isEncoder f = true →
    EncoderCodings.StatementsBelow (ElabV3.weightedRank C p)
      (ElabV3.weightedRank C p (.hoist (.call f args)) sc) k f args sc

/-! ## The encoders -/

/-- **The field `OpenRoutes.encoding` at arbitrary schemes**, at any knot whose outputs lie in `R`. -/
theorem encoding_field (member : MemberScoped C R (rank A B q)) (out : OutputsWithin R k)
    (input : InputsBelow (rank A B q)) (generated : GeneratedBelow C (rank A B q) k) :
    ∀ f args sc st memo, sc.funs.all (·.1 != f) = true → isEncoder f = true →
      EncodingEntryBelow (ElabV3.weightedRank C (rank A B q))
        (ElabV3.weightedRank C (rank A B q) (.hoist (.call f args)) sc) k f args sc st memo :=
  fun f args sc st memo builtin selected =>
    EncodingRoute.encoding_at_scope NestedBuiltinLift.nested_trans (member.structural sc) out builtin
      selected (fun a h => input sc f args a builtin selected h)
      (generated sc f args builtin selected) st memo

omit [FreshNames] in
/-- **The inputs are below the call in the leading component**, at paid call charges and any heads. -/
theorem inputs_below (leads : ∀ sc, A sc = scheme (u sc) (head sc) .leading) (paid : Paid u) :
    InputsBelow (rank A B q) := fun sc f args a builtin selected h => by
  refine .left _ _ (.left _ _ ?_)
  simp only [value, leads]
  exact EncodingRoute.input_count (paid sc f selected builtin) h

/-- **So are the generated statements**, where outputs do not raise the count of the charges. -/
theorem generated_below (leads : ∀ sc, A sc = scheme (u sc) (head sc) .leading) (paid : Paid u)
    (counts : ∀ sc, OutputsWithin (fun e a => count (u sc) a ≤ count (u sc) e) k) :
    GeneratedBelow C (rank A B q) k := fun sc f args builtin selected => by
  obtain rfl : A = fun sc => scheme (u sc) (head sc) .leading := funext leads
  exact EncoderGeneratedLeading.statements_below paid builtin selected (counts sc)

/-- **The field `OpenRoutes.encoding` at a leading scheme with paid call charges**: the heads, the
payment scheme and the last component are arbitrary. -/
theorem encoding_field_paid (leads : ∀ sc, A sc = scheme (u sc) (head sc) .leading) (paid : Paid u)
    (member : MemberScoped C R (rank A B q)) (out : OutputsWithin R k)
    (counts : ∀ sc, OutputsWithin (fun e a => count (u sc) a ≤ count (u sc) e) k) :
    ∀ f args sc st memo, sc.funs.all (·.1 != f) = true → isEncoder f = true →
      EncodingEntryBelow (ElabV3.weightedRank C (rank A B q))
        (ElabV3.weightedRank C (rank A B q) (.hoist (.call f args)) sc) k f args sc st memo :=
  encoding_field member out (inputs_below leads paid) (generated_below leads paid counts)

/-! ## The decoder -/

/-- **The field `OpenRoutes.decode` at arbitrary schemes**, at any knot whose outputs lie in `R`: the
instance of `DecodeScopedRoute.decode_route` at `rank A B q`. At the landed schemes `bounds` is false
(`DecodeDeclaredSlice.landed_fails`). -/
theorem decode_field (member : MemberScoped C R (rank A B q)) (out : OutputsWithin R k)
    (bounds : DecodeBounds C R (rank A B q)) :
    ∀ f args sc st memo, sc.funs.all (·.1 != f) = true →
      (f == "abi.decode" || f == abiDecodeName) = true →
      ∀ site, DecodeReached k (fun K => hoistDecode C K f args) sc st memo site →
        LowerV2 C (rank A B q) (.call f args) sc site.entry site.scope :=
  DecodeScopedRoute.decode_route NestedBuiltinLift.nested_trans member bounds out

-- The two conclusions are the fields, word for word: `isEncoder` unfolds to the names the record lists.
example (routes : RankCompose.OpenRoutes C (rank A B q) k)
    (member : MemberScoped C R (rank A B q)) (out : OutputsWithin R k)
    (input : InputsBelow (rank A B q)) (generated : GeneratedBelow C (rank A B q) k)
    (bounds : DecodeBounds C R (rank A B q)) : RankCompose.OpenRoutes C (rank A B q) k :=
  { routes with
    encoding := encoding_field member out input generated
    decode := decode_field member out bounds }

/-! ## Reserves, the charge that keeps the decoders together, and the raised entry -/

omit [FreshNames] in
/-- **A reserve keeps call charges paid** if it raises neither `uint8` nor `keccak256`. -/
theorem charge_paid {K : ElabScope → String → Prop} {r : Nat} (paid : Paid u)
    (byte : ∀ sc, ¬ K sc "uint8") (hash : ∀ sc, ¬ K sc "keccak256") :
    Paid fun sc => charge (K sc) r (u sc) := fun sc f selected builtin =>
  have c := paid sc f selected builtin
  ⟨(if_neg (byte sc)).trans c.byte, (if_neg (hash sc)).trans c.hash,
    Nat.lt_of_lt_of_le c.call (DispatchReserve.charge_le (u sc) f).1⟩

omit [FreshNames] in
/-- **`leadV2` is paid**: it is `LeadingCount.lead` at every encoder, at `uint8` and at `keccak256`. -/
theorem leadV2_paid : Paid leadV2 := fun sc f selected builtin => by
  have encoder : encodeBuiltin f = true ∧ f ∉ ["abi.decode", abiDecodeName, "#sliceDecode"] := by
    simp only [isEncoder, Bool.or_eq_true, beq_iff_eq] at selected
    rcases selected with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl <;> decide
  have c := LeadingCount.encoder_charges encoder.1 builtin
  exact ⟨(DecodeDeclaredSlice.leadV2_other (by decide)).trans c.byte,
    (DecodeDeclaredSlice.leadV2_other (by decide)).trans c.hash,
    DecodeDeclaredSlice.leadV2_other encoder.2 ▸ c.call⟩

omit [FreshNames] in
/-- `leadV2` leaves the silent names free. -/
theorem leadV2_silent (sc : ElabScope) (f : String) (h : Silent f) : leadV2 sc f = 0 :=
  Nat.eq_zero_of_le_zero (DecodeDeclaredSlice.reservedV2_silent sc f h ▸
    (DispatchReserve.charge_le (leadV2 sc) f).1)

section Measured
variable {α : Type} [WellFoundedRelation α] [DecidableRel (WellFoundedRelation.rel (α := α))]

/-- **The encoder field at every measured knot**, at paid call charges that leave the silent names
free: there no output raises the count. -/
theorem encoding_field_measured (μ : Call → ElabScope → α)
    (leads : ∀ sc, A sc = scheme (u sc) (head sc) .leading) (paid : Paid u)
    (silent : ∀ sc f, Silent f → u sc f = 0)
    (member : MemberScoped C R (rank A B q)) (out : OutputsWithin R (knotWith μ C)) :
    ∀ f args sc st memo, sc.funs.all (·.1 != f) = true → isEncoder f = true →
      EncodingEntryBelow (ElabV3.weightedRank C (rank A B q))
        (ElabV3.weightedRank C (rank A B q) (.hoist (.call f args)) sc) (knotWith μ C) f args sc st
        memo :=
  encoding_field_paid leads paid member out fun sc e sc' v run =>
    (SliceCodings.outputsWithin_count μ C silent e sc' v run).1 sc

/-- **The encoder field at `leadV2`** with the reserve at `#callValue` and arbitrary heads. -/
theorem encoding_fieldV2 (μ : Call → ElabScope → α)
    (leads : ∀ sc, A sc = scheme (reservedV2 sc) (head sc) .leading)
    (member : MemberScoped C R (rank A B q)) (out : OutputsWithin R (knotWith μ C)) :
    ∀ f args sc st memo, sc.funs.all (·.1 != f) = true → isEncoder f = true →
      EncodingEntryBelow (ElabV3.weightedRank C (rank A B q))
        (ElabV3.weightedRank C (rank A B q) (.hoist (.call f args)) sc) (knotWith μ C) f args sc st
        memo :=
  encoding_field_measured μ leads
    (charge_paid leadV2_paid (fun _ => by decide) (fun _ => by decide))
    DecodeDeclaredSlice.reservedV2_silent member out

/-- **The encoder field at the raised entry** `RaisedEntry.entry r u .leading`, which raises no name
of `TryPushCodings.Written`, so none of `uint8`, `keccak256` and the silent names. -/
theorem encoding_field_entry {r : Nat} (μ : Call → ElabScope → α) (paid : Paid u)
    (silent : ∀ sc f, Silent f → u sc f = 0)
    (member : MemberScoped C R (rank (RaisedEntry.entry r u .leading) B q))
    (out : OutputsWithin R (knotWith μ C)) :
    ∀ f args sc st memo, sc.funs.all (·.1 != f) = true → isEncoder f = true →
      EncodingEntryBelow (ElabV3.weightedRank C (rank (RaisedEntry.entry r u .leading) B q))
        (ElabV3.weightedRank C (rank (RaisedEntry.entry r u .leading) B q) (.hoist (.call f args)) sc)
        (knotWith μ C) f args sc st memo :=
  have free {sc : ElabScope} {f : String} (h : TryPushCodings.Written f) : ¬ RaisedEntry.Raised sc f :=
    RaisedEntry.raised_written h
  encoding_field_measured μ (fun _ => rfl)
    (charge_paid paid (fun _ => free (.fixed (by decide))) (fun _ => free (.fixed (by decide))))
    (fun sc f h => (if_neg (free (match h with
      | .inl h => .primitive (.inr (.inl h))
      | .inr (.inl h) => .fixed (h ▸ by decide)
      | .inr (.inr h) => .primitive (.inl h)))).trans (silent sc f h)) member out

end Measured

/-- **The decoder field at `leadV2`** with the reserve, and the landed payment charges, both with
arbitrary heads. `enums`, `keep` and `last` are the premises of `DecodeDeclaredSlice.decodeBounds`. -/
theorem decode_fieldV2 {head' : ElabScope → String → Nat}
    (leads : ∀ sc, A sc = scheme (reservedV2 sc) (head sc) .leading)
    (pays : ∀ sc, B sc = scheme (charge (· = callValueName) 3
      (SlicePayment.sliced LoopPayment.hoistWeights.call)) (head' sc) .payment)
    (member : MemberScoped C R (rank A B q)) (out : OutputsWithin R k)
    (enums : ∀ sc, DecodeCodings.EnumsFree C (reservedV2 sc))
    (keep : ∀ e a, R e a → ∀ sc, count (reservedV2 sc) a ≤ count (reservedV2 sc) e)
    (last : ∀ sc e a, DecodeRequest C e a → q (.hoist a) sc < q (.hoist e) sc) :
    ∀ f args sc st memo, sc.funs.all (·.1 != f) = true →
      (f == "abi.decode" || f == abiDecodeName) = true →
      ∀ site, DecodeReached k (fun K => hoistDecode C K f args) sc st memo site →
        LowerV2 C (rank A B q) (.call f args) sc site.entry site.scope := by
  obtain rfl := funext leads
  obtain rfl := funext pays
  exact decode_field member out (DecodeDeclaredSlice.decodeBounds head head' enums keep last)

-- Both fields at the landed `raisedV2`, whose heads are not free, at its own measured knot.
example (routes : RankCompose.OpenRoutes C (DecodeDeclaredSlice.raisedV2 q)
      (knotWith (ElabV3.weightedRank C (DecodeDeclaredSlice.raisedV2 q)) C))
    (member : MemberScoped C R (DecodeDeclaredSlice.raisedV2 q))
    (out : OutputsWithin R (knotWith (ElabV3.weightedRank C (DecodeDeclaredSlice.raisedV2 q)) C))
    (enums : ∀ sc, DecodeCodings.EnumsFree C (reservedV2 sc))
    (keep : ∀ e a, R e a → ∀ sc, count (reservedV2 sc) a ≤ count (reservedV2 sc) e)
    (last : ∀ sc e a, DecodeRequest C e a → q (.hoist a) sc < q (.hoist e) sc) :
    RankCompose.OpenRoutes C (DecodeDeclaredSlice.raisedV2 q)
      (knotWith (ElabV3.weightedRank C (DecodeDeclaredSlice.raisedV2 q)) C) :=
  { routes with
    encoding := encoding_fieldV2 _ (fun _ => rfl) member out
    decode := decode_fieldV2 (fun _ => rfl) (fun _ => rfl) member out enums keep last }

-- Both fields at the raised entry with `leadV2` and the landed payment charges: the decoder keeps its
-- comparison as a hypothesis.
example (μ : Call → ElabScope → Nat)
    (routes : RankCompose.OpenRoutes C
      (rank (RaisedEntry.entry 1 leadV2 .leading) RaisedEntry.payment q) (knotWith μ C))
    (member : MemberScoped C R (rank (RaisedEntry.entry 1 leadV2 .leading) RaisedEntry.payment q))
    (out : OutputsWithin R (knotWith μ C))
    (bounds : DecodeBounds C R (rank (RaisedEntry.entry 1 leadV2 .leading) RaisedEntry.payment q)) :
    RankCompose.OpenRoutes C (rank (RaisedEntry.entry 1 leadV2 .leading) RaisedEntry.payment q)
      (knotWith μ C) :=
  { routes with
    encoding := encoding_field_entry μ leadV2_paid leadV2_silent member out
    decode := decode_field member out bounds }

/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryCoderFields.encoding_field' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms encoding_field
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryCoderFields.encoding_field_paid' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms encoding_field_paid
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryCoderFields.decode_field' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms decode_field
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryCoderFields.encoding_fieldV2' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms encoding_fieldV2
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryCoderFields.encoding_field_entry' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms encoding_field_entry
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryCoderFields.decode_fieldV2' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms decode_fieldV2

end Solidity.ElabKnotLaws.RankClosed.EntryCoderFields

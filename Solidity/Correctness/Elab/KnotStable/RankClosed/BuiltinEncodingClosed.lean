import Solidity.Correctness.Elab.KnotStable.RankClosed.EncoderGeneratedLeading
import Solidity.Correctness.Elab.KnotStable.RankClosed.FreshCallValue
import Solidity.Correctness.Elab.KnotStable.RankClosed.LoopPaymentV2
import Solidity.Correctness.Elab.KnotStable.RankClosed.ScopedEntryRoute

/-!
# The encoder field at the reserved rank

`rank C` puts `DispatchReserve.value` at the schemes `leading` and `payment` before
`FreshCallValue.refined C`. `encoding_field` is the field `RankCompose.OpenRoutes.encoding` at this
rank and its measured knot: the five encoders and the two concatenations, in each scope that does not
declare the called name. Its hypotheses are

* `bounds`, the scoped structural bounds, and `out`, that hoisted outputs lie in `R`: both for
  `et3r-rank-open-discharge`;
* `input`, that every `EncodeInput` of such a call is hoisted below the call (`InputsBelow C`): for
  `et3r-rank-closed-builtin-routes`.

The statements need no hypothesis: `EncoderGeneratedLeading.statements_below` applies, since the
charges with the reserve are `Paid` (`reserved_paid`) and a hoisted value of a measured knot counts
nothing at them (`outputs_count`). `encoding_route` is the same at any knot, with that comparison of
the counts of outputs as a hypothesis.

The other fields of `OpenRoutes` are not treated, and `Solidity.Goals.elabKernelTotal` stays open.
-/
namespace Solidity.ElabKnotLaws.RankClosed.BuiltinEncodingClosed
open Semantics ElabV2 ElabAgree ElabAgree.HoistConditional ElabAgree.HoistBuiltinDecreases
open HoistBuiltinDecreases.Encodings (EncodeInput isEncoder)
open OutputCodings (count Silent)

/-- **The common reserved rank**: the leading count and the loop payment, each with its reserve at
`#callValue`, then `refined C`. -/
noncomputable abbrev rank (C : Contract) : Call → ElabScope → (Nat × Nat) × Nat :=
  StatementLexLift.pair
    (CallLexLift.pair (DispatchReserve.value DispatchReserve.leading)
      (DispatchReserve.value DispatchReserve.payment))
    (FreshCallValue.refined C)

-- The second component reserves at the charges of `LoopPaymentV2.paymentV2`.
example : DispatchReserve.payment = DispatchReserve.held 3 (fun _ => LoopPaymentV2.charges) .payment :=
  rfl

/-- The calls that the first component charges: those of `LeadingCount.lead`, and `#callValue`. -/
noncomputable abbrev reserved (sc : ElabScope) : String → Nat :=
  DispatchReserve.charge (· = callValueName) 1 (LeadingCount.lead sc)

/-- The reserve changes no charge of another name. -/
theorem reserved_other {f : String} (h : f ≠ callValueName) (sc : ElabScope) :
    reserved sc f = LeadingCount.lead sc f := if_neg h

/-- **An encoder that the scope does not declare is charged**, a cast to `uint8` and `keccak256` are not. -/
theorem reserved_paid : EncodingRoute.Paid reserved := fun sc f h free =>
  have c := LeadingCount.encoder_charges (f := f) (by
    simp only [isEncoder, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl <;> decide) free
  ⟨(reserved_other (by decide) sc).trans c.byte, (reserved_other (by decide) sc).trans c.hash,
    Nat.lt_of_lt_of_le c.call (DispatchReserve.charge_le _ f).1⟩

/-- The names that a hoisted value may call are free. -/
theorem reserved_silent (sc : ElabScope) (f : String) (h : Silent f) : reserved sc f = 0 := by
  have ne : f ≠ callValueName := by
    have free (w : TryPushCodings.Written f) (eq : f = callValueName) : False :=
      DispatchReserve.callable_written f w (.inl eq)
    rcases h with h | rfl | h
    · exact free (.primitive (.inr (.inl h)))
    · decide
    · exact free (.primitive (.inl h))
  rw [reserved_other ne, LeadingCount.lead_silent sc f h]

/-- **What hoisting returns counts no more at the charges with the reserve**, at every measured knot. -/
theorem outputs_count [FreshNames] {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))] (μ : Call → ElabScope → α) (C : Contract)
    (sc : ElabScope) :
    OutputsWithin (fun e a => count (reserved sc) a ≤ count (reserved sc) e) (knotWith μ C) :=
  fun e sc' v run =>
    (SliceCodings.outputsWithin_count μ C reserved_silent e sc' v run).1 sc

/-- The input premise of `EncodingRoute.encoding_at_scope` at the rank: in each scope that does not
declare the encoder, its inputs are hoisted below the call. -/
def InputsBelow (C : Contract) : Prop :=
  ∀ sc f args a, sc.funs.all (·.1 != f) = true → isEncoder f = true →
    EncodeInput (.call f args) a →
    WellFoundedRelation.rel (rank C (.hoist a) sc) (rank C (.hoist (.call f args)) sc)

section Field
variable [FreshNames] {C : Contract} {R : RawExpr → RawExpr → Prop}

/-- The encoder route at any knot whose outputs lie in `R` and do not raise the leading count. -/
theorem encoding_route {k : DecodeKnot C} (bounds : ScopedEntryRoute.MemberScoped C R (rank C))
    (out : OutputsWithin R k)
    (counts : ∀ sc, OutputsWithin (fun e a => count (reserved sc) a ≤ count (reserved sc) e) k)
    (input : InputsBelow C) :
    ∀ f args sc st memo, sc.funs.all (·.1 != f) = true → isEncoder f = true →
      EncodingEntryBelow (ElabV3.weightedRank C (rank C))
        (ElabV3.weightedRank C (rank C) (.hoist (.call f args)) sc) k f args sc st memo :=
  fun f args sc st memo builtin selected =>
    EncodingRoute.encoding_at_scope
      (RankPotential.LexLift.lex_trans RankPotential.LexLift.pair_trans Nat.lt_trans)
      (bounds.structural sc) out builtin selected
      (fun a h => input sc f args a builtin selected h)
      (EncoderGeneratedLeading.statements_below reserved_paid builtin selected (counts sc)) st memo

/-- **The field `OpenRoutes.encoding` at the reserved rank and its measured knot.** -/
theorem encoding_field (bounds : ScopedEntryRoute.MemberScoped C R (rank C))
    (out : OutputsWithin R (knotWith (ElabV3.weightedRank C (rank C)) C)) (input : InputsBelow C) :
    ∀ f args sc st memo, sc.funs.all (·.1 != f) = true → isEncoder f = true →
      EncodingEntryBelow (ElabV3.weightedRank C (rank C))
        (ElabV3.weightedRank C (rank C) (.hoist (.call f args)) sc)
        (knotWith (ElabV3.weightedRank C (rank C)) C) f args sc st memo :=
  encoding_route bounds out (outputs_count _ C) input

-- It is the field: `isEncoder` unfolds to the names the record lists, at the knot of `ScopedOpen.routes`.
example (routes : RankCompose.OpenRoutes C (rank C) (knotWith (ElabV3.weightedRank C (rank C)) C))
    (bounds : ScopedEntryRoute.MemberScoped C R (rank C))
    (out : OutputsWithin R (knotWith (ElabV3.weightedRank C (rank C)) C)) (input : InputsBelow C) :
    RankCompose.OpenRoutes C (rank C) (knotWith (ElabV3.weightedRank C (rank C)) C) :=
  { routes with encoding := encoding_field bounds out input }

end Field

/-- info: 'Solidity.ElabKnotLaws.RankClosed.BuiltinEncodingClosed.outputs_count' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms outputs_count
/-- info: 'Solidity.ElabKnotLaws.RankClosed.BuiltinEncodingClosed.encoding_route' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms encoding_route
/-- info: 'Solidity.ElabKnotLaws.RankClosed.BuiltinEncodingClosed.encoding_field' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms encoding_field

end Solidity.ElabKnotLaws.RankClosed.BuiltinEncodingClosed

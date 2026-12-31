import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryRank
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntrySchemeLaws
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryScoped
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntrySlices

/-!
# The laws of `EntrySchemeLaws` at the two entry schemes

The leading scheme is `EntryRank.leading`, that is `entry 1 leadV2 .leading`, and the payment is
`RaisedEntry.payment`, that is `entry 3 (fun _ => sliced hoistWeights.call) .payment`.

* `leading_reserved`, `payment_reserved`: both meet `EntrySchemeLaws.Reserved`, with the names of
  `RaisedEntry.Raised`.
* `leading_eq`: the leading scheme **is** `RaisedEntry.leading`, the one over `LeadingCount.lead`, in every
  scope. `EntrySchemeLaws.leading_outside` has this for the values, and only where `#sliceDecode` is not
  declared. The two charges differ only at decoders where it is declared (`DecodeDeclaredSlice.leadV2_outside`,
  `.leadV2_other`), and `Raised` levels them. So what is proved at `RaisedEntry.leading` holds here by
  rewriting, and any rank built on either value is the same, whatever components stand before or after it:
  an example has this for `EntryRank.frontRank`.
* `output_charges`, `outputsWithin`: the charge premises of `OutputRelation.outputsWithin_scoped`, and its
  conclusion at every measured knot. `EntrySlices.outputs` has these bounds for some relation, and
  `EntryTail.outputs` at the schemes of that file; here the relation is written at the two entry schemes, as
  the example that feeds it to `EntryScoped.entry_fields` needs.
* `tied`: the condition that `EntrySchemeLaws.untied_fails` shows `Reserved` to lack, read off
  `EntrySlices.raised_reserves`. With it `slice_charges` gives `SliceCodings.Charges` at
  the leading call charge, in every scope.
* `uncounted_fails`: `CallCodings.Uncounted`, which `EntrySchemeLaws` does not claim, is false here with the
  default fresh names, in every scope that leaves one name of a captured callee undeclared.

No component before the leading count is chosen here, and `Solidity.Goals.elabKernelTotal` is not proved.
-/
namespace Solidity.ElabKnotLaws.RankClosed.EntryRankLaws
open Semantics ElabV2 ElabV3 ElabControlProof ElabAgree.HoistBuiltinDecreases
open RankPotential (Within)
open LoopPayment (hoistWeights)
open OutputCodings (Silent)
open SlicePayment (sliced)
open DecodeDeclaredSlice (leadV2 leadV2_le_one leadV2_other)
open DispatchReserve (charge charges_low scheme_call value)
open EntrySchemeLaws (Reserved Tied)
open RaisedEntry (Raised Undeclared entry payment raised_written)
open EntryRank (leading rank frontRank)
open TryPushCodings (Written)

variable {sc : ElabScope}

/-! ## The conditions -/

/-- **The leading scheme meets the conditions**, with reserve 1 over `leadV2`. -/
theorem leading_reserved : Reserved Raised 1 leadV2 (fun sc => (leading sc).w.call)
    fun sc => (leading sc).head :=
  .of_charge leadV2_le_one (fun _ _ => raised_written) fun _ => .inl rfl

/-- **So does the payment**, with reserve 3 over the sliced charge. -/
theorem payment_reserved : Reserved Raised 3 (fun _ => sliced hoistWeights.call)
    (fun sc => (payment sc).w.call) fun sc => (payment sc).head :=
  .of_charge (fun sc f => (charges_low (sc := sc) f).2) (fun _ _ => raised_written) fun _ => .inl rfl

/-- **The raised names are tied in every scope.** -/
theorem tied (sc : ElabScope) : Tied (Raised sc) sc :=
  have names := (EntrySlices.raised_reserves sc).1
  ⟨names.index, fun h _ => names.decode h, fun h => absurd h names.view⟩

/-! ## The comparison with the first leading charge -/

/-- **The leading scheme is the one over `LeadingCount.lead`**, in every scope. -/
theorem leading_eq : leading = RaisedEntry.leading := by
  have same (sc) : charge (Raised sc) 1 (leadV2 sc) = charge (Raised sc) 1 (LeadingCount.lead sc) := by
    funext f
    by_cases h : Raised sc f
    · have := leadV2_le_one sc f; have := (charges_low (sc := sc) f).1
      simp only [charge, if_pos h]; omega
    · simp only [charge, if_neg h]
      by_cases hf : f ∈ ["abi.decode", abiDecodeName, "#sliceDecode"]
      · have unwritten : ¬ Written f ∧ f ≠ sliceViewName :=
          ⟨(TryPushCodings.written_free · ((by decide : ∀ g ∈ ["abi.decode", abiDecodeName, "#sliceDecode"],
            g ∈ OutputCodings.coders) f hf)), fun e => absurd (e ▸ hf) (by decide)⟩
        have declared (g) (hg : g ∈ f :: RaisedEntry.partners f) : sc.funs.any (·.1 == g) = true :=
          Classical.byContradiction fun no => h (.inr ⟨⟨g, hg, by
            simpa only [Undeclared, List.all_eq_not_any_not, bne, Bool.not_not, Bool.not_eq_true']
              using Bool.eq_false_iff.mpr no⟩, unwritten⟩)
        have free (g) (hg : g ∈ f :: RaisedEntry.partners f) : PassCodings.codingIn sc g = 0 := by
          rw [PassCodings.codingIn, CallCodings.coding,
            show sc.funs.all (·.1 != g) = false by simpa using declared g hg, Bool.and_false]; rfl
        rw [LeadingCount.lead_declared (declared f (.head _)), DecodeDeclaredSlice.leadV2,
          SliceCodings.settled]
        split
        · next e => subst e; exact free _ (.tail _ (.head _))
        · exact free f (.head _)
      · exact leadV2_other hf
  funext sc
  simp only [leading, RaisedEntry.leading, entry, same]

/-- So the rank with any component `d` in front and any `q` behind is the one over `RaisedEntry.leading`. -/
example {α : Type} [WellFoundedRelation α] (d : Call → ElabScope → α) (q : Call → ElabScope → Nat) :
    frontRank d q = StatementLexLift.pair (StatementLexLift.pair (StatementLexLift.pair d
      (value RaisedEntry.leading)) (value payment)) q := by
  rw [← leading_eq]

/-! ## The output relation -/

/-- **The charge premises of `OutputRelation.outputsWithin_scoped`**: silent names cost nothing in the
leading count and their base weight in the payment, which is nowhere below that weight. -/
theorem output_charges (sc : ElabScope) :
    (∀ f, Silent f → (leading sc).w.call f = 0) ∧
    (∀ f, Silent f → (payment sc).w.call f = hoistWeights.call f) ∧
    ∀ f, hoistWeights.call f ≤ (payment sc).w.call f :=
  ⟨EntrySchemeLaws.leading_silent leading_reserved sc,
    EntrySchemeLaws.payment_charges payment_reserved sc⟩

/-- **Hoisting raises neither the weight, nor the leading count, nor the payment** of an expression in any
scope, at every measured knot. -/
theorem outputsWithin [FreshNames] {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))] (μ : Call → ElabScope → α) (C : Contract) :
    OutputsWithin (fun e a => Within C e a ∧ ∀ sc,
      exprPotential (leading sc).w a ≤ exprPotential (leading sc).w e ∧
      exprPotential (payment sc).w a ≤ exprPotential (payment sc).w e) (knotWith μ C) :=
  EntrySchemeLaws.outputsWithin μ C leading_reserved payment_reserved

/-- That relation has the three bounds that the scoped member and early fields take. -/
example (C : Contract) :
    let R := fun e a => Within C e a ∧ ∀ sc,
      exprPotential (leading sc).w a ≤ exprPotential (leading sc).w e ∧
      exprPotential (payment sc).w a ≤ exprPotential (payment sc).w e
    ScopedEntryRoute.MemberScoped C R (rank (FreshCallValue.refined C)) ∧
      ScopedEntryRoute.EarlyScoped R (rank (FreshCallValue.refined C)) :=
  EntryScoped.entry_fields (fun _ _ h => h.1) (fun sc _ _ h => (h.2 sc).1) fun sc _ _ h => (h.2 sc).2

/-! ## The slice charges and the names of a dispatch -/

/-- **`SliceCodings.Charges` holds at the leading call charge**, in every scope. -/
theorem slice_charges (sc : ElabScope) :
    SliceCodings.Charges (leading sc).w.call :=
  (EntrySchemeLaws.slices_iff leading_reserved sc).mpr (tied sc)

/-- **`CallCodings.Uncounted` fails at the leading call charge** where `sc` does not declare the default
name of some captured callee: the name is raised. -/
theorem uncounted_fails {k : Nat}
    (free : Undeclared sc (@CallArm.seName (.ofPrefixes "se" "sp" "ie" "mv") k)) :
    ¬ @CallCodings.Uncounted (.ofPrefixes "se" "sp" "ie" "mv")
      (fun sc f => (leading sc).w.call f != 0) sc := fun u => by
  have zero := u.generated k
  rw [leading_reserved.raised sc _ (RaisedEntry.raised_fresh free)] at zero
  cases zero

/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryRankLaws.leading_eq' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms leading_eq
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryRankLaws.output_charges' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms output_charges
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryRankLaws.outputsWithin' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms outputsWithin
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryRankLaws.slice_charges' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms slice_charges
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryRankLaws.uncounted_fails' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms uncounted_fails

end Solidity.ElabKnotLaws.RankClosed.EntryRankLaws

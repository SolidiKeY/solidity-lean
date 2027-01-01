import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryDepthHoist
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryEnumNames
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryRankLaws
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryWritesCharge
import Solidity.Correctness.Elab.KnotStable.RankClosed.ScopedEntryClosed

/-!
# Output bounds shared by the final rank

`Outputs` collects the weight, scoped count and payment, depth count, zero reserved count
used to bound wide calls, and calmness and power bounds. `outputsWithin` gives these
bounds at every measured knot under `ScopedEntryClosed.OutputCharges`. The leading charge
vanishes on silent names, and the payment agrees with the base there and dominates it everywhere.
`entry_outputsWithin` specializes the bounds to the entry schemes.
-/
namespace Solidity.ElabKnotLaws.RankClosed.FinalRankOutputs

open Semantics ElabV2 ElabAgree.HoistBuiltinDecreases
open DecodeDeclaredSlice (reservedV2)
open OutputCodings (count)

/-- Bounds for a hoisted value in every observation scope. -/
structure Outputs (C : Contract) (u v : ElabScope → String → Nat) (e a : RawExpr) : Prop where
  scopeBounds : ScopedEntryClosed.Outputs C u v e a
  depth : ∀ sc, count (EntryDepthHoist.paid sc) a ≤ count (EntryDepthHoist.paid sc) e
  wideCount : ∀ sc, count (reservedV2 sc) a = 0
  writes : EntryWritesCharge.Kept e a

variable {C : Contract} {u v : ElabScope → String → Nat} {e a : RawExpr}

/-- The shared relation supplies the three bounds for the scoped fields. -/
theorem keeps : ScopedEntryClosed.Keeps C u v (Outputs C u v) :=
  ScopedEntryClosed.keeps_iff.mpr fun _ _ h => h.scopeBounds

/-- The reserved wide component cannot rise because the output count is zero. -/
theorem Outputs.wide_le (h : Outputs C u v e a) (sc : ElabScope) :
    EntryEnumNames.wide (reservedV2 sc) a ≤ EntryEnumNames.wide (reservedV2 sc) e := by
  have bound := EntryEnumNames.wide_le (c := reservedV2 sc) a
  rw [h.wideCount sc] at bound
  exact Nat.le_trans bound (Nat.zero_le _)

/-- The tail payment also uses the output weight alongside calmness and powers. -/
theorem Outputs.tail (h : Outputs C u v e a) : EntryTailDispatch.Kept C e a :=
  ⟨h.writes.1, h.writes.2, h.scopeBounds.within⟩

section
variable [FreshNames] {α : Type} [WellFoundedRelation α]
  [DecidableRel (WellFoundedRelation.rel (α := α))]

private theorem collect (μ : Call → ElabScope → α)
    (scopeBounds : OutputsWithin (ScopedEntryClosed.Outputs C u v) (knotWith μ C)) :
    OutputsWithin (Outputs C u v) (knotWith μ C) := by
  intro e runScope out run
  exact ⟨scopeBounds e runScope out run, (EntryDepthHoist.outputs μ C e runScope out run).1,
    EntryEnumNames.outputs μ C e runScope out run, EntryWritesCharge.kept_outputs μ C e runScope out run⟩

/-- For replacement scoped charges, the leading charge vanishes on silent names, and the
payment agrees with the base there and dominates it everywhere, as in `OutputCharges`.
The depth and wide fields use their own fixed charges. -/
theorem outputsWithin (μ : Call → ElabScope → α) (C : Contract)
    (charges : ScopedEntryClosed.OutputCharges u v) :
    OutputsWithin (Outputs C u v) (knotWith μ C) :=
  collect μ (ScopedEntryClosed.outputsWithin μ C charges)

/-- The same bounds at the leading and payment schemes of `EntryRankLaws`. -/
theorem entry_outputsWithin (μ : Call → ElabScope → α) (C : Contract) :
    OutputsWithin (Outputs C (fun sc => (EntryRank.leading sc).w.call)
      (fun sc => (RaisedEntry.payment sc).w.call)) (knotWith μ C) :=
  collect μ (EntryRankLaws.outputsWithin μ C)

end

/-- info: 'Solidity.ElabKnotLaws.RankClosed.FinalRankOutputs.outputsWithin' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms outputsWithin
/-- info: 'Solidity.ElabKnotLaws.RankClosed.FinalRankOutputs.entry_outputsWithin' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms entry_outputsWithin

end Solidity.ElabKnotLaws.RankClosed.FinalRankOutputs

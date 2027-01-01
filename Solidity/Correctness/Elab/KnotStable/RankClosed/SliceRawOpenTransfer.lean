import Solidity.Correctness.Elab.KnotStable.RankClosed.LeadingCount
import Solidity.Correctness.Elab.KnotStable.RankClosed.SliceOpenBoundsV2

/-!
# Transfer of raw slice opening bounds

`RawOpenAgrees` is the success comparison owed by the production switch after its
opener comparison and depth-cut checks. `settled_rawOpens` and `leading_rawOpens`
transfer the coding bounds. `statement_payment` uses the ordinary local comparison
or bounds the exact raw prelude under `Formed` at that site. The production path
must supply that premise before using the bound in a builtin route.

`not_sliced_rawOpens_of_preserved` gives the obstruction under reverse success
preservation. `not_sliced_rawOpens_of_malformed` localizes it to the malformed
opening alone.
-/
namespace Solidity.ElabKnotLaws.RankClosed.SliceRawOpenTransfer
open Semantics ElabV3 ElabAgree.HoistBuiltinDecreases SliceOpenDepth
open OutputCodings (codingCost)
open SliceOpenBoundsV2 (Formed NodeCharges Plain RawPreludeV2 malformedStart)
open SlicePayment (cost stmtCost withCalls sliced RawPrelude)
open LoopPayment (hoistWeights)

/-- Success at a three-argument raw opening agrees on both the view and the prelude. -/
def RawOpenAgrees : Prop :=
  ∀ (t : String) (b i j : RawExpr) (v : SliceView) (pre : List RawStmt),
    inlineSliceOpen t (.call "#sliceRaw" [b, i, j]) = .ok (v, pre) →
      inlineSliceOpenV2 t (.call "#sliceRaw" [b, i, j]) = .ok (v, pre)

/-- The settled coding bound transfers at every scope. -/
theorem settled_rawOpens (agrees : RawOpenAgrees) (sc : ElabScope) :
    SliceCodings.RawOpens (SliceCodings.settled (codingCost sc)) :=
  fun t b i j v pre h => SliceOpenBoundsV2.settled_opens sc t b i j v pre (agrees t b i j v pre h)

/-- The scoped leading charge meets the raw opener conditions, even at malformed views. -/
theorem leading_nodes (sc : ElabScope) :
    NodeCharges (LeadingCount.lead sc) ∧ Plain (LeadingCount.lead sc) := by
  have refused : LeadingCount.lead sc sliceRefusedName = 0 := LeadingCount.lead_other (by decide)
  have copy : LeadingCount.lead sc "#sliceCopy" = 0 := LeadingCount.lead_other (by decide)
  have raw : LeadingCount.lead sc "#sliceRaw" = 0 := LeadingCount.lead_other (by decide)
  have atZero : LeadingCount.lead sc "#sliceAt" = 0 := LeadingCount.lead_other (by decide)
  have length : LeadingCount.lead sc "#sliceLength" = 0 := LeadingCount.lead_other (by decide)
  refine ⟨⟨refused, ?_, atZero, ?_, Nat.le_of_eq (LeadingCount.decode_same sc)⟩, copy, length⟩
  · rw [copy, raw]; exact Nat.zero_le _
  · rw [length, raw]; exact Nat.zero_le _

/-- The raw opening premise of `LeadingCount.slice_noRise` at each landed scoped charge. -/
theorem leading_rawOpens (agrees : RawOpenAgrees) (sc : ElabScope) :
    SliceCodings.RawOpens (LeadingCount.lead sc) :=
  fun t b i j v pre h =>
    SliceOpenBoundsV2.raw_count (leading_nodes sc).1 (.inl (leading_nodes sc).2)
      (agrees t b i j v pre h)

/-- A generated statement is paid for at the sliced charges. Only the raw-prelude branch
uses the formation premise, for the view at that exact site. -/
theorem statement_payment (agrees : RawOpenAgrees)
    (copies : 2 ≤ sliced hoistWeights.call "#sliceCopy")
    {R : RawExpr → RawExpr → Prop}
    (keep : ∀ e a, R e a → cost (sliced hoistWeights.call) a ≤ cost (sliced hoistWeights.call) e)
    {e : RawExpr} {s : RawStmt} (h : SliceGenerated R e s)
    (formed : ∀ f view rest, e = .call f (view :: rest) → RawPrelude view s → Formed view) :
    stmtCost (sliced hoistWeights.call) s ≤ cost (sliced hoistWeights.call) e := by
  rcases SlicePayment.statement_cost_or_raw copies keep h with low | ⟨f, view, rest, rfl, prelude⟩
  · exact low
  · have fit := formed f view rest rfl prelude
    have total : RawPreludeV2 view s := by
      cases prelude with
      | opened opening member => exact .opened (agrees _ _ _ _ _ _ opening) member
    exact Nat.le_trans (SliceOpenBoundsV2.sliced_opens view s fit total)
      (part_potential_le (withCalls (sliced hoistWeights.call)) _ view (List.mem_cons_self ..))

/-- If every total raw prelude is preserved, unconditional raw payment is impossible. -/
theorem not_sliced_rawOpens_of_preserved
    (preserved : ∀ view s, RawPreludeV2 view s → RawPrelude view s) :
    ¬ SlicePayment.RawOpens (sliced hoistWeights.call) :=
  fun raw => SliceOpenBoundsV2.not_sliced_opens fun view s h => raw view s (preserved view s h)

/-- Preserving the total family's malformed success already refutes unconditional raw payment. -/
theorem not_sliced_rawOpens_of_malformed
    (preserved : ∀ (t : String) (v : SliceView) (pre : List RawStmt),
      inlineSliceOpenV2 t malformedStart = .ok (v, pre) →
        inlineSliceOpen t malformedStart = .ok (v, pre)) :
    ¬ SlicePayment.RawOpens (sliced hoistWeights.call) := by
  intro raw
  obtain ⟨costStart, s, ⟨h, hs⟩, rise⟩ := SliceOpenBoundsV2.malformed_rises
  have low : stmtCost (sliced hoistWeights.call) s ≤ cost (sliced hoistWeights.call) malformedStart :=
    raw _ s (.opened (preserved _ _ _ h) hs)
  rw [costStart] at low
  unfold RawExpr.mapMSlack at rise
  omega

/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceRawOpenTransfer.settled_rawOpens' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms settled_rawOpens

/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceRawOpenTransfer.leading_nodes' depends on
  axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms leading_nodes

/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceRawOpenTransfer.leading_rawOpens' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms leading_rawOpens

/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceRawOpenTransfer.statement_payment' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms statement_payment

/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceRawOpenTransfer.not_sliced_rawOpens_of_preserved' depends on
  axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms not_sliced_rawOpens_of_preserved

/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceRawOpenTransfer.not_sliced_rawOpens_of_malformed' depends on
  axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms not_sliced_rawOpens_of_malformed

end Solidity.ElabKnotLaws.RankClosed.SliceRawOpenTransfer

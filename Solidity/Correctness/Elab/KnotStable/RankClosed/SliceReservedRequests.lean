import Solidity.Correctness.Elab.KnotStable.RankClosed.DispatchReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.RefinedPotential
import Solidity.Correctness.Elab.KnotStable.RankClosed.SliceNested

/-!
# Dedicated slice requests at the reserved rank

The hoist requests descend at the nested held rank, using the output relation at
the held count and payment in each reader scope. The held and local-prelude
statement ties transfer their landed strict comparisons at that same scope.
-/
namespace Solidity.ElabKnotLaws.RankClosed.SliceReservedRequests
open Semantics ElabV2 ElabV3 ElabAgree ElabAgree.HoistBuiltinDecreases
open DispatchReserve (Part charge held scheme_call value leading payment)
open LoopPayment (hoistWeights)
open OutputCodings (count)
open RankPotential (Within hoistCost)
open FreshCallValue (refined)
open RefinedPotential (transfer_hoist)
open SlicePayment (cost sliced)
open StatementLexLift (pair rel_iff)

variable {C : Contract} {R : RawExpr → RawExpr → Prop}

/-- The reserve at `#callValue` preserves the two slice charge inequalities for
every reserve amount, provided the base charges satisfy them. -/
theorem held_charges {u : ElabScope → String → Nat} {sc : ElabScope} (r : Nat) (p : Part)
    (base : SliceCodings.Charges (u sc)) : SliceCodings.Charges ((held r u p sc).w.call) := by
  have unchanged (f : String) (different : f ≠ callValueName) :
      (held r u p sc).w.call f = u sc f := by
    simp only [held, scheme_call, charge, if_neg different]
  exact ⟨by simpa only [unchanged "#sliceIndex" (by decide), unchanged "#sliceAt" (by decide)]
      using base.element,
    by simpa only [unchanged "abi.decode" (by decide), unchanged sliceViewName (by decide),
      unchanged "#sliceDecode" (by decide)] using base.decode⟩

/-- The two landed held schemes satisfy the slice charge inequalities in every scope. -/
theorem slice_charges (sc : ElabScope) :
    SliceCodings.Charges ((leading sc).w.call) ∧ SliceCodings.Charges ((payment sc).w.call) := by
  have paid : SliceCodings.Charges (sliced hoistWeights.call) := ⟨by decide, by decide⟩
  exact ⟨held_charges 1 .leading (LeadingCount.slice_charges sc),
    held_charges 3 .payment (u := fun _ => sliced hoistWeights.call) paid⟩

/-- The request field at held schemes with arbitrary reserve amounts. The
schemes must satisfy the slice inequalities, and outputs must keep both held
charges in every observation scope. -/
theorem request_at {u v : ElabScope → String → Nat} {r p : Nat}
    (leadCharges : ∀ sc, SliceCodings.Charges ((held r u .leading sc).w.call))
    (payCharges : ∀ sc, SliceCodings.Charges ((held p v .payment sc).w.call))
    (out : ∀ e a, R e a → Within C e a ∧ ∀ sc,
      count ((held r u .leading sc).w.call) a ≤ count ((held r u .leading sc).w.call) e ∧
        cost ((held p v .payment sc).w.call) a ≤ cost ((held p v .payment sc).w.call) e) :
    ∀ sc e a, SliceRequest R e a → WellFoundedRelation.rel
      (pair (pair (value (held r u .leading)) (value (held p v .payment))) (refined C) (.hoist a) sc)
      (pair (pair (value (held r u .leading)) (value (held p v .payment))) (refined C) (.hoist e) sc) := by
  intro sc e a h
  have first : value (held r u .leading) (.hoist a) sc ≤ value (held r u .leading) (.hoist e) sc := by
    rw [value, value]
    exact SliceCodings.request_count (leadCharges sc) (fun b b' hb => ((out b b' hb).2 sc).1) h
  rcases Nat.lt_or_eq_of_le first with drop | tie
  · exact rel_iff.mpr (.inl (rel_iff.mpr (.inl drop)))
  have second : value (held p v .payment) (.hoist a) sc ≤ value (held p v .payment) (.hoist e) sc := by
    rw [value, value]
    exact SlicePayment.request_cost (payCharges sc) (fun b b' hb => ((out b b' hb).2 sc).2) h
  rcases Nat.lt_or_eq_of_le second with drop | paidTie
  · exact rel_iff.mpr (.inl (rel_iff.mpr (.inr ⟨tie, drop⟩)))
  · exact rel_iff.mpr (.inr ⟨Prod.ext tie paidTie,
      transfer_hoist (SliceCodings.request_strict (fun b b' hb => (out b b' hb).1) h)⟩)

/-- The `BuiltinBoundsV2.request` field at the landed reserved rank. -/
theorem request (out : ∀ e a, R e a → Within C e a ∧ ∀ sc,
    count ((leading sc).w.call) a ≤ count ((leading sc).w.call) e ∧
      cost ((payment sc).w.call) a ≤ cost ((payment sc).w.call) e) :
    ∀ sc e a, SliceRequest R e a → WellFoundedRelation.rel
      (pair (pair (value leading) (value payment)) (refined C) (.hoist a) sc)
      (pair (pair (value leading) (value payment)) (refined C) (.hoist e) sc) :=
  request_at (fun sc => (slice_charges sc).1) (fun sc => (slice_charges sc).2) out

/-- The held index comparison on a double tie, using the strict inequality
provided by `SliceDecodeCosts.sliceIndex_held`. -/
theorem held_tie (sc : ElabScope) (off len ix past : RawExpr) (x : String) (ix' : RawExpr)
    (_out : R ix ix') :
    let e := RawExpr.call "#sliceIndex" [off, len, ix, past]
    let s := RawStmt.decl (.named "uint") x (some ix')
    RankPotential.stmtCost C sc s < hoistCost C e →
    value leading (.stmt s) sc = value leading (.hoist e) sc →
    value payment (.stmt s) sc = value payment (.hoist e) sc →
    refined C (.stmt s) sc < refined C (.hoist e) sc :=
  fun low _ _ => transfer_hoist low

/-- The local prelude comparison on a double tie, using the strict inequality
from `SliceCodings.local_bounds` at the reader scope of the opening. -/
theorem localPrelude_tie (sc : ElabScope) (f : String) (rest : List RawExpr) (t : String)
    (b i j : RawExpr) (v : SliceView) (pre : List RawStmt) (s : RawStmt)
    (_opens : opensView f = true)
    (_run : inlineSliceOpen t (.call "#sliceRaw" [b, i, j]) = .ok (v, pre)) (_mem : s ∈ pre)
    (_local : SliceCodings.LocalStmt b i j s) :
    let e := RawExpr.call f (.call "#sliceRaw" [b, i, j] :: rest)
    RankPotential.stmtCost C sc s < hoistCost C e →
    value leading (.stmt s) sc = value leading (.hoist e) sc →
    value payment (.stmt s) sc = value payment (.hoist e) sc →
    refined C (.stmt s) sc < refined C (.hoist e) sc :=
  fun low _ _ => transfer_hoist low

/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceReservedRequests.held_charges' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms held_charges

/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceReservedRequests.slice_charges' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms slice_charges

/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceReservedRequests.request_at' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms request_at

/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceReservedRequests.request' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms request

/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceReservedRequests.held_tie' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms held_tie

/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceReservedRequests.localPrelude_tie' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms localPrelude_tie

end Solidity.ElabKnotLaws.RankClosed.SliceReservedRequests

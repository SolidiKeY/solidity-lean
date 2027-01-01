import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryStatementOwn
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryLastComponent
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryTurnRoutes
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementRequestSites
import Solidity.Correctness.Elab.KnotStable.RankClosed.RankInsert
import Solidity.Correctness.Elab.KnotStable.RankClosed.OutsideAnyRank

/-!
# Transfer and lowered-loop requests

`transfer_charge` and `loop_charge` bound each request in the original statement reader.
The loop bound uses exactly `loopHoists` of the prepared loop, including the joined
invariants, the decreasing expression and the quantified clauses. `entry_prefix` supplies
these comparisons for the landed leading and payment schemes under their output conditions.

`transfer` and `loweredLoop` take a prefix that stays on the corresponding edge and
`Shallow R`. The requests are quiet at the tuple turn, and the level supplies the strict
drop when the prefix and turn tie. The final component is arbitrary.
-/

namespace Solidity.ElabKnotLaws.RankClosed.StatementLowTransfer

open Semantics ElabV2 ElabV3 ElabAgree StmtDecreases
open HoistCallTailDecreases (Requests)
open DispatchReserve (Scheme value)
open EntryRank (leading)
open RaisedEntry (payment)
open StatementAnyRank (Holds NoRise OwnEdge)
open StatementLexLift (Stays stays_nat_iff)
open EntryLastComponent (Shallow)

variable [FreshNames] {C : Contract} {R : RawExpr → RawExpr → Prop}
  {A B : ElabScope → Scheme}

/-- The prepared receiver and actual arguments bound the transfer requests at the same reader. -/
theorem transfer_charge (steady : EntryStatementOwn.Steady C A)
    (outputs : EntryStatementOwn.Keeps C R A) :
    NoRise (OwnEdge C R .transfer) (value A) := by
  intro i sc' s sc edge
  cases edge with
  | transfer prep req =>
    exact (EntryStatementOwn.hoist_stays (S := fun _ => True) steady outputs).2.2
      _ _ _ _ _ _ prep _ req

/-- The prepared loop clauses bound their requests at the original loop reader. -/
theorem loop_charge (steady : EntryStatementOwn.Steady C A)
    (outputs : EntryStatementOwn.Keeps C R A) :
    NoRise (OwnEdge C R .loweredLoop) (value A) := by
  intro i sc' s sc edge
  cases edge with
  | loweredLoop prep mem req =>
    exact stays_nat_iff.mp
      ((EntryStatementOwn.hoist_stays (S := fun _ => True) steady outputs).1.loop
        _ _ _ _ _ _ _ trivial prep _ mem _ req)

variable {α : Type} [WellFoundedRelation α]

/-- At the given edges the prefix drops or ties. -/
abbrev PrefixStays (E : StatementAnyRank.Edges) (d : Call → ElabScope → α) : Prop :=
  ∀ i sc' s sc, E i sc' s sc → Stays d i sc' (d (.stmt s) sc)

omit [FreshNames] in
/-- The exact prefix comparison for two replacement schemes.
At each request one sufficient charge bound per scheme factors through its prepared
expression: request value ≤ hoist value ≤ original statement value, at the edge's
reader. For an output `R src out` used by the request, the landed schemes
need `exprPotential (A sc).w out ≤ exprPotential (A sc).w src` (and the same
comparison for `B`). `Keeps.requests` gives the request bound from that
comparison with free charges at the names written by preparation. `transfer_charge` and `loop_charge` compose the
bounds under the respective preparation witnesses. -/
theorem scheme_prefix_iff {E : StatementAnyRank.Edges} :
    PrefixStays E (StatementLexLift.pair (value A) (value B)) ↔
      ∀ i sc' s sc, E i sc' s sc →
        value A i sc' ≤ value A (.stmt s) sc ∧
          (value A i sc' = value A (.stmt s) sc → value B i sc' ≤ value B (.stmt s) sc) := by
  simp only [PrefixStays, RankInsert.pair_stays_iff, stays_nat_iff]

/-- Both landed schemes meet the prefix bounds, with the two output comparisons explicit. -/
theorem entry_prefix
    (first : ∀ sc e v, R e v → exprPotential (leading sc).w v ≤ exprPotential (leading sc).w e)
    (second : ∀ sc e v, R e v → exprPotential (payment sc).w v ≤ exprPotential (payment sc).w e) :
    PrefixStays (OwnEdge C R .transfer) (StatementLexLift.pair (value leading) (value payment)) ∧
      PrefixStays (OwnEdge C R .loweredLoop) (StatementLexLift.pair (value leading) (value payment)) := by
  have firstKeeps : EntryStatementOwn.Keeps C R leading :=
    EntryStatementOwn.keeps (fun sc f h => (EntryRank.written_free sc (f := f) h).1) first
  have secondKeeps : EntryStatementOwn.Keeps C R payment :=
    EntryStatementOwn.keeps (fun sc f h => (EntryRank.written_free sc (f := f) h).2) second
  obtain ⟨firstSteady, secondSteady⟩ := EntryStatementOwn.entry_steady (C := C)
  exact ⟨scheme_prefix_iff.mpr fun i sc' s sc edge =>
      ⟨transfer_charge firstSteady firstKeeps i sc' s sc edge,
        fun _ => transfer_charge secondSteady secondKeeps i sc' s sc edge⟩,
    scheme_prefix_iff.mpr fun i sc' s sc edge =>
      ⟨loop_charge firstSteady firstKeeps i sc' s sc edge,
        fun _ => loop_charge secondSteady secondKeeps i sc' s sc edge⟩⟩

/-- The prefix, tuple turn, level and final component in comparison order. -/
noncomputable abbrev rank (d : Call → ElabScope → α) (q : Call → ElabScope → Nat) :=
  EntryTupleLast.rank d (StatementLexLift.pair (fun i _ => EntryLastComponent.level i) q)

variable {d : Call → ElabScope → α} {q : Call → ElabScope → Nat}
  {i : Call} {s : RawStmt} {sc : ElabScope} {e : RawExpr}

omit [FreshNames] in
private theorem insert_turn (req : Requests C R e i)
    (low : WellFoundedRelation.rel (EntryLastComponent.closing d q i sc)
      (EntryLastComponent.closing d q (.stmt s) sc)) :
    StatementClosed.Lower (rank d q) i sc s sc :=
  EntryTurnRoutes.carry (EntryTurnRoutes.requests_quiet req).stays
    ((OutsideAnyRank.below_assoc (a := d) (b := fun i _ => EntryLastComponent.level i) (q := q)).mp low)

/-- The transfer edge drops at the prepared receiver and at each prepared argument. -/
theorem transfer (out : Shallow R) (kept : PrefixStays (OwnEdge C R .transfer) d) :
    Holds (OwnEdge C R .transfer) (rank d q) := by
  intro i sc' s sc edge
  have stay := kept i sc' s sc edge
  cases edge with
  | transfer prep req =>
    have low := EntryLastComponent.transfer (q := q) out prep req stay
    rcases req with req | ⟨_, _, req⟩
    · exact insert_turn req low
    · exact insert_turn req low

/-- The lowered-loop edge drops for each request of the prepared `loopHoists`. -/
theorem loweredLoop (out : Shallow R) (kept : PrefixStays (OwnEdge C R .loweredLoop) d) :
    Holds (OwnEdge C R .loweredLoop) (rank d q) := by
  intro i sc' s sc edge
  have stay := kept i sc' s sc edge
  cases edge with
  | loweredLoop prep mem req =>
    exact insert_turn req (EntryLastComponent.loweredLoop out prep mem req stay)

section RecordedWitnesses

variable (follows : ∀ {i j sc sc'}, FreshCallValue.refined C i sc < FreshCallValue.refined C j sc' →
  q i sc < q j sc')

/-- The old rank fails on the request `hoist (f())` by `msg.sender.transfer(f());`
in the reader declaring the nullary `f`. Both earlier components tie.
The underlying potential comparison is reversed: `3 < callReserve C "f" 0`. -/
example (absent : lookupBy "transfer" C.funs = none) :
    ¬ EntryStatementOwn.TransferLow C R (EntryRank.rank q)
      (.env .msgSender) [.call "f" []] {funs := [("f", {params := [], body := []})]} :=
  (EntryStatementOwn.transfer_fails (S := fun _ => False) follows absent).1

/-- The old rank fails on the hoist of `RankPotential.byteAt (.name "y")`
requested by the prepared condition of `while (x[y] == b) {}`, at `{funs := []}`.
The witness prepares `x` as `bytes32`. Both earlier components tie, while the
underlying potential has `7 < 7 * unit C + 1`. -/
example :
    ¬ EntryStatementOwn.LoopLow C R (EntryRank.rank q)
      {} (RankPotential.byteTest (.name "y")) [] {funs := []} :=
  EntryStatementOwn.loop_fails (fun sc f h => (EntryRank.written_free sc (f := f) h).1)
    (fun sc f h => (EntryRank.written_free sc (f := f) h).2) follows

end RecordedWitnesses

/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementLowTransfer.entry_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms entry_prefix
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementLowTransfer.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms transfer
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementLowTransfer.loweredLoop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms loweredLoop

end Solidity.ElabKnotLaws.RankClosed.StatementLowTransfer

import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryLastComponent
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryRank
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryTurnRoutes
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementAnyRank

/-!
# Own-expression hoist requests at the closing rank

At a chosen own-hoist edge, shallow outputs give strict depth descent from the
original statement, and the request has zero tuple turn. The rank comparison
takes nonincrease of the earlier prefix at the same edge as a hypothesis.
-/
namespace Solidity.ElabKnotLaws.RankClosed.StatementOwnHoistTransfer

open Semantics ElabV2 ElabAgree StmtDecreases
open EntryLastComponent (Shallow below deep joined le_raise prepared_depth requests_level)
open HoistCallTailDecreases (Requests)
open StatementAnyRank (HoistEdge Holds)
open StatementClosed (Chosen Lower)
open StatementLexLift (Stays)
open EntryTupleLast (turn)

variable [freshNames : FreshNames] {C : Contract} {R : RawExpr → RawExpr → Prop}
  {i : Call} {s : RawStmt} {sc reader : ElabScope}
  {α : Type} [WellFoundedRelation α] {d : Call → ElabScope → α}
  {q : Call → ElabScope → Nat}

/-- The chosen own request descends from the original statement when the
prefix before the tuple turn drops or ties at that edge. -/
theorem closing (shallow : Shallow R) (edge : HoistEdge C R Chosen .own i reader s sc)
    (prefixStays : Stays d i reader (d (.stmt s) sc)) :
    Lower (EntryLastComponent.closing (TailLexLift.pair d turn) q) i reader s sc := by
  cases edge with
  | own _ one prep he request =>
    have dark : EntryLastComponent.word s = false ∧ EntryLastComponent.quiet s = false := by
      cases s <;> first | exact ⟨rfl, rfl⟩ | cases one
    have low : WellFoundedRelation.rel (EntryLastComponent.level i) (EntryLastComponent.level (.stmt s)) :=
      below dark ((requests_level shallow request).trans
        ((prepared_depth prep he).trans (le_raise (joined s) (deep s))))
    apply EntryLastComponent.falls _ low
    rcases prefixStays with drop | tie
    · exact .inl (.left _ _ drop)
    rcases (EntryTurnRoutes.requests_quiet request).stays (j := .stmt s) (sc := sc)
        (sc' := sc) with drop | turnTie
    · exact .inl (Prod.lex_def.mpr (.inr ⟨tie, drop⟩))
    · exact .inr (Prod.ext tie turnTie)

/-- The `own` field of `HoistBoundsV2` at `Chosen`, with its original witnesses. -/
theorem own (shallow : Shallow R)
    (prefixStays : ∀ i reader s sc, HoistEdge C R Chosen .own i reader s sc →
      Stays d i reader (d (.stmt s) sc)) :
    ∀ s s' Γ sc, Chosen s → hoistOnly sc s = true → Prepared C sc Γ s s' →
      ∀ e ∈ s'.exprs, ∀ i, Requests C R e i →
        Lower (EntryLastComponent.closing (TailLexLift.pair d turn) q) i sc s sc := by
  intro s s' Γ sc chosen one prep e mem i request
  have edge := HoistEdge.own (C := C) (R := R) chosen one prep mem request
  exact closing shallow edge (prefixStays i sc s sc edge)

/-- The landed path count and payment supply the prefix when their respective
output conditions hold. -/
theorem landed (shallow : Shallow R)
    (keepPath : ∀ sc e v, R e v → OutputCodings.count (PassCodings.codingIn sc) v ≤
      OutputCodings.count (PassCodings.codingIn sc) e)
    (keepPayment : LoopPaymentV2.OutputsKeep R) :
    Holds (HoistEdge C R Chosen .own)
      (EntryLastComponent.closing
        (TailLexLift.pair (StatementLexLift.pair StatementOwnNested.pathCharge LoopPaymentV2.paymentV2) turn) q) := by
  intro i reader s sc edge
  apply closing shallow edge
  cases edge with
  | own chosen one prep mem request =>
    exact NestedOrdinaryOutside.stays_pair_iff.mpr (.inr
      ⟨(StatementOwnNested.pathBounds keepPath).hoistOwn _ _ _ _ chosen one prep _ mem _ request,
       (StatementOwnNested.paymentBounds keepPayment).hoistOwn _ _ _ _ chosen one prep _ mem _ request⟩)

open RankPotential (byteAt byteCtx byteTest_prepared)

include freshNames in
/-- In an empty-function reader, the request from `if (x[y] == b) {}` passes the
transfer with the landed entry schemes, which tie at this edge. -/
theorem byteIndex (C : Contract) (shallow : Shallow R) :
    let sc : ElabScope := { funs := [] }
    Lower (EntryLastComponent.closing
      (TailLexLift.pair (StatementLexLift.pair (DispatchReserve.value EntryRank.leading)
        (DispatchReserve.value RaisedEntry.payment)) turn) q)
      (.hoist (byteAt (.name "y"))) sc PassCostTrailing.test sc := by
  let sc : ElabScope := { funs := [] }
  have prep : Prepared C sc byteCtx PassCostTrailing.test _ :=
    byteTest_prepared (j := .name "y") (k := .name "y") [] [] rfl ((fnPure_other C byteCtx).2.1 "y")
      ((bytesPure_other C byteCtx).2.1 "y") (by simp only [RawExpr.hasIncDec, RawExpr.any]; rfl) rfl
      ((narrowPure_other C sc.unchecked byteCtx).2.1 "y")
  have edge : HoistEdge C R Chosen .own (.hoist (byteAt (.name "y"))) sc PassCostTrailing.test sc :=
    .own trivial rfl prep List.mem_cons_self (.operand (a := byteAt (.name "y")) List.mem_cons_self (.call ..))
  exact closing shallow edge (.inr (Prod.ext
    (PassCostTrailing.tied (S := EntryRank.leading) rfl (fun _ h => (EntryRank.written_free sc h).1) "").1
    (PassCostTrailing.tied (S := RaisedEntry.payment) rfl (fun _ h => (EntryRank.written_free sc h).2) "").1))

/--
info: 'Solidity.ElabKnotLaws.RankClosed.StatementOwnHoistTransfer.closing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms closing

/--
info: 'Solidity.ElabKnotLaws.RankClosed.StatementOwnHoistTransfer.own' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms own

/--
info: 'Solidity.ElabKnotLaws.RankClosed.StatementOwnHoistTransfer.landed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms landed

/--
info: 'Solidity.ElabKnotLaws.RankClosed.StatementOwnHoistTransfer.byteIndex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms byteIndex

end Solidity.ElabKnotLaws.RankClosed.StatementOwnHoistTransfer

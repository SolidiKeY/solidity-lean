import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryDepthDispatch
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryDepthErrorEdges
import Solidity.Correctness.Elab.KnotStable.RankClosed.RankInsert
import Solidity.Correctness.Elab.KnotStable.RankClosed.RequireRequestTransfer
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementRequestSites

/-!
The reached require-error hoist keeps its reader and ties the weighted scope part.
The error-root charge drops before the opened-slice count in `transfer_iff`.
`net_first_iff` gives the condition for the opposite precedence at a rise.
`replay` checks both orders on the recorded strict-rise request.
-/

namespace Solidity.ElabKnotLaws.RankClosed.RequireReasonPrefix
open Semantics ElabV2 ElabAgree
open DispatchReserve (Scheme)
open EntryDepthDispatch (net)
open EntryStatementValue (Meets entryValue)
open RankInsert (Low inserted)
open StatementAnyRank (OwnEdge)
open StatementLexLift (Stays)
open StatementRequestSites (scopePart)
open TailLexLift (pair)

variable [FreshNames] {C : Contract} {R : RawExpr → RawExpr → Prop}
  {i : Call} {s : RawStmt} {child parent : ElabScope}
  {r : RawStmt → List RawExpr} {S : ElabScope → Scheme} {u k : ElabScope → String → Nat}

/-- Both readers agree, and the request cannot enter a constructor. -/
theorem scope_ties (edge : OwnEdge C R .requireErrHoist i child s parent) :
    child = parent ∧ scopePart C i child = scopePart C (.stmt s) parent := by
  cases edge with
  | requireErrHoist lower rest mem request =>
    refine ⟨rfl, ?_⟩
    clear lower rest mem
    induction request with
    | operand _ _ ih => exact ih
    | _ => rfl

/-- The lowered statement, remaining passes, expression membership and request
in the edge are precisely the hoist site of the landed charge law. -/
theorem leading_drop (meets : ∀ sc, Meets R r S sc (u sc) (k sc))
    (edge : OwnEdge C R .requireErrHoist i child s parent) :
    entryValue r S i child < entryValue r S (.stmt s) parent :=
  RequireRequestTransfer.leading_holds meets i child s parent (.inl edge)

variable {α β γ : Type} [WellFoundedRelation α] [WellFoundedRelation β] [WellFoundedRelation γ]
  {D : Call → ElabScope → α} {B : Call → ElabScope → β} {q : Call → ElabScope → γ}

/-- With the charged leading value before the opened-slice count, the exact
condition is that the prefix stays. The later components can have any values,
including at a strict rise of `net`. -/
theorem transfer_iff (meets : ∀ sc, Meets R r S sc (u sc) (k sc))
    (edge : OwnEdge C R .requireErrHoist i child s parent) :
    Low (inserted D (entryValue r S) net B q) i child (.stmt s) parent ↔
      Stays D i child (D (.stmt s) parent) :=
  RankInsert.inserted_of_first (leading_drop meets edge)

/-- If the opened-slice count comes immediately after the prefix and rises,
the prefix itself must already drop. -/
omit [FreshNames] in
theorem net_first_iff (rise : net (.stmt s) parent < net i child) :
    Low (pair D (pair net q)) i child (.stmt s) parent ↔ Low D i child (.stmt s) parent := by
  have blocked : ¬ Low (pair net q) i child (.stmt s) parent := fun low =>
    (Nat.not_le_of_lt rise) (StatementLexLift.stays_nat_iff.mp (RankInsert.pair_iff.mp low).1)
  exact Prod.lex_def.trans
    ⟨fun h => h.elim id fun h => (blocked h.2).elim, Or.inl⟩

private theorem witness_charges (sc : ElabScope) :
    Meets (fun _ _ => False) DispatchReserve.roots EntryRank.leading sc
      (EntryStatementCalls.entry .leading sc) (EntryStatementCalls.entry .leading sc) where
  free := (EntryStatementCalls.entry_suits .leading (fun _ _ (h : False) => h.elim)).free
  enter _ := Nat.le_refl _
  callValue := Nat.lt_of_lt_of_eq Nat.one_pos (EntryRank.callValue_reserve sc).1.symm
  base := EntryStatementValue.base_roots.2.1
  shape := rfl
  top := rfl
  output _ _ h := h.elim

/-- Replay the original strict rise with the dispatch toll. The weighted scope
ties and the landed leading scheme pays before `net`. Putting `net` immediately
after the scope instead makes the comparison fail, for every suffix. -/
theorem replay (B q : Call → ElabScope → Nat) :
    let C : Contract := { vars := [] }
    let sc : ElabScope := { funs := [] }
    let arg := RawExpr.call "#sliceRaw" [.call "string.concat" [], .num 0, .num 0]
    let i := Call.hoist (.call "#sliceCopy" [arg])
    let s := RawStmt.requireErr (.bool true) "#sliceCopy" [arg]
    OwnEdge C (fun _ _ => False) .requireErrHoist i sc s sc ∧
      net i sc = 1 ∧ net (.stmt s) sc = 0 ∧
      Low (inserted (scopePart C) (entryValue DispatchReserve.roots EntryRank.leading) net B q)
        i sc (.stmt s) sc ∧
      ¬ Low (pair (scopePart C) (pair net q)) i sc (.stmt s) sc := by
  dsimp only
  obtain ⟨edge, request_cost, parent_cost⟩ :=
    EntryDepthErrorEdges.requireErrHoist_rises EntryDepthDispatch.fare EntryDepthDispatch.toll
      (EntryDepthDispatch.spent_follows _).call rfl rfl (by decide) (by decide) (by decide)
      (fun _ _ => False)
  have tie := (scope_ties edge).2
  have rise := Nat.lt_of_le_of_lt (Nat.le_of_eq parent_cost)
    (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_of_eq request_cost.symm))
  refine ⟨edge, request_cost, parent_cost, (transfer_iff witness_charges edge).mpr (.inr tie), ?_⟩
  intro low
  have scope_low := (net_first_iff rise).mp low
  rw [RankInsert.Low, tie] at scope_low
  exact Solidity.Stratified.irrefl _ scope_low

#print axioms scope_ties
#print axioms leading_drop
#print axioms transfer_iff
#print axioms net_first_iff
#print axioms replay

end Solidity.ElabKnotLaws.RankClosed.RequireReasonPrefix

import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementAnyRank
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryStatementOwn
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryLastComponent
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryTurnRoutes
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryDepthDispatch
import Solidity.Correctness.Elab.KnotStable.RankClosed.RankInsert

/-!
# Branch comparisons after inserting depth, the tuple turn and the last level

`net_noRise` compares the actual branch, lowered body and generated revert readers.
`carries` transports the four landed branch bounds through the repairs. A component
inserted between leading and payment has to stay at each edge where leading ties.
-/
namespace Solidity.ElabKnotLaws.RankClosed.StatementBranchRankTransfer
open Semantics ElabV2 ElabAgree StmtDecreases
open StatementAnyRank (BranchField BranchEdge NoRise Carries branch_iff)
open StatementLexLift (Stays)
open AnyHoistV2 (BranchBoundsV2)
open EntryDepthDispatch (net fare)
open EntryTailDispatch (weigh weigh_le)
open LoopCodings (most most_le)
open DispatchReserve (value)
open RaisedEntry (payment)
open EntryRank (leading)
open TailLexLift renaming pair → lex

variable [FreshNames] {C : Contract}

omit [FreshNames] in
private theorem net_child {sc : ElabScope} {s t : RawStmt} {b : List RawStmt}
    (hb : b ∈ s.blocks) (ht : t ∈ b) :
    net (.stmt t) {sc with top := false} ≤ net (.stmt s) sc :=
  Nat.sub_le_sub_right ((weigh_le.mp (Nat.le_refl (weigh fare s))).2.2 b hb t ht) 1

/-- Dispatch depth does not rise at any of the four branch edges. -/
theorem net_noRise (f : BranchField) : NoRise (BranchEdge C f) net := by
  intro i child s parent edge
  cases edge with
  | branch mem => exact mem.elim (fun h => net_child (.head _) h) (fun h => net_child (.tail _ (.head _)) h)
  | body mem => exact net_child (.head _) mem
  | message =>
    apply Nat.sub_le_sub_right _ 1
    exact weigh_le.mpr ⟨nofun, nofun, nofun⟩
  | @reason c c' m m' Γ sc prep lit =>
    obtain ⟨bs, bytes⟩ := Option.isSome_iff_exists.mp lit
    obtain rfl := bytesLit_shape m' bs bytes
    have prepared := TryPushCodings.prepared_le EntryDepthDispatch.conditions prep
    have source : most fare (RawStmt.requireReason c m).exprs ≤ weigh fare (.requireReason c m) :=
      most_le.mpr (weigh_le.mp (Nat.le_refl _)).1
    have reason : fare (.bytesLit bs) ≤ weigh fare (.requireReason c m) :=
      Nat.le_trans (TryPushCodings.le_most (.tail _ (.head _))) (Nat.le_trans prepared source)
    apply Nat.sub_le_sub_right _ 1
    refine weigh_le.mpr ⟨?_, nofun, nofun⟩
    intro e he
    rw [RawStmt.exprs, List.mem_singleton] at he
    exact he ▸ reason

private abbrev tail (C : Contract) :=
  lex (fun i _ => EntryLastComponent.level i) (ReasonTrailing.trailing C)

private theorem tail_bounds : BranchBoundsV2 C (tail C) := by
  let zero : Call → ElabScope → Nat := fun _ _ => 0
  have sites : StatementOwnNested.Sites C (fun _ _ => False) (fun _ => False)
      (fun i child s parent => Stays zero i child (zero (.stmt s) parent)) := by
    constructor <;> intros <;> exact .inr rfl
  have ⟨branches, body, message⟩ := ReasonTrailing.trailing_scopeBounds C
  have trailing : BranchBoundsV2 C (ReasonTrailing.trailing C) :=
    ⟨branches.branch, body, message, fun _ _ _ _ _ _ prep lit => ReasonTrailing.reason_drops prep lit⟩
  have closed := EntryLastComponent.branch_bounds sites (fun _ _ _ _ _ _ => .inr rfl) trailing
  apply branch_iff.mpr
  intro f i child s parent edge
  have h := branch_iff.mp closed f i child s parent edge
  rcases Prod.lex_def.mp h with h | ⟨tie, drop⟩
  · rcases Prod.lex_def.mp h with impossible | ⟨_, level⟩
    · exact (Nat.lt_irrefl 0 impossible).elim
    · exact .left _ _ level
  · exact Prod.lex_def.mpr (.inr ⟨congrArg Prod.snd tie, drop⟩)

/-- The inserted component stays at this exact branch edge when the entry leading count ties. -/
def PrefixStays {α : Type} [WellFoundedRelation α] (p : Call → ElabScope → α)
    (f : BranchField) : Prop :=
  ∀ i child s parent, BranchEdge C f i child s parent →
    value leading i child = value leading (.stmt s) parent →
    Stays p i child (p (.stmt s) parent)

private noncomputable abbrev entryPrefix {α : Type} (p : Call → ElabScope → α) :=
  lex (lex (value leading) p) (value payment)

/-- The branch rank with an arbitrary prefix before the tuple turn and the last level. -/
noncomputable abbrev withPrefix {α : Type} (C : Contract) (d : Call → ElabScope → α) :=
  EntryRawPrelude.ahead net (EntryTupleLast.rank d (tail C))

/-- A supplied replacement prefix stays at each original branch edge. -/
def ReplacementStays {α : Type} [WellFoundedRelation α] (d : Call → ElabScope → α)
    (f : BranchField) : Prop :=
  ∀ i child s parent, BranchEdge C f i child s parent →
    Stays d i child (d (.stmt s) parent)

private theorem add_turn_and_depth {α : Type} [WellFoundedRelation α] {d : Call → ElabScope → α}
    (bare : BranchBoundsV2 C (lex d (tail C))) (f : BranchField) :
    StatementAnyRank.Holds (BranchEdge C f) (withPrefix C d) := by
  intro i child s parent edge
  have turned := EntryTurnRoutes.branch_lifts bare
  exact (EntryRawPrelude.ahead_iff (branch_iff.mp turned f i child s parent edge)).mpr
    (net_noRise f i child s parent edge)

/-- If leading or payment is replaced, the supplied prefix stays on the same edges. -/
theorem carries_of_replacement {α : Type} [WellFoundedRelation α] {d : Call → ElabScope → α}
    (stay : ∀ f, ReplacementStays (C := C) d f) (f : BranchField) :
    Carries (BranchEdge C f) (EntryRank.rank (ReasonTrailing.trailing C)) (withPrefix C d) := by
  have bare : BranchBoundsV2 C (lex d (tail C)) := branch_iff.mpr fun f i child s parent edge =>
    RankInsert.pair_iff.mpr ⟨stay f i child s parent edge, fun _ =>
      branch_iff.mp tail_bounds f i child s parent edge⟩
  exact fun i child s parent edge _ => add_turn_and_depth bare f i child s parent edge

/-- The rank shape for these comparisons, with the supplied prefix component. -/
noncomputable abbrev repaired {α : Type} (C : Contract) (p : Call → ElabScope → α) :=
  withPrefix C (entryPrefix p)

/-- The four comparisons in the form consumed by `StatementAnyRank.branch`. -/
theorem carries {α : Type} [WellFoundedRelation α] {p : Call → ElabScope → α}
    (stay : ∀ f, PrefixStays (C := C) p f) (f : BranchField) :
    Carries (BranchEdge C f) (EntryRank.rank (ReasonTrailing.trailing C)) (repaired C p) := by
  have old := EntryStatementOwn.trailing_branch C
  have bare : BranchBoundsV2 C (lex (entryPrefix p) (tail C)) := StatementAnyRank.branch old
    (fun f i child s parent edge low => (RankInsert.between_iff low).mpr fun tie =>
      ⟨stay f i child s parent edge tie, fun _ _ => branch_iff.mp tail_bounds f i child s parent edge⟩)
  exact fun i child s parent edge _ => add_turn_and_depth bare f i child s parent edge

/-- The existing empty literal case also descends at the repaired rank. -/
theorem empty_reason {α : Type} [WellFoundedRelation α] {p : Call → ElabScope → α}
    (stay : ∀ f, PrefixStays (C := C) p f) (Γ : ECtx) (sc : ElabScope) :
    StatementClosed.Lower (repaired C p) (.stmt (.revertReason (.bytesLit []))) {sc with top := false}
      (.requireReason (.bool true) (.bytesLit [])) sc := by
  obtain ⟨prep, bytes, _⟩ := StatementOwnNested.reservedEmptyReason_fails C Γ sc
  exact (StatementAnyRank.branch (EntryStatementOwn.trailing_branch C) (carries stay)).reason
    _ _ _ _ _ _ prep bytes

example (Γ : ECtx) (sc : ElabScope) :
    StatementClosed.Lower (repaired C fun _ _ => (0 : Nat)) (.stmt (.revertReason (.bytesLit [])))
      {sc with top := false} (.requireReason (.bool true) (.bytesLit [])) sc :=
  empty_reason (fun _ _ _ _ _ _ _ => .inr rfl) Γ sc

end Solidity.ElabKnotLaws.RankClosed.StatementBranchRankTransfer

import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryLastComponent
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryTryRoom
import Solidity.Correctness.Elab.KnotStable.RankClosed.RankInsert
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementAnyRank

/-! Catch-clause and binder requests at the repaired statement rank.

The level and depth comparisons use membership in the error, panic or fallback
block. For a binder that member is the initialized memory declaration, whose
level and depth equal those of the emitted bare declaration. The roomed drop
transfers at the original parent and child scopes. A prefix placed before that
drop must stay or fall at the same edge.
-/

namespace Solidity.ElabKnotLaws.RankClosed.TryClauseBinderTransfer
open Semantics ElabV2
open EntryTryRoom (TryBase roomed)
open StatementAnyRank (Holds OwnEdge)
open StatementLexLift (Stays pair)
open StatementClosed (Lower)

variable {C : Contract} {R : RawExpr → RawExpr → Prop}
  {e : RawExpr} {g : String} {args : List RawExpr} {rets : List (RawTy × String)}
  {ok err pnc other : List RawStmt} {code : Option String} {sc : ElabScope}
  {t : RawStmt} {T : RawTy} {x n : String}

local notation "parent" => RawStmt.tryCall e g args rets ok err code pnc other
local notation "childScope" => ({sc with top := false} : ElabScope)

/-- The call level and lexicographic depth for a member of any of the three catch blocks. -/
theorem clause_levels (member : t ∈ err ∨ t ∈ pnc ∨ t ∈ other) :
    CallTrailing.level C (CallTrailing.params childScope) (.stmt t) ≤
      CallTrailing.level C (CallTrailing.params sc) (.stmt parent) ∧
    EntryLastComponent.Le (EntryLastComponent.level (.stmt t)) (EntryLastComponent.level (.stmt parent)) := by
  change CallTrailing.level C (CallTrailing.params sc) (.stmt t) ≤
    CallTrailing.level C (CallTrailing.params sc) (.stmt parent) ∧ _
  have compares {b : List RawStmt} (block : b ∈ parent.blocks) (mem : t ∈ b) :=
    And.intro ((CallTrailing.statement_level (C := C) (M := CallTrailing.params sc) parent).2 b block t mem)
      (EntryLastComponent.nested_level block mem)
  rcases member with mem | mem | mem
  · exact compares (b := err) (by simp [RawStmt.blocks]) mem
  · exact compares (b := pnc) (by simp [RawStmt.blocks]) mem
  · exact compares (b := other) (by simp [RawStmt.blocks]) mem

private theorem binder_levels_eq (M : Nat) :
    CallTrailing.level C M (.stmt (.declMemory T x none)) =
      CallTrailing.level C M (.stmt (.declMemory T x (some (.name n)))) ∧
    EntryLastComponent.level (.stmt (.declMemory T x none)) =
      EntryLastComponent.level (.stmt (.declMemory T x (some (.name n)))) := by
  constructor
  · simp [CallTrailing.level, RawStmt.flatMapDeep_eq, RawStmt.blocks, CallTrailing.top,
      RawStmt.exprs, CallTrailing.tallies, CallTrailing.tally]
  · simp [EntryLastComponent.level, EntryLastComponent.word, EntryLastComponent.quiet,
      EntryLastComponent.deep, RawStmt.flatMapDeep_eq, RawStmt.blocks, EntryLastComponent.asks,
      RawStmt.exprs, EntryLastComponent.depths, EntryLastComponent.depth, EntryLastComponent.sup_zero]

/-- Compare the emitted declaration using the original declaration's catch-block membership. -/
theorem binder_levels (member : .declMemory T x (some (.name n)) ∈ err ++ pnc ++ other) :
    CallTrailing.level C (CallTrailing.params childScope) (.stmt (.declMemory T x none)) ≤
      CallTrailing.level C (CallTrailing.params sc) (.stmt parent) ∧
    EntryLastComponent.Le (EntryLastComponent.level (.stmt (.declMemory T x none)))
      (EntryLastComponent.level (.stmt parent)) := by
  rw [(binder_levels_eq (C := C) (T := T) (x := x) (n := n) (CallTrailing.params childScope)).1,
    (binder_levels_eq (C := C) (T := T) (x := x) (n := n) (CallTrailing.params childScope)).2]
  exact clause_levels (by simpa only [List.mem_append, or_assoc] using member)

variable [FreshNames] {ρ : List RawExpr → Nat} {u : Call → ElabScope → Nat}

/-- The landed base obligation at a try parent with a witnessed edge of the selected field. -/
abbrev Bases (C : Contract) (R : RawExpr → RawExpr → Prop) (field : StatementAnyRank.OwnField)
    (ρ : List RawExpr → Nat) (u : Call → ElabScope → Nat) : Prop :=
  ∀ e g args rets ok err code pnc other sc,
    (∃ i, OwnEdge C R field i {sc with top := false} (.tryCall e g args rets ok err code pnc other) sc) →
      TryBase C R ρ u e g args rets ok err code pnc other sc

/-- The selected roomed base drops at every clause edge. -/
theorem clause_roomed (base : Bases C R .tryClause ρ u) : Holds (OwnEdge C R .tryClause) (roomed ρ u) := by
  intro i sc' s sc edge
  cases edge with
  | tryClause member =>
    exact EntryTryRoom.roomed_lt (base _ _ _ _ _ _ _ _ _ _ ⟨_, .tryClause member⟩) (.clause member)

/-- The selected roomed base drops at every binder edge, using the initialized member. -/
theorem binder_roomed (base : Bases C R .tryBinder ρ u) : Holds (OwnEdge C R .tryBinder) (roomed ρ u) := by
  intro i sc' s sc edge
  cases edge with
  | tryBinder member =>
    exact EntryTryRoom.roomed_lt (base _ _ _ _ _ _ _ _ _ _ ⟨_, .tryBinder member⟩) (.binder member)

variable {α : Type} [WellFoundedRelation α] {d : Call → ElabScope → α}

private noncomputable abbrev withCallLevel (C : Contract) (d : Call → ElabScope → α) :=
  pair d (fun i sc => CallTrailing.level C (CallTrailing.params sc) i)

/-- The selected prefix, followed by the call level, depth and roomed base. -/
noncomputable abbrev rank (C : Contract) (d : Call → ElabScope → α)
    (ρ : List RawExpr → Nat) (u : Call → ElabScope → Nat) :=
  EntryLastComponent.closing (withCallLevel C d) (roomed ρ u)

private theorem prefix_iff {i : Call} {s : RawStmt} {sc' : ElabScope}
    (levels : CallTrailing.level C (CallTrailing.params sc') i ≤
        CallTrailing.level C (CallTrailing.params sc) (.stmt s) ∧
      EntryLastComponent.Le (EntryLastComponent.level i) (EntryLastComponent.level (.stmt s)))
    (drop : Lower (roomed ρ u) i sc' s sc) :
    Lower (rank C d ρ u) i sc' s sc ↔ Stays d i sc' (d (.stmt s) sc) := by
  constructor
  · intro low
    have stay : Stays (fun i sc => (withCallLevel C d i sc, EntryLastComponent.level i))
        i sc' (withCallLevel C d (.stmt s) sc, EntryLastComponent.level (.stmt s)) :=
      (StatementLexLift.rel_iff.mp low).stays
    exact (RankInsert.pair_stays_iff.mp (RankInsert.pair_stays_iff.mp stay).1).1
  · intro stayPrefix
    exact EntryLastComponent.keeps
      (RankInsert.pair_stays_iff.mpr ⟨stayPrefix, fun _ => StatementLexLift.stays_nat_iff.mpr levels.1⟩)
      levels.2 drop

/-- At the witnessed clause edge, the prefixed rank drops exactly when the selected prefix stays. -/
theorem clause_prefix_iff (base : Bases C R .tryClause ρ u) {i sc' s sc}
    (edge : OwnEdge C R .tryClause i sc' s sc) :
    Lower (rank C d ρ u) i sc' s sc ↔ Stays d i sc' (d (.stmt s) sc) := by
  refine prefix_iff ?_ (clause_roomed base i sc' s sc edge)
  cases edge with
  | tryClause member => exact clause_levels member

/-- At the witnessed binder edge, the prefixed rank drops exactly when the selected prefix stays. -/
theorem binder_prefix_iff (base : Bases C R .tryBinder ρ u) {i sc' s sc}
    (edge : OwnEdge C R .tryBinder i sc' s sc) :
    Lower (rank C d ρ u) i sc' s sc ↔ Stays d i sc' (d (.stmt s) sc) := by
  refine prefix_iff ?_ (binder_roomed base i sc' s sc edge)
  cases edge with
  | tryBinder member => exact binder_levels member

/-- The clause input of the arbitrary-rank statement assembly. -/
theorem tryClause (base : Bases C R .tryClause ρ u)
    (stayPrefix : ∀ i sc' s sc, OwnEdge C R .tryClause i sc' s sc → Stays d i sc' (d (.stmt s) sc)) :
    Holds (OwnEdge C R .tryClause) (rank C d ρ u) :=
  fun i sc' s sc edge => (clause_prefix_iff base edge).mpr (stayPrefix i sc' s sc edge)

/-- The binder input of the arbitrary-rank statement assembly. -/
theorem tryBinder (base : Bases C R .tryBinder ρ u)
    (stayPrefix : ∀ i sc' s sc, OwnEdge C R .tryBinder i sc' s sc → Stays d i sc' (d (.stmt s) sc)) :
    Holds (OwnEdge C R .tryBinder) (rank C d ρ u) :=
  fun i sc' s sc edge => (binder_prefix_iff base edge).mpr (stayPrefix i sc' s sc edge)

end Solidity.ElabKnotLaws.RankClosed.TryClauseBinderTransfer

import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementAnyRank
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementOwnReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryDepthDispatch
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryLastComponent

/-!
# Revert holders and their reads at the repaired rank

The emitted bytes holder (`data`), string holder (`held`), and branch revert that
reads the string holder (`read`) are compared at the original `HoistEdge` sites.
The emitted shapes have zero net at measured outputs. On a net tie, the remaining
prefix must stay at the corresponding edge. The holder comparisons use the
landed syntactic-depth drops, with `Shallow` on the actual output relation.
For `read`, `read_tie_iff` identifies the final drop when all earlier components
tie, and `ReasonTrailing.read_drops` supplies it for that choice of last component.
-/
namespace Solidity.ElabKnotLaws.RankClosed.StatementRevertHolderTransfer
open Semantics ElabV2 ElabAgree StmtDecreases
open StatementAnyRank (Edges Holds HoistEdge)
open StatementClosed (Chosen Lower)
open EntryDepthDispatch (fare net)
open EntryLastComponent (Shallow Le closing)
open EntryRawPrelude (ahead)
open StatementLexLift (Stays rel_iff)

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {sc sc' : ElabScope}
  {i : Call} {s : RawStmt} {c m v : RawExpr} {T x : String}

/-- Retain the output relation at the same successful run and add its measured fare. -/
abbrev WithFareZero (R : RawExpr → RawExpr → Prop) (e v : RawExpr) : Prop :=
  R e v ∧ fare v = 0

theorem measured_outputs [FreshNames] {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))] {p : Call → ElabScope → α}
    (out : AnyHoistV2.WithinV2 C R p) :
    AnyHoistV2.WithinV2 C (WithFareZero R) p :=
  fun e sc v run => ⟨out e sc v run, (EntryDepthDispatch.outputs (ElabV3.weightedRank C p) C e sc v run).1⟩

/-- A holder measures only its initializer. -/
theorem holder_net : net (.stmt (holder T x v)) sc = fare v - 1 := by
  change EntryTailDispatch.weigh fare (holder T x v) - 1 = fare v - 1
  rw [EntryTailDispatch.weigh, StatementOwnReserve.holder_roots]
  change max (max (fare v) 0) 0 - 1 = fare v - 1
  simp only [Nat.max_zero]

theorem holder_net_le (zero : fare v = 0) : net (.stmt (holder T x v)) sc ≤ net (.stmt s) sc := by
  rw [holder_net, zero]
  exact Nat.zero_le _

/-- The branch revert reads a name, which has zero fare. -/
theorem read_net : net (.stmt (.revertReason (.name x))) sc = 0 := by
  change EntryTailDispatch.weigh fare (.revertReason (.name x)) - 1 = 0
  rw [EntryTailDispatch.weigh, (StatementOwnReserve.revert_roots "" _).2]
  rfl

section Depth
variable [FreshNames]

-- Isolate the syntactic component of the landed proof. The last component
-- permits its read field and cannot pay for either holder.
private def depthProbe : Call → ElabScope → Nat
  | .stmt (.revertReason (.name _)), _ => 0
  | _, _ => 1

omit [FreshNames] in
private theorem probe_read : depthProbe (.stmt (.revertReason (.name x))) {sc with top := false} <
    depthProbe (.stmt (.requireReason c m)) sc := Nat.zero_lt_one

private theorem probe_bounds (shallow : Shallow R) :
    AnyHoistV2.HoistBoundsV2 C R (closing (fun _ _ => (0 : Nat)) depthProbe) Chosen :=
  EntryLastComponent.hoist_bounds shallow (by constructor <;> intros <;> exact .inr rfl)
    (fun _ _ _ _ => probe_read)

omit [FreshNames] in
private theorem holder_depth
    (drop : Lower (closing (fun _ _ => (0 : Nat)) depthProbe) (.stmt (holder T x v)) sc s sc) :
    WellFoundedRelation.rel (EntryLastComponent.level (.stmt (holder T x v))) (EntryLastComponent.level (.stmt s)) := by
  rcases rel_iff.mp drop with first | ⟨_, last⟩
  · rcases Prod.lex_def.mp first with impossible | ⟨_, depth⟩
    · exact (Nat.lt_irrefl 0 impossible).elim
    · exact depth
  · change 1 < depthProbe (.stmt s) sc at last
    have cap : depthProbe (.stmt s) sc ≤ 1 := by unfold depthProbe; split <;> decide
    exact (Nat.not_lt_of_ge cap last).elim

private theorem read_level (C : Contract) (c m : RawExpr) (x : String) (sc : ElabScope) :
    Le (EntryLastComponent.level (.stmt (.revertReason (.name x)))) (EntryLastComponent.level (.stmt (.requireReason c m))) :=
  (EntryLastComponent.keeps_iff (d := fun _ _ => (0 : Nat)) rfl (probe_read (c := c) (m := m) (x := x)
    (sc := sc))).mp ((probe_bounds (C := C) (R := fun _ _ => False) (fun _ _ h => h.elim)).read c m x sc trivial)
end Depth

section Transfer
variable {α : Type} [WellFoundedRelation α] {d : Call → ElabScope → α} {q : Call → ElabScope → Nat}

/-- The remaining prefix must stay at the original edge where net ties. -/
def PrefixOnNetTie (E : Edges) (d : Call → ElabScope → α) : Prop :=
  ∀ i sc' s sc, E i sc' s sc → net i sc' = net (.stmt s) sc → Stays d i sc' (d (.stmt s) sc)

/-- The last component required at precisely the ties of the earlier components. -/
def ReadDrop (C : Contract) [FreshNames] (R : RawExpr → RawExpr → Prop)
    (d : Call → ElabScope → α) (q : Call → ElabScope → Nat) : Prop :=
  ∀ i sc' s sc, HoistEdge C R Chosen .read i sc' s sc →
    net i sc' = net (.stmt s) sc → d i sc' = d (.stmt s) sc →
    EntryLastComponent.level i = EntryLastComponent.level (.stmt s) → q i sc' < q (.stmt s) sc

theorem read_tie_iff (netTie : net i sc' = net (.stmt s) sc)
    (prefixTie : d i sc' = d (.stmt s) sc) (depthTie : EntryLastComponent.level i = EntryLastComponent.level (.stmt s)) :
    Lower (ahead net (closing d q)) i sc' s sc ↔ q i sc' < q (.stmt s) sc := by
  change WellFoundedRelation.rel (net i sc', ((d i sc', EntryLastComponent.level i), q i sc'))
    (net (.stmt s) sc, ((d (.stmt s) sc, EntryLastComponent.level (.stmt s)), q (.stmt s) sc)) ↔ _
  rw [netTie, prefixTie, depthTie]
  constructor
  · intro low
    rcases Prod.lex_def.mp low with low | ⟨_, low⟩
    · exact (Stratified.irrefl _ low).elim
    · rcases Prod.lex_def.mp low with low | ⟨_, low⟩
      · exact (Stratified.irrefl _ low).elim
      · exact low
  · intro low
    exact Prod.lex_def.mpr (.inr ⟨rfl, Prod.lex_def.mpr (.inr ⟨rfl, low⟩)⟩)

private theorem transfer (netLe : net i sc' ≤ net (.stmt s) sc)
    (lower : net i sc' = net (.stmt s) sc → Lower (closing d q) i sc' s sc) :
    Lower (ahead net (closing d q)) i sc' s sc :=
  Prod.lex_def.mpr ((Nat.lt_or_eq_of_le netLe).imp_right fun tie => ⟨tie, lower tie⟩)

variable [FreshNames]

/-- The bytes-holder field, at both revert forms and with the original prepared statement and output. -/
theorem data (shallow : Shallow R) (fareZero : ∀ a v, R a v → fare v = 0)
    (stayOnTie : PrefixOnNetTie (HoistEdge C R Chosen .data) d) :
    Holds (HoistEdge C R Chosen .data) (ahead net (closing d q)) := by
  intro i sc' s sc edge
  cases edge with
  | data form chosen prep out =>
    exact transfer (holder_net_le (fareZero _ _ out)) fun tie =>
      EntryLastComponent.falls (stayOnTie _ _ _ _ (.data form chosen prep out) tie)
        (holder_depth ((probe_bounds shallow).data _ form _ _ _ _ _ _ chosen prep out))

/-- The string-holder field, at the original prepared require and hoisted reason. -/
theorem held (shallow : Shallow R) (fareZero : ∀ a v, R a v → fare v = 0)
    (stayOnTie : PrefixOnNetTie (HoistEdge C R Chosen .held) d) :
    Holds (HoistEdge C R Chosen .held) (ahead net (closing d q)) := by
  intro i sc' s sc edge
  cases edge with
  | held chosen prep out =>
    exact transfer (holder_net_le (fareZero _ _ out)) fun tie =>
      EntryLastComponent.falls (stayOnTie _ _ _ _ (.held chosen prep out) tie)
        (holder_depth ((probe_bounds shallow).held _ _ _ _ _ _ _ _ chosen prep out))

/-- Holder comparisons for the fare-refined relation admitted by `measured_outputs`. -/
theorem measured_holders (shallow : Shallow R)
    (bytesStay : PrefixOnNetTie (HoistEdge C (WithFareZero R) Chosen .data) d)
    (stringStay : PrefixOnNetTie (HoistEdge C (WithFareZero R) Chosen .held) d) :
    Holds (HoistEdge C (WithFareZero R) Chosen .data) (ahead net (closing d q)) ∧
    Holds (HoistEdge C (WithFareZero R) Chosen .held) (ahead net (closing d q)) :=
  ⟨data (fun a v h => shallow a v h.1) (fun _ _ h => h.2) bytesStay,
    held (fun a v h => shallow a v h.1) (fun _ _ h => h.2) stringStay⟩

/-- The read field, at the branch scope used by the reader. -/
theorem read (stayOnTie : PrefixOnNetTie (HoistEdge C R Chosen .read) d)
    (last : ReadDrop C R d q) :
    Holds (HoistEdge C R Chosen .read) (ahead net (closing d q)) := by
  intro i sc' s sc edge
  cases edge with
  | @read c m x sc chosen =>
    refine transfer (by rw [read_net]; exact Nat.zero_le _) fun netTie => ?_
    have stay := stayOnTie _ _ _ _ (.read chosen) netTie
    rcases stay with earlier | prefixTie
    · exact rel_iff.mpr (.inl (Prod.lex_def.mpr (.inl earlier)))
    rcases read_level C c m x sc with major | ⟨major, minor⟩
    · exact EntryLastComponent.falls (.inr prefixTie) (Prod.lex_def.mpr (.inl major))
    rcases Nat.lt_or_eq_of_le minor with minor | minor
    · exact EntryLastComponent.falls (.inr prefixTie) (Prod.lex_def.mpr (.inr ⟨major, minor⟩))
    · have depthTie := Prod.ext major minor
      exact rel_iff.mpr (.inr ⟨Prod.ext prefixTie depthTie, last _ _ _ _ (.read chosen) netTie prefixTie depthTie⟩)

omit [WellFoundedRelation α] in
theorem trailing_read : ReadDrop C R d (ReasonTrailing.trailing C) := by
  intro i sc' s sc edge _ _ _
  cases edge
  exact ReasonTrailing.read_drops _ _ _ _

section Computed
open PassCostTrailing (zero element wrapped)

omit [FreshNames] in
private theorem eq_shallow : Shallow Eq := by
  intro a v h
  cases h
  exact .refl _

/-- The unchecked computed value has zero fare and still raises `refined` at each bytes holder.
The prepared statement and admitted output are the original guards. -/
theorem computed_data {w : RawExpr → RawStmt} {Γ : ECtx}
    (form : w = RawStmt.revertReason ∨ w = RawStmt.revertRaw)
    (chosen : Chosen (w element)) (prep : Prepared C sc Γ (w element) (w wrapped))
    (out : R wrapped wrapped) (stayOnTie : PrefixOnNetTie (HoistEdge C R Chosen .data) d) :
    FreshCallValue.refined C (.stmt (w element)) sc <
      FreshCallValue.refined C (.stmt (holder "bytes" x wrapped)) sc ∧
    Lower (ahead net (closing d q)) (.stmt (holder "bytes" x wrapped)) sc (w element) sc := by
  refine ⟨(PassCostTrailing.refined_rises x).2.1 w form, transfer (holder_net_le rfl) fun tie => ?_⟩
  exact EntryLastComponent.falls (stayOnTie _ _ _ _ (.data form chosen prep out) tie)
    (holder_depth ((probe_bounds eq_shallow).data _ form _ _ _ _ _ _ chosen prep rfl))

/-- The corresponding computed string holder, with the original preparation and output.
The prepared value is nonliteral, as required by the computed reader. -/
theorem computed_reason {Γ : ECtx}
    (chosen : Chosen (.requireReason zero element))
    (prep : Prepared C sc Γ (.requireReason zero element) (.requireReason zero wrapped))
    (out : R wrapped wrapped) (stayOnTie : PrefixOnNetTie (HoistEdge C R Chosen .held) d) :
    wrapped.bytesLit? = none ∧
    FreshCallValue.refined C (.stmt (.requireReason zero element)) sc <
      FreshCallValue.refined C (.stmt (holder "string" x wrapped)) sc ∧
    Lower (ahead net (closing d q)) (.stmt (holder "string" x wrapped)) sc (.requireReason zero element) sc := by
  refine ⟨rfl, (PassCostTrailing.refined_rises x).2.2, transfer (holder_net_le rfl) fun tie => ?_⟩
  exact EntryLastComponent.falls (stayOnTie _ _ _ _ (.held chosen prep out) tie)
    (holder_depth ((probe_bounds eq_shallow).held _ _ _ _ _ _ _ _ chosen prep rfl))
end Computed

end Transfer
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementRevertHolderTransfer.data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms data

/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementRevertHolderTransfer.held' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms held

/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementRevertHolderTransfer.read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms read

/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementRevertHolderTransfer.read_tie_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms read_tie_iff

end Solidity.ElabKnotLaws.RankClosed.StatementRevertHolderTransfer

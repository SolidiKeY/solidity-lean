import Solidity.Correctness.Elab.KnotStable.RankClosed.RaisedSlices
import Solidity.Correctness.Elab.KnotStable.RankClosed.SliceRawOpenTransfer
import Solidity.Correctness.Elab.KnotStable.RankClosed.SelfCallHeads
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryStatementValue

/-!
# Statement-value transfer for generated slice statements

The held index and both element copies have no self-call or custom-error roots,
including inside the copy loops. A reached raw prelude has the same property
under `RawOpenAgrees`, and a descriptor opener emits an empty prelude.
Consequently the existing statement comparison transfers at the same reader
and enclosing hoist to both extended values.
-/
namespace Solidity.ElabKnotLaws.RankClosed.SliceGeneratedErrorValue

open Semantics ElabV2 ElabV3 ElabAgree ElabAgree.HoistBuiltinDecreases
open DispatchReserve (Scheme value)
open EntryStatementValue (entryValue entryValue_eq errorRoots)
open RaisedSlices (Unopened)
open SelfCallHeads (rootsV2 selfRoots valueV2 valueV2_eq)
open SliceOpenBoundsV2 (flat_count open_writes)
open SliceRawOpenTransfer (RawOpenAgrees)

variable {R : RawExpr → RawExpr → Prop} {e : RawExpr} {s : RawStmt}
  {S : ElabScope → Scheme} {sc : ElabScope}

private abbrev NoAddedRoots (s : RawStmt) : Prop :=
  s.flatMapDeep selfRoots = [] ∧ s.flatMapDeep errorRoots = []

private theorem unopened_roots (edge : Unopened R e s) : NoAddedRoots s := by
  cases edge with
  | held => constructor <;> rw [RawStmt.flatMapDeep_eq] <;> rfl
  | @copy _ _ _ _ _ s _ _ _ _ _ hc hs =>
    revert s
    cases hc <;>
      simp only [NoAddedRoots, sliceCopyBody, List.forall_mem_cons, List.not_mem_nil,
        false_implies, implies_true, RawStmt.flatMapDeep_eq, selfRoots, errorRoots,
        RawStmt.blocks, List.cons_append, List.nil_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, eq_self, and_true]

private theorem prelude_roots (agrees : RawOpenAgrees) {t : String} {view : RawExpr}
    {v : SliceView} {pre : List RawStmt}
    (run : inlineSliceOpen t view = .ok (v, pre)) (mem : s ∈ pre) : NoAddedRoots s := by
  rcases ElabCallHeight.inlineSliceOpen_cases _ _ _ _ run with ⟨_, rfl⟩ | ⟨b, i, j, rfl⟩
  · cases mem
  · cases open_writes (flat_count fun _ => 0) ⟨rfl, Nat.le_refl _, rfl, Nat.le_refl _,
      Nat.le_refl _⟩ (.inl ⟨rfl, rfl⟩) (agrees t b i j v pre run) s mem <;>
      constructor <;> rw [RawStmt.flatMapDeep_eq] <;> rfl

private theorem values_eq (none : NoAddedRoots s) :
    valueV2 S (.stmt s) sc = value S (.stmt s) sc ∧
      entryValue rootsV2 S (.stmt s) sc = value S (.stmt s) sc := by
  have self : valueV2 S (.stmt s) sc = value S (.stmt s) sc :=
    valueV2_eq _ _ fun _ eq => by cases eq; exact none.1
  refine ⟨self, ?_⟩
  rw [entryValue_eq (i := .stmt s) (fun _ eq => by cases eq; exact none.2)]
  exact self

/-- Held declarations and the reached statements of either copy body keep their
value at both extensions of the dispatch scheme. -/
theorem unopened_values (edge : Unopened R e s) :
    valueV2 S (.stmt s) sc = value S (.stmt s) sc ∧
      entryValue rootsV2 S (.stmt s) sc = value S (.stmt s) sc :=
  values_eq (unopened_roots edge)

/-- Every statement in the exact successful opener result keeps both values. -/
theorem prelude_values (agrees : RawOpenAgrees) {t : String} {view : RawExpr}
    {v : SliceView} {pre : List RawStmt}
    (run : inlineSliceOpen t view = .ok (v, pre)) (mem : s ∈ pre) :
    valueV2 S (.stmt s) sc = value S (.stmt s) sc ∧
      entryValue rootsV2 S (.stmt s) sc = value S (.stmt s) sc :=
  values_eq (prelude_roots agrees run mem)

/-- Transfer the statement comparison to both extensions at the original parent
and reader, using the original opening result and membership on a prelude edge. -/
theorem statement_le (agrees : RawOpenAgrees) (edge : SliceGenerated R e s)
    (low : value S (.stmt s) sc ≤ value S (.hoist e) sc) :
    valueV2 S (.stmt s) sc ≤ valueV2 S (.hoist e) sc ∧
      entryValue rootsV2 S (.stmt s) sc ≤ entryValue rootsV2 S (.hoist e) sc := by
  have same : valueV2 S (.stmt s) sc = value S (.stmt s) sc ∧
      entryValue rootsV2 S (.stmt s) sc = value S (.stmt s) sc := by
    cases edge with
    | held off len past x out => exact unopened_values (.held off len past x out)
    | copy T L j r run hc mem => exact unopened_values (R := R) (.copy T L j r run hc mem)
    | prelude _ _ run mem => exact prelude_values agrees run mem
  constructor
  · rw [same.1]
    exact low
  · rw [same.2]
    exact low

/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceGeneratedErrorValue.unopened_values' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms unopened_values

/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceGeneratedErrorValue.prelude_values' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms prelude_values

/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceGeneratedErrorValue.statement_le' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms statement_le

end Solidity.ElabKnotLaws.RankClosed.SliceGeneratedErrorValue

import Solidity.Backend.Aggregates.G18Physical
import Solidity.Backend.Aggregates.IntegerArrays

/-!
# Mutation kills: compiled arrays, byte slices and mapping accesses

Each theorem is a law of a definition of `Backend/Aggregates/` that one small change of the
definition breaks, where the modules using the definition still checked.  The docstrings
name the change.
-/

namespace Solidity.MutationKillsBackendAggregates
open Backend.Aggregates

/-- An index equal to the array's length, or past it, selects the value zero.
Mutant: `G18Physical.values` selects `1` there. -/
theorem values_past_end {H : HTy} (hp : Heap H) (r : HRef H (.array (.prim .uint)))
    (i : Fin Evm.W) (h : hp.len r .dyn ≤ i.val) :
    (G18Physical.values hp r [i]).map (·.val) = [0] := by
  simp only [G18Physical.values, List.map_cons, List.map_nil]
  rw [List.getElem?_eq_none h]
  rfl

/-- Copying an integer array argument needs two layers of evaluation: with a smaller budget a
well-formed argument times out and leaves the state as it was.
Mutant: `IntegerArrays.Expression.scopedCopy` evaluates with one layer more than its budget. -/
theorem scopedCopy_low_budget {E : Source.Env} {caller : Source.RCtx} (t : Source.IntTy)
    (G : Source.Glob E) (frame : Source.Fr) {budget : Nat} (small : budget ≤ 1)
    (data : Roadmap.Bytes) (index : Nat) {offset length : Nat}
    (entry : Source.cdTail data index 32 = .ok (offset, length))
    (source : Source.EMState E caller) :
    (IntegerArrays.Expression.scopedCopy t G frame budget data index).run source =
      (.error .timeout, source) := by
  unfold IntegerArrays.Expression.scopedCopy
  rw [Source.Hoare.run_bind, Source.decodeArg_cdArray_run data index (.int t) rfl,
    Source.cdHeadBytes_of_word (τ := .int t) rfl, Source.cdArg, entry]
  match budget, small with
  | 0, _ => rfl
  | 1, _ => rfl

end Solidity.MutationKillsBackendAggregates

/-- info: 'Solidity.MutationKillsBackendAggregates.values_past_end' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.MutationKillsBackendAggregates.values_past_end
/-- info: 'Solidity.MutationKillsBackendAggregates.scopedCopy_low_budget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Solidity.MutationKillsBackendAggregates.scopedCopy_low_budget

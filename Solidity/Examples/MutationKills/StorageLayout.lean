import Solidity.Storage.Representation.Members

/-!
# Mutation kills: storage layout

Each theorem is a law of a definition of `Solidity/Storage/` that one small change of the
definition breaks, where the rebuilt modules that name the definition still checked.
The docstrings name the change.
-/

namespace Solidity.MutationKillsStorageLayout

open Solidity.Storage Solidity.Storage.Representation

/-- The depth of a location is the number of hashes that compute its slot.
Mutant: `Loc.depth` is `1` on a root slot, which no hash computes. -/
theorem depth_eq_hashes (N : Nat) (H : Pre → Nat) (l : Storage.Loc) :
    l.depth = (Storage.Loc.pres N H l).length := by
  induction l with
  | root _ => rfl
  | hash _ _ _ ih | data _ _ ih =>
    simp only [Storage.Loc.depth, Storage.Loc.pres, List.length_append, List.length_singleton, ih]

/-- Each state variable of a contract is stored right after the ones laid out before it,
counted from the slot the storage starts at.  Mutant: `StoreRep` starts one slot later. -/
theorem state_variable_slot {C : Contract} {st : Solidity.Storage C} {ts : List STy}
    {l : Storage.Loc} {w : Store} (h : StoreRep st ts l w) {f : Name} {T : Ty}
    (member : Semantics.lookupBy f C.vars = some T) :
    ∃ t i, ts[i]? = some t ∧
      ValueRep (st.get member) t (l.add (STy.sizes (ts.take i))) w :=
  FieldsRep.get h member

end Solidity.MutationKillsStorageLayout

/-- info: 'Solidity.MutationKillsStorageLayout.depth_eq_hashes' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.MutationKillsStorageLayout.depth_eq_hashes

/-- info: 'Solidity.MutationKillsStorageLayout.state_variable_slot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.MutationKillsStorageLayout.state_variable_slot

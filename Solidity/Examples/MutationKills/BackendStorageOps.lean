import Solidity.Backend.StorageOps.AlternatingLifecycle
import Solidity.Backend.StorageOps.FixedSnapshotRoot
import Solidity.Backend.StorageOps.Touched

/-!
# Mutation kills: compiled storage operations

Each theorem is a law of a definition of `Backend/StorageOps/` that one small change of
the definition breaks, where every module depending on the definition still checked
(mutation run of the protocol in `docs/audits/direction-tools/mutation-run/`).
The docstrings name the change.
-/

namespace Solidity.Examples.MutationKills.BackendStorageOps

open Solidity.Backend.StorageOps
open TypeGraph Solidity.Storage Solidity.Storage.Representation Solidity.Storage.Representation.Graph

/-- `copyTouched` lists the element addresses live in the old destination as well as those
live in the source.  Mutant: it counts the source length alone and so omits the
destination's tail beyond the source. -/
theorem mem_copyTouched {n : Nat} {G : Schema n} {E : TypeGraph.Ty n}
    (base : Solidity.Storage.Loc) (stride : Nat) (positive : 0 < stride)
    (old src : Value G (.array E)) (i : Nat) :
    base.add (i * stride) ∈ copyTouched base stride old src ↔
      i < old.length.val ∨ i < src.length.val := by
  rw [copyTouched, touched_index_iff _ _ _ _ positive]
  omega

/-- A pop phase that fails has no later push peak to cover, so its coverage holds.
Mutant: `popHeaderCoverage` is `False` when the pops fail. -/
theorem popHeaderCoverage_failed {n : Nat} {G : Schema n} {E : TypeGraph.Ty n}
    (count : Nat) (rest : List Nat) (old : Value G (.array E))
    (failed : LifecycleSchedules.graphPops count old = none) :
    AlternatingLifecycle.popHeaderCoverage (count :: rest) old := by
  simp only [AlternatingLifecycle.popHeaderCoverage, failed]

/-- The members of `FixedSnapshotRoot.queries` are exactly the header and element queries
of every child, the first included.  Mutant: it skips child `0`. -/
theorem mem_fixedSnapshot_queries {n : Nat} {G : Schema n} {p : PrimTy} (m : FixedSize)
    (indices : List Index) (q : Query G (.fixed (.array (.prim p)) m)) :
    q ∈ FixedSnapshotRoot.queries m indices ↔
      ∃ i, ∃ r ∈ PrimitivePop.queries indices,
        r.prefix (TargetFixedArrayCopy.childPath m i) = q := by
  simp only [FixedSnapshotRoot.queries, List.mem_flatMap, List.mem_map, ClearDemands.fin_mem,
    true_and]

end Solidity.Examples.MutationKills.BackendStorageOps

/-- info: 'Solidity.Examples.MutationKills.BackendStorageOps.mem_copyTouched' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.BackendStorageOps.mem_copyTouched
/-- info: 'Solidity.Examples.MutationKills.BackendStorageOps.popHeaderCoverage_failed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.BackendStorageOps.popHeaderCoverage_failed
/-- info: 'Solidity.Examples.MutationKills.BackendStorageOps.mem_fixedSnapshot_queries' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.BackendStorageOps.mem_fixedSnapshot_queries

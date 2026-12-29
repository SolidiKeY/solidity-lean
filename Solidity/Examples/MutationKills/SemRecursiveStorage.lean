import Solidity.Examples.RecursiveStorage

/-!
# Mutation kills: storage with recursive struct types

The mutation run of `Semantics/RecursiveStorage/` (protocol of
`docs/audits/direction-tools/mutation-run/`) left only changes of the path printers
`Step.toStr` and `Path.toStr` in `Paths.lean` alive: no theorem or example read them.
The example below fails under each of those changes.
-/

namespace Solidity.MutationKillsSemRecursiveStorage

open Solidity.TypeGraph

/-- The place `[2][1].next[1].value` below a `MapNode[][3]`: one step of each kind, and
the recursive struct entered again through its mapping `next`. -/
def place : TypeGraph.Path Examples.mappingSchema
    (.fixed (.array (.node ⟨0, by decide⟩)) ⟨3, by decide⟩) (.prim .uint) :=
  .cons (.fixed ⟨2, by decide⟩) (.cons (.index ⟨1, by decide⟩) (Examples.deep 1))

/-- A storage path prints as the Solidity expression that selects it: `.f` for a member,
`[i]` for an array position, `[k]` for a mapping key, outermost first.  Mutants: a member
without its dot, a key as `[]`, an array position one too high, the steps in reverse. -/
theorem place_toStr : place.toStr = "[2][1].next[1].value" := by
  decide +kernel

end Solidity.MutationKillsSemRecursiveStorage

/-- info: 'Solidity.MutationKillsSemRecursiveStorage.place_toStr' depends on axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs in #print axioms Solidity.MutationKillsSemRecursiveStorage.place_toStr

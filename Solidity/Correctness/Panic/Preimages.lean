import Solidity.Correctness.Panic.Preimages.Slots

/-!
# The storage preimages of a panic-carrying run

First part: the storage operations. `Slots.lean` defines `Listed s t slots`: every word that
differs between the storages `s` and `t` has its hash inputs in `slots`. It proves this for
each operation, with the slots that the observer of that operation lists
(`Semantics/IntrinsicStorage/Preimages/Ops.lean`): `listed_write`, `listed_delete`,
`listed_word` (the write of one word), `listed_pop` and `listed_push`.

Nothing here runs a body yet, and no field of `IntrinsicSession.Laws` is served: the preimages
of a panic-carrying body and of its frames are not defined.

`Listed` is about words that change; it says nothing about a write that leaves its word as it
was. A word is a primitive or the length of a dynamic array that a path reaches; cells the
storage keeps past an array's length are included.
-/

namespace Solidity.Correctness.Panic.Preimages

/-- info: 'Solidity.Correctness.Panic.Preimages.listed_write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms listed_write

/-- info: 'Solidity.Correctness.Panic.Preimages.listed_delete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms listed_delete

/-- info: 'Solidity.Correctness.Panic.Preimages.listed_pop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms listed_pop

/-- info: 'Solidity.Correctness.Panic.Preimages.listed_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms listed_push

end Solidity.Correctness.Panic.Preimages

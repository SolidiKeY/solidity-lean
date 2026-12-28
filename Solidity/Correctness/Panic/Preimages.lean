import Solidity.Correctness.Panic.Preimages.Checks
import Solidity.Correctness.Panic.Preimages.Failure

/-!
# The storage preimages of a panic-carrying run

The preimages of one body, whether it completes or fails. No field of `IntrinsicSession.Laws`
is served yet: what remains is the same for the frames `SessionLaw.call` and `create`.

## Is a second replay needed?

Yes. Local evaluation projects (`Goals.panicRunOutcomes`), so a read or storage operation keeps
the observer of `Semantics/IntrinsicStorage/Preimages`. A run that catches its own function need
not: the current semantics reads a division by zero as a plain revert. `Checks.observer_misses`
is a body whose panic handler writes `m[1]`, where the current observer lists no slot.

* `Slots.lean`: `Listed s t slots`, every word that differs between the storages `s` and `t` has
  its hash inputs in `slots`. Each operation lists what it changes, with the slots of its
  observer (`Preimages/Ops.lean`): `listed_write`, `listed_delete`, `listed_word` (the write of
  one word), `listed_pop` and `listed_push`.
* `Good.lean`: `Good`, a completed step has the result of its observer, which lists what the step
  changed. It is proved for reads, for the operations but `delete`, and for some statements.
* `Success.lean`: `good_leaf` covers storage deletion. `good_program` lists the hash inputs
  for words that differ between the initial and final storage of a completed body.
* `Passes.lean`: `passes`, the storages a run goes through, also in a callee or handler that
  fails. It excludes the turns of a loop that never ends.
  `passes_last` includes the final storage of a completed body.
* `Failure.lean`: `listed_passes`, every storage a body passes through differs from the first one
  only in listed words, whatever the outcome.
* `Replay.lean`: `Replay.program`, the current observer with the results of the panic-carrying
  run, panics erased to reverts. Every statement reuses the current observer's step, except that
  a caught call of the contract's own function takes the panic-carrying dispatch, and a loop has
  enough turns for the run, so there is no bound; a loop that never ends has none.

## Limits

`Listed` is about words that change; it says nothing about a write that leaves its word as it
was. A word is a primitive or the length of a dynamic array that a path reaches; cells the
storage keeps past an array's length are included. The turns of a loop that never ends are not
listed.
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

/-- info: 'Solidity.Correctness.Panic.Preimages.good_storeOp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms good_storeOp

/-- info: 'Solidity.Correctness.Panic.Preimages.Checks.observer_misses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Checks.observer_misses

/-- info: 'Solidity.Correctness.Panic.Preimages.good_program' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms good_program

/-- info: 'Solidity.Correctness.Panic.Preimages.passes_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms passes_last

/-- info: 'Solidity.Correctness.Panic.Preimages.listed_passes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms listed_passes

end Solidity.Correctness.Panic.Preimages

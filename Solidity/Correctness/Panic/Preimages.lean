import Solidity.Correctness.Panic.Preimages.Checks.Frames

/-!
# The storage preimages of a panic-carrying run

The preimages of one body and of the frames `SessionLaw.call` and `SessionLaw.create`, whether
they complete or fail, for the four fields of `IntrinsicSession.Laws` that `SessionLaw.lean`
leaves unexamined. No session is defined here and no registered goal is stated.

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
  only in listed words, whether the body completes or fails.
* `Frames.lean`: `callInputs` and `createInputs`, the preimages of a frame, and those of a list of
  frames. `call_lists` and `create_lists`: a frame that succeeds commits a storage that differs
  from the first one only in listed words. `call_rollback` and `create_rollback`: a frame that
  fails, also in its settlement or return decoder, rolls the world back, and the storages its
  body passed through are still listed.
* `Checks/Frames.lean`: `write_lists` (write `m[1]`, succeed) and `panic_lists` (write it, panic),
  both for a call; there is no example of a creation.
* `Replay.lean`: `Replay.program`, the current observer with the results of the panic-carrying
  run, panics erased to reverts. Every statement reuses the current observer's step, except that
  a caught call of the contract's own function takes the panic-carrying dispatch, and a loop has
  enough turns for the run, so there is no bound; a loop that never ends has none.

## Which field uses what

* `hashed_consistent`: `preimages_prefix`, more frames extend the preimages. It remains to show
  that a larger bound extends the session's list of frames.
* `slotHashed_sub`: `slotPreimages_sub`. Nothing remains once the session's two lists are
  `slotPreimages` and `preimages`.
* `listed_resumes`: no theorem here. `slotPreimages` and `preimages` are functions of the stored
  list and the frames, so it remains to show that a listed world and its resumption have both in
  common, and the parts of the field about `sem` and `worlds`.
* `stored_hashed`: `stored_slotPreimages`. It remains to take `IntrinsicStorage.stored` of the
  resumed world as the stored list.

`good_program`, `listed_passes`, `call_lists`, `call_rollback`, `create_lists` and
`create_rollback` prove none of the four fields: they say that the lists miss no changed word.
`frame_slotPreimages` carries them from a frame to a list of frames. The frames that
`Session/Step.lean` records start after `World.resetTransient`, as these theorems expect; what
remains is the run over its `deploy` and `step`, with its list of frames. `call_lists` and
`create_lists` speak of the storage before `SessionLaw.transact` resets the transient cells of
a frame that succeeds, so the reset remains as well.

## Limits

`Listed` is about words that change; it says nothing about a write that leaves its word as it
was. A word is a primitive or the length of a dynamic array that a path reaches; cells the
storage keeps past an array's length are included. The turns of a loop that never ends are not
listed. The reset of transient cells between transactions is not counted.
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

/-- info: 'Solidity.Correctness.Panic.Preimages.call_lists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms call_lists

/-- info: 'Solidity.Correctness.Panic.Preimages.call_rollback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms call_rollback

/-- info: 'Solidity.Correctness.Panic.Preimages.create_lists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms create_lists

/-- info: 'Solidity.Correctness.Panic.Preimages.create_rollback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms create_rollback

/-- info: 'Solidity.Correctness.Panic.Preimages.Checks.write_lists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Checks.write_lists

/-- info: 'Solidity.Correctness.Panic.Preimages.Checks.panic_lists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Checks.panic_lists

end Solidity.Correctness.Panic.Preimages

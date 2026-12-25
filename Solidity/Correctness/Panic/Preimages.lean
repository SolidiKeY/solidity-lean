import Solidity.Correctness.Panic.Preimages.Checks.Frames

/-!
# The storage preimages of a panic-carrying run

For the four fields of `IntrinsicSession.Laws` that `SessionLaw.lean` leaves unexamined. No
session is defined here and no registered goal is stated.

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
  changed. It is proved for reads, for the operations, and for some statements.
* `Success.lean`: `good_program`, a completed body lists every word it changed.
* `Passes.lean`: `passes`, the storages a run goes through, also in a callee or handler that
  fails. That it holds of every storage between two writes is read off its definition;
  `passes_last` proves it of the last one.
* `Failure.lean`: `listed_passes`, each of them is listed whatever the outcome.
* `Frames.lean`: the frames, with rollback, and lists of frames.
* `Checks/Frames.lean`: `write_lists` (write `m[1]`, succeed), `panic_lists` (write it, panic).
* `Replay.lean`: `Replay.program`, the current observer with the results of the panic-carrying
  run, panics erased to reverts. Every statement reuses the current observer's step, except that
  a caught call of the contract's own function takes the panic-carrying dispatch, and a loop has
  enough turns for the run, so there is no bound; a loop that never ends has none.

## Which field uses what

* `hashed_consistent`: `preimages_prefix`. The session must show that a larger bound extends
  its list of frames.
* `slotHashed_sub`: `slotPreimages_sub`.
* `stored_hashed`: `stored_slotPreimages`, with `IntrinsicStorage.stored` of the resumed world.
* `listed_resumes`: the lists are functions of the stored list and the frames. The session must
  show that a listed world resumes with the same list of frames.

`call_lists` and `create_lists` (success), `call_rollback` and `create_rollback` (every failure,
also of the settlement or return decoder) say that no changed word is missing;
`frame_slotPreimages` carries them to a session's list.

## Limits

* `Listed` is about words that change. No theorem says that a write that keeps its word, or a
  read, is listed. A word is a primitive or the length of a dynamic array that a path reaches,
  cells past an array's length included.
* The reset of transient cells between transactions is not counted.
* The turns of a loop that never ends are not listed; such a frame has no outcome bytes.
-/

namespace Solidity.Correctness.Panic.Preimages

/-- info: 'Solidity.Correctness.Panic.Preimages.Checks.observer_misses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Checks.observer_misses

/-- info: 'Solidity.Correctness.Panic.Preimages.good_program' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms good_program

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

/-- info: 'Solidity.Correctness.Panic.Preimages.Checks.panic_lists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Checks.panic_lists

end Solidity.Correctness.Panic.Preimages

import Solidity.Correctness.Panic.Preimages.Checks

/-!
# The storage preimages of a panic-carrying run

For the four fields of `IntrinsicSession.Laws` that `SessionLaw.lean` leaves unexamined. No
session is defined here and no registered goal is stated.

## Is a second replay needed?

Yes. Local evaluation projects (`Goals.panicRunOutcomes`), so a statement without parts keeps
the observer of `Semantics/IntrinsicStorage/Preimages` (`good_leaf`). A run that catches its
own function does not: `Checks.observer_misses` is a body whose panic handler writes `m[1]`,
where the current observer lists no slot at any bound.

* `Replay.lean`: `Replay.program` is the current observer with the results of the
  panic-carrying run. Every statement reuses the current observer's step, except that a caught
  call of the contract's own function takes the panic-carrying dispatch, and a loop takes the
  turns the run takes, so there is no bound.
* `Slots.lean`: `Listed s t slots` says that every word that differs between the storages `s`
  and `t` has its hash inputs in `slots`; each storage operation lists what it changes.
* `Good.lean`, `Success.lean`: `good_program`, a completed body lists what it changed.
* `Failure.lean`: `passes`, the storages a run goes through, also in a callee or handler that
  fails; `listed_passes`, each of them is listed whatever the outcome. That `passes` holds of
  every storage between two writes is read off its definition; `passes_last` proves it of the
  last one.
* `Frames.lean`: the frames, with rollback, and lists of frames.
* `Checks.lean`: `write_lists` (write `m[1]`, then succeed), `panic_lists` (write it, then
  panic) and `observer_misses`.

## Which field uses what

`callInputs` and `createInputs` depend on the arguments of `SessionLaw.call` and `create` alone,
so the rollback of a failed frame keeps them.

* `hashed_consistent`: `preimages_prefix`. The session must show that a larger bound extends
  its list of frames.
* `slotHashed_sub`: `slotPreimages_sub`.
* `stored_hashed`: `stored_slotPreimages`. The session must put `IntrinsicStorage.stored` of
  the resumed world first.
* `listed_resumes`: `preimages` and `slotPreimages` are functions of the stored list and the
  frames, so equal worlds give equal lists. The session must show that a listed world resumes
  with the same list of frames.

That the lists are not too short is `call_lists` and `create_lists` on success, `call_rollback`
and `create_rollback` on every failure, also of the settlement or the return decoder, and
`call_passes` and `create_passes` for both. `frame_slotPreimages` carries them to a session's
list.

## Limits

* `Listed` is about words that change. A write that leaves its word as it was is listed by
  the replay, but no theorem says so.
* A word is a primitive or the length of a dynamic array that a path reaches; cells the storage
  keeps past an array's length are included. The reset of transient cells between transactions
  is not counted.
* The replay also keeps what a run only reads, but no theorem says that all reads are listed.
* On bodies without such a catch no theorem compares the replay with the current observer; it
  only shares its steps.
* The turns of a loop that never ends are not listed, also when `call_passes` or
  `call_rollback` speaks of its frame. Such a frame has no outcome bytes.
* `IntrinsicSession.Frame.inputs` gives a diverging frame no inputs; `frameInputs` keeps those
  from before the divergence.
-/

namespace Solidity.Correctness.Panic.Preimages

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

/-- info: 'Solidity.Correctness.Panic.Preimages.preimages_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms preimages_prefix

/-- info: 'Solidity.Correctness.Panic.Preimages.Checks.panic_lists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Checks.panic_lists

/-- info: 'Solidity.Correctness.Panic.Preimages.Checks.observer_misses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Checks.observer_misses

end Solidity.Correctness.Panic.Preimages

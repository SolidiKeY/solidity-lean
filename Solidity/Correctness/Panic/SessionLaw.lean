import Solidity.Correctness.Panic.SessionLaw.Creation

/-!
# The panic-carrying session law: transaction and creation frames

Frames that run their body with the panic-carrying runner `Semantics.Panic.Run.program`
and show a failed checked operation or assertion of the body as the exact bytes of
`Panic(uint256)`.
A later session replaces the law of `Goals/IntrinsicSession.lean` with this one; it does not
refine that law, which stays unchanged with its session and lifts.

* `SessionLaw/Transaction.lean`: `transact` and `call`, the counterparts of `World.transact`
  and `World.call`; `FrameHalt.bytes`; the outcome relation `Matches`; rollback and commit.
* `SessionLaw/Creation.lean`: `create`, the counterpart of `World.create`, and its outcome
  relation `MatchesCreation`, with the new address.

## The fragment

The runner covers every statement, so it refuses no body. What has no outcome bytes is the
`THalt.panic` of an entry's return decoder (`Entry.result : State → TRes`), which carries no
code. The condition is the Boolean `covered` of the result. `call_uncovered` shows that
nothing else is outside, `call_covered` that an entry whose decoder never panics is inside,
and `create_covered` that every creation is. As in the current law, exhaustion and
divergence have no outcome, and a body that leaves its contract (`Prog.callsBack true`)
reads its answers from the table `Context.ext`: how a session fills it is not determined
here.

The exact bytes are those of the body. The return decoder still runs in the current
semantics, where a failed checked operation of an expression is `THalt.revert`: such a
decoder failure is covered, and shows the empty revert, not a panic. Decoders that only read
locals do not fail this way.

A successful creation shows `success []`, as the current session and Source do; the current
law leaves these bytes open.

Neither `ContractWorld.World` nor the runner's `State` holds a nonce, so a frame commits
storage and funds only (`Commits`), and no fact about nonces is stated. The one nonce of the
session is `SessionEnv.deployNonce`, which fixes the new address through
`Fixed.createAddress` before the frame runs. Source accounts do hold nonces.

## The fields of `IntrinsicSession.Laws`

No panic-carrying session is defined yet, so none of the fields is proved for one. The
groups are read off the statements and the proofs in `Correctness/IntrinsicSession`.

* **Unchanged**: the statement names neither a frame nor `Matches`, and the proof does not
  use which interpreter ran the body. `fixed`, `precompiles`, `this`, `directed`,
  `worlds_consistent`, `final_last`, `answered`, `typed_resume`, `initial_code`,
  `worlds_code`, `starts`, `boundary_observed`, `boundary_code`, `listed_boundary`, `idle`,
  `dropped`, `credited`, `resumes`.
* **To restate**: `transacts`, with `transact`, `call`, `completed` and `Matches` for
  `World.transact`, `World.call`, `Ends` and `IntrinsicSession.Matches`, and the new premise
  `covered`; `deploys`, with `transact`, `create`, `completed` and `MatchesCreation` for
  `World.transact`, `World.create`, `Ends` and the match on `RevertMatches`, where a success
  now shows `[]` instead of some data.
* **Not examined**: `hashed_consistent`, `slotHashed_sub`, `listed_resumes`,
  `stored_hashed`. Their statements name no frame, but the preimages of an executed frame
  come from `Semantics/IntrinsicStorage/Preimages`, which replays its body with the current
  interpreter and has no panic-carrying counterpart.
-/

namespace Solidity.Correctness.Panic.SessionLaw

/-- info: 'Solidity.Correctness.Panic.SessionLaw.transact_call_outcome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms transact_call_outcome

/-- info: 'Solidity.Correctness.Panic.SessionLaw.transact_call_commits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms transact_call_commits

/--
info: 'Solidity.Correctness.Panic.SessionLaw.transact_create_outcome' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms transact_create_outcome

/--
info: 'Solidity.Correctness.Panic.SessionLaw.transact_create_commits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms transact_create_commits

/-- info: 'Solidity.Correctness.Panic.SessionLaw.transact_rollback' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms transact_rollback

/-- info: 'Solidity.Correctness.Panic.SessionLaw.call_uncovered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms call_uncovered

end Solidity.Correctness.Panic.SessionLaw

import Solidity.Correctness.Panic.SessionLaw.Transaction

/-!
# The panic-carrying session law: the transaction frame

Frames that run their body with the panic-carrying runner `Semantics.Panic.Run.program`
and show a failed checked operation or assertion of the body as the exact bytes
of `Panic(uint256)`.
A later session replaces the law of `Goals/IntrinsicSession.lean` with this one; it does not
refine that law, which stays unchanged with its session and lifts.

* `SessionLaw/Transaction.lean`: `transact` and `call`, the counterparts of `World.transact`
  and `World.call`; `FrameHalt.bytes`; the outcome relation `Matches`; rollback and commit.

## The fragment

The runner covers every statement, so it refuses no body. What has no outcome bytes is the
`THalt.panic` of an entry's return decoder (`Entry.result : State → TRes`), which carries no
code. The condition is the Boolean `covered` of the result. `call_uncovered` shows that
nothing else is outside. As in the current law, exhaustion and divergence have no outcome,
and a body that leaves its contract (`Prog.callsBack true`) reads its answers from the table
`Context.ext`: how a session fills it is not determined here.

The return decoder still runs in the current semantics, where a failed checked operation of
an expression is `THalt.revert`: such a decoder failure is covered, and shows the empty
revert, not a panic. Decoders that only read locals do not fail this way.

Neither `ContractWorld.World` nor the runner's `State` holds a nonce, so a frame commits
storage and funds only (`Commits`), and no fact about nonces is stated. The one nonce of the
session is `SessionEnv.deployNonce`, which fixes the new address through
`Fixed.createAddress` before the frame runs. Source accounts do hold nonces.
-/

namespace Solidity.Correctness.Panic.SessionLaw

/-- info: 'Solidity.Correctness.Panic.SessionLaw.transact_call_outcome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms transact_call_outcome

/-- info: 'Solidity.Correctness.Panic.SessionLaw.transact_call_commits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms transact_call_commits

end Solidity.Correctness.Panic.SessionLaw

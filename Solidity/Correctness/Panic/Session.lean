import Solidity.Correctness.Panic.Session.Current
import Solidity.Correctness.Panic.Session.Unchanged

/-!
# The panic-carrying session and its laws

The counterpart of the session of `Correctness/IntrinsicSession` in which a request whose body
runs does so through `SessionLaw.transact` and `SessionLaw.call`, and a deployment whose
constructor runs through `SessionLaw.transact` and `SessionLaw.create`. The current session, its
law and its lifts are unchanged, and nothing here is a registered goal or a lift.

* `Session/Step.lean`: the step and the deployment. `Session/Iterate.lean`: their iteration.
* `Session/Machine.lean`: the session `spec P F` and its view `view P F`.
* `Session/Current.lean`: the same iteration with the current step is the current run
  (`iterate_current`).
* `Session/Frames.lean`: the restated fields `transacts` and `deploys` (`frame_laws`).
* `Session/Unchanged.lean`: the 18 unchanged fields (`shared_laws`).
* `Session/Checks.lean`: checked sessions.

## What is left

Four fields of `Goals.IntrinsicSession.Laws` are not proved here: `hashed_consistent`,
`slotHashed_sub`, `listed_resumes` and `stored_hashed`. They speak of the preimages of a
panic-carrying run, which are the parameter `P` of the session. The session needs

* a `P : Preimages` that gives, for each frame, the slots and preimages its body hashes when
  `Panic.Run.program` runs it;
* a proof that it does. The four fields do not show this: their statements read `P` only
  through the lists built from it, so they cannot tell a wrong `P` from a right one;
* the four fields for `spec P F` and `view P F`.

Limits (H12616). With the present compilation, the overflow of a type narrower than 256 bits, a
failed enum conversion and the text of a revert still differ from the source.
-/

namespace Solidity.Correctness.Panic.Session

/-- info: 'Solidity.Correctness.Panic.Session.frame_laws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms frame_laws

/-- info: 'Solidity.Correctness.Panic.Session.shared_laws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms shared_laws

end Solidity.Correctness.Panic.Session

import Solidity.Examples.Stress.DoubleEndedQueue.Push
import Solidity.Examples.Stress.DoubleEndedQueue.Pop
import Solidity.Examples.Stress.DoubleEndedQueue.Rest
import Solidity.Examples.Stress.DoubleEndedQueue.Reverts
import Solidity.Examples.Stress.DoubleEndedQueue.Full
import Solidity.Examples.Stress.DoubleEndedQueue.Views
import Solidity.Examples.Stress.DoubleEndedQueue.Gaps
import Solidity.Examples.Stress.DoubleEndedQueue.Behaviour
import Solidity.Examples.Stress.DoubleEndedQueue.Commits
import Solidity.Examples.Stress.DoubleEndedQueue.CommitsRest

/-!
# Stress test: a double-ended queue with wrapping `int128` indices

`DoubleEndedQueue/DoubleEndedQueue.sol`, written for this test: an owned queue of
`bytes32` over a `mapping(int128 => bytes32)`, with events, custom errors, a
modifier and `unchecked` indices that may wrap.  `Contract.lean` imports it
unchanged.  `Push`, `Pop` and `Rest` prove the clauses of every function,
`Reverts` and `Full` say when a call reverts (of `at`, only on an empty queue),
`Views` what `at` and `length` return, and `Gaps` pins what the verifier could not do.
`Commits` and `CommitsRest` say when a call commits.
`Behaviour` is the contract-wide property: any sequence of committed pushes, pops,
`clear`s and ownership transfers does to the queue what it does to a list.

The events are not verified: the model keeps no log (`docs/semantic-gaps.md`).
-/
namespace Solidity.Examples.Stress.DoubleEndedQueue
open scoped Scoped

/-- **Every function of `DoubleEndedQueue.sol` meets its clauses.** -/
theorem meets_clauses :
    (⊢ spec!{ constructor }) ∧ (⊢ spec!{ transferOwnership }) ∧ (⊢ spec!{ pushBack }) ∧
    (⊢ spec!{ pushFront }) ∧ (⊢ spec!{ popBack }) ∧ (⊢ spec!{ popFront }) ∧ (⊢ spec!{ clear }) ∧
    (⊢ spec!{ front }) ∧ (⊢ spec!{ back }) ∧ (⊢ spec!{ «at» }) ∧ (⊢ spec!{ length }) ∧
    (⊢ spec!{ empty }) :=
  ⟨spec_constructor, spec_transferOwnership, spec_pushBack, spec_pushFront, spec_popBack,
    spec_popFront, spec_clear, spec_front, spec_back, spec_at, spec_length, spec_empty⟩

/-- info: 'Solidity.Examples.Stress.DoubleEndedQueue.meets_clauses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms meets_clauses
/-- info: 'Solidity.Examples.Stress.DoubleEndedQueue.pushBack_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pushBack_full
/-- info: 'Solidity.Examples.Stress.DoubleEndedQueue.at_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms at_exact

end Solidity.Examples.Stress.DoubleEndedQueue

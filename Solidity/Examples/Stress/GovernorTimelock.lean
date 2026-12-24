import Solidity.Frontend.Testing
import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.SurfaceSpec
import Solidity.Calculus.Closers

/-!
# Stress test: a token governor with a timelock

`GovernorTimelock.sol` (179 lines, written for this test) proposes, votes,
queues, executes and cancels, with a quorum, a timelock, custom errors,
events, two modifiers, a reentrancy guard and an `unchecked` block.

Both sources come in through `solc_import`, not `contract!`: the contract is
then Solidity that solc has type checked, and the import gives one row per
function, so what it refuses is a value.  It takes eight of the eleven
functions as written and refuses `propose`, `castVote` and `execute`
(`refused`).

`GovernorTimelockPort.sol` is the source with these functions rewritten until
the import takes them, and with specifications (`@custom:key`):

* the two calls of `token.getPastVotes` go through an internal `_pastVotes`,
  which calls it under `try` and reverts in the `catch`;
* `unchecked { id = ++proposalCount; }` is two statements;
* `keccak256(data)` is read into a local before the storage pointer is taken;
* `ProposalCreated` is emitted with an empty `data` and `description`, which
  no specification can see: the model has no logs;
* `execute` calls the target with **no data** instead of `data`.  This changes
  the contract: it can pay the target but call none of its functions.

Every other statement is the source's.  Proved here, by `sol_auto` alone, are
the specifications of `constructor`, `setGuardian`, `setVotingSettings` and
`setTimelockDelay`.  Those of `state`, `propose`, `castVote`, `queue`,
`execute` and `cancel` are stated and **not proved** in this module:
`sol_auto` stops on each, for the reasons reduced in
`GovernorTimelock/Blockers.lean`.  So is the property of the whole contract,
that a proposal executes at most once and only after it succeeded and waited:
nothing here proves it.  Each specification is a box, so it says what holds
where the call returns; "reverts unless `c`" is the clause `c` of the state
before the call.
-/

solc_import "GovernorTimelock/GovernorTimelock.ast.json" hash 0x65d745bef7017c2f
  as Solidity.Examples.Stress.GovernorTimelock.Source.GovernorTimelock testing
solc_import "GovernorTimelock/GovernorTimelockPort.ast.json" hash 0xfac4c88968835897
  as Solidity.Examples.Stress.GovernorTimelock.GovernorTimelock testing

namespace Solidity.Examples.Stress.GovernorTimelock
open scoped Scoped

/-- What the import refuses of the source, and why. -/
def refused : List (String × String) := [
  ("propose", "GovernorTimelock.sol:104: p.voteStart: a write through calldata or a memory binding of it: solc refuses the first and copies calldata to memory for the second, where the model would share the object"),
  ("castVote", "GovernorTimelock.sol:119: member access .getPastVotes on a non-struct"),
  ("execute", "GovernorTimelock.sol:147: solidity.lowLevelCall: Arbitrary selector dispatch and byte-oriented external world effects exceed the recognized empty-data payment form.")]

#guard Source.GovernorTimelock.report.length == 11
#guard (Source.GovernorTimelock.report.filter fun r => match r.status with
  | .elaborated => false | _ => true).map (fun r => (r.name, r.reason)) == refused
#guard GovernorTimelock.report.length == 12
#guard GovernorTimelock.report.all fun r => match r.status with | .elaborated => true | _ => false

local instance : InContract := ⟨GovernorTimelock⟩

/-! ## Proved -/

/-- The constructor stores its arguments, checks the settings and leaves no proposal. -/
theorem constructor_spec : ⊢ spec!{ constructor } := by sol_auto

/-- Only the contract itself changes the guardian, and nothing else changes. -/
theorem setGuardian_spec : ⊢ spec!{ setGuardian } := by sol_auto

/-- Only the contract itself changes the voting settings, to a nonzero period and quorum. -/
theorem setVotingSettings_spec : ⊢ spec!{ setVotingSettings } := by sol_auto

/-- Only the contract itself changes the delay, to one between a day and thirty days. -/
theorem setTimelockDelay_spec : ⊢ spec!{ setTimelockDelay } := by sol_auto

/-! ## Stated, not proved here -/

/-- `state` returns the stage of a proposal that exists; not proved here. -/
def state_obligation : Fml GovernorTimelock [] := spec!{ state }

/-- `propose` opens a new proposal and keeps the others' start and execution; not proved here. -/
def propose_obligation : Fml GovernorTimelock [] := spec!{ propose }

/-- `castVote` adds an account's weight once, while voting is open; not proved here. -/
def castVote_obligation : Fml GovernorTimelock [] := spec!{ castVote }

/-- `queue` starts the delay of a proposal that succeeded; not proved here. -/
def queue_obligation : Fml GovernorTimelock [] := spec!{ queue }

/-- `execute` runs a queued proposal once, after its delay; not proved here. -/
def execute_obligation : Fml GovernorTimelock [] := spec!{ execute }

/-- `cancel` is the guardian's or the proposer's, before execution; not proved here. -/
def cancel_obligation : Fml GovernorTimelock [] := spec!{ cancel }

/-- info: 'Solidity.Examples.Stress.GovernorTimelock.constructor_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms constructor_spec
/-- info: 'Solidity.Examples.Stress.GovernorTimelock.setGuardian_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms setGuardian_spec
/-- info: 'Solidity.Examples.Stress.GovernorTimelock.setVotingSettings_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms setVotingSettings_spec
/-- info: 'Solidity.Examples.Stress.GovernorTimelock.setTimelockDelay_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms setTimelockDelay_spec

end Solidity.Examples.Stress.GovernorTimelock

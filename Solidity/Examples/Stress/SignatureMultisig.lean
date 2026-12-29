import Solidity.Examples.Stress.SignatureMultisig.Refusals
import Solidity.Examples.Stress.SignatureMultisig.RemoveOwner
import Solidity.Examples.Stress.SignatureMultisig.RemoveOwnerCount

/-!
# Stress test: a k-of-n signature multisig

`SignatureMultisig/SignatureMultisig.sol` was written for this test. It comes in by `solc_import`:
the importer reads a real `.sol` file, type-checked by solc, with its `@custom:key` clauses, and
pins what it refuses function by function; `sol{ … }` would need the contract rewritten first.

The importer admits five of the ten functions of the unchanged contract. Four of them satisfy their
whole specification below by the standard automation. For `removeOwner` the guards, the removed
owner and the frame are proved clause by clause; `threshold <= ownerCount` needs the `uint` ranges as premises, and of
`ownerCount == \old(ownerCount) - 1` only `<` is proved: no closer reads the unchecked decrement
(`Decrement`). The other five functions are refused, each reason reproduced in `Refusals.sol`.
`SignatureMultisigPort` is the variant with those lines changed; it admits all but the constructor.

A specification has no word for a hash or a signer (`HashSpec`, `SignerSpec`), so "executes only with
`threshold` distinct owners' signatures" is no formula of the calculus. It is a statement on typed
runs, which this module does not prove.
-/

namespace Solidity.SignatureMultisig
open scoped Solidity.Scoped

/-! ## The admitted functions -/

section Functions
local instance : InContract := ⟨SignatureMultisig⟩

/-- `receive()` changes no state variable. -/
theorem receive_spec : ⊨ᶠ spec!{ receive } := by sol_spec

/-- `cancelNonce()` returns only when the wallet calls itself; `nonce` is one more and nothing
else changes. -/
theorem cancelNonce_spec : ⊨ᶠ spec!{ cancelNonce } := by sol_spec

/-- `addOwner(owner)` returns only for the wallet and a new non-zero owner, and adds just that owner. -/
theorem addOwner_spec : ⊨ᶠ spec!{ addOwner } := by sol_spec

/-- `changeThreshold(required)` returns only for the wallet and `0 < required <= ownerCount`, and sets
only `threshold`. -/
theorem changeThreshold_spec : ⊨ᶠ spec!{ changeThreshold } := by sol_spec

/-- `cancelNonce()` returns when the wallet calls itself and `nonce` can still grow. -/
theorem cancelNonce_returns : ⊨ᶠ dl!{
    msg.sender = this ∧
    nonce < 115792089237316195423570985008687907853269984665640564039457584007913129639935 →
    ⟨ cancelNonce(); ⟩ true } := by sol_symex <;> sol_close

/-- `addOwner(owner)` returns for the wallet and a new non-zero owner. -/
theorem addOwner_returns : ⊨ᶠ dl!{ msg.sender = this ∧ ¬ owner = 0 ∧ isOwner[owner] = false →
    ⟨ addOwner(owner); ⟩ true } := by sol_symex <;> sol_close

/-- `changeThreshold(required)` returns for the wallet and `0 < required <= ownerCount`. -/
theorem changeThreshold_returns : ⊨ᶠ dl!{ msg.sender = this ∧ 0 < required ∧ required <= ownerCount →
    ⟨ changeThreshold(required); ⟩ true } := by sol_symex <;> sol_close

/-- `addOwner(owner)` may leave `ownerCount == 0`: `++ownerCount` is unchecked, so in a typed state
with the largest count it wraps. Hence the premise on `\old(ownerCount)` in its specification. -/
theorem addOwner_wraps : ¬ (⊨ᶠ dl!{ [ addOwner(owner); ] 0 < ownerCount }) := by sol_refute

end Functions

/-- info: 'Solidity.SignatureMultisig.receive_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms receive_spec

/-- info: 'Solidity.SignatureMultisig.cancelNonce_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cancelNonce_spec

/-- info: 'Solidity.SignatureMultisig.addOwner_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms addOwner_spec

/-- info: 'Solidity.SignatureMultisig.changeThreshold_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms changeThreshold_spec

/-- info: 'Solidity.SignatureMultisig.cancelNonce_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cancelNonce_returns

/-- info: 'Solidity.SignatureMultisig.addOwner_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms addOwner_returns

/-- info: 'Solidity.SignatureMultisig.changeThreshold_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms changeThreshold_returns

/-- info: 'Solidity.SignatureMultisig.addOwner_wraps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms addOwner_wraps

/-- info: 'Solidity.SignatureMultisig.RemoveOwner.owner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RemoveOwner.owner

/-- info: 'Solidity.SignatureMultisig.RemoveOwner.frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RemoveOwner.frame

/-- info: 'Solidity.SignatureMultisig.RemoveOwnerCount.threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RemoveOwnerCount.threshold

/-- info: 'Solidity.SignatureMultisig.RemoveOwnerCount.count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RemoveOwnerCount.count

/-- info: 'Solidity.SignatureMultisig.RemoveOwner.returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RemoveOwner.returns

end Solidity.SignatureMultisig

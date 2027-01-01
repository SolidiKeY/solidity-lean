import Solidity.Examples.Stress.SignatureMultisig.Port

/-!
# `removeOwner` of the signature multisig

The clauses are proved one by one: `sol_spec` on the whole `⊨ᶠ spec!{ removeOwner }` ran out of
heartbeats when tried, which no check here records.  The ones on `ownerCount` are in `RemoveOwnerCount.lean`.
-/

namespace Solidity.SignatureMultisig.RemoveOwner
open scoped Solidity.Scoped
local instance : InContract := ⟨SignatureMultisig⟩

/-- `removeOwner(owner)` returns only for the wallet and an owner, and removes just that owner. -/
theorem owner : ⊨ᶠ dl!{ { old := storage } [ removeOwner(owner); ]
    (msg.sender = this ∧ find(old, isOwner[owner]) = true ∧ ¬ isOwner[owner] = true ∧
      (∀ uint k; ¬ k = owner → find(storage, isOwner[k]) = find(old, isOwner[k]))) } := by sol_spec

/-- `removeOwner(owner)` keeps `threshold`, `nonce` and `locked`. -/
theorem frame : ⊨ᶠ dl!{ { old := storage } [ removeOwner(owner); ]
    (threshold = find(old, threshold) ∧ nonce = find(old, nonce) ∧ locked = find(old, locked)) } := by sol_spec

/-- `removeOwner(owner)` returns for the wallet, an owner and `threshold < ownerCount`. -/
theorem returns : ⊨ᶠ dl!{ msg.sender = this ∧ isOwner[owner] = true ∧ threshold < ownerCount →
    ⟨ removeOwner(owner); ⟩ true } := by sol_symex <;> sol_close

end Solidity.SignatureMultisig.RemoveOwner

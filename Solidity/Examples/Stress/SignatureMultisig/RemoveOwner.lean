import Solidity.Examples.Stress.SignatureMultisig.Port

/-!
# `removeOwner` of the signature multisig

`⊨ᶠ spec!{ removeOwner }` runs out of heartbeats, so its clauses are proved one by one;
the ones on `ownerCount` are in `RemoveOwnerCount.lean`.
-/

namespace Solidity.SignatureMultisig.RemoveOwner
open scoped Solidity.Scoped
local instance : InContract := ⟨SignatureMultisig⟩

/-- `removeOwner(owner)` returns only for the wallet and an owner, and removes just that owner. -/
theorem owner : ⊨ᶠ dl!{ { old := storage } [ removeOwner(owner); ]
    (msg.sender = this ∧ find(old, isOwner[owner]) = true ∧ ¬ isOwner[owner] = true ∧
      (∀ uint k; ¬ k = owner → find(storage, isOwner[k]) = find(old, isOwner[k]))) } := by sol_spec

/-- `removeOwner(owner)` keeps the other state variables. -/
theorem frame : ⊨ᶠ dl!{ { old := storage } [ removeOwner(owner); ]
    (threshold = find(old, threshold) ∧ nonce = find(old, nonce) ∧ locked = find(old, locked)) } := by sol_spec

/-- `removeOwner(owner)` returns for the wallet, an owner and `threshold < ownerCount`. -/
theorem returns : ⊨ᶠ dl!{ msg.sender = this ∧ isOwner[owner] = true ∧ threshold < ownerCount →
    ⟨ removeOwner(owner); ⟩ true } := by sol_symex <;> sol_close

end Solidity.SignatureMultisig.RemoveOwner

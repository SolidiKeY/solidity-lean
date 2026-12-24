import Solidity.Examples.Stress.TokenStream.Leaf
import Solidity.Examples.Stress.TokenStream.Contract

/-!
# Token stream: constructor, owner functions, `setRecipient`

Every statement holds in every typed state and transaction. A box `[ … ]` says what holds if the call
returns, `false` after a box that it never does, a diamond `⟨ … ⟩` that it returns.
-/

namespace Solidity.Examples.Stress.TokenStream.Admin
local instance : InContract := ⟨Tried.TokenStream⟩
open scoped Scoped
set_option Elab.async false

/-- `constructor(t)`: the deployer owns the contract and stream identifiers start at 1. -/
theorem constructor_effect :
    ⊢ dl!{ [ constructor(t); ] (owner == msg.sender ∧ nextStreamId == 1) } := by sol_prove

/-- `transferOwnership(n)` by another account reverts. -/
theorem transferOwnership_only_owner :
    ⊢ dl!{ msg.sender != owner → [ transferOwnership(n); ] false } := by sol_prove

/-- `transferOwnership(n)` returns only for `n != 0`, and then `n` owns the contract. -/
theorem transferOwnership_effect :
    ⊢ dl!{ [ transferOwnership(n); ] (owner == n ∧ n != 0) } := by sol_prove

/-- `transferOwnership(n)` by the owner, `n != 0`, returns. -/
theorem transferOwnership_returns :
    ⊢ dl!{ msg.sender == owner ∧ n != 0 → ⟨ transferOwnership(n); ⟩ owner == n } := by sol_prove

/-- `transferOwnership(n)` keeps the accounting of every stream `j`. -/
theorem transferOwnership_keeps :
    ⊢ dl!{ w == _streams[j].withdrawn ∧ d == _streams[j].deposit ∧ r == _streams[j].refunded →
      [ transferOwnership(n); ]
      (_streams[j].withdrawn == w ∧ _streams[j].deposit == d ∧ _streams[j].refunded == r) } := by
  sol_prove

/-- `setPaused(b)` by another account reverts. -/
theorem setPaused_only_owner :
    ⊢ dl!{ msg.sender != owner → [ setPaused(b == 1); ] false } := by sol_prove

/-- `setPaused(b)` sets the flag to its argument. -/
theorem setPaused_effect :
    ⊢ dl!{ [ setPaused(b == 1); ] (paused == true ↔ b == 1) } := by sol_prove

/-- `setPaused(true)` by the owner returns. -/
theorem setPaused_returns :
    ⊢ dl!{ msg.sender == owner → ⟨ setPaused(true); ⟩ paused == true } := by sol_prove

/-- `setPaused(b)` keeps the owner and the accounting of every stream `j`. -/
theorem setPaused_keeps :
    ⊢ dl!{ o == owner ∧ w == _streams[j].withdrawn ∧ d == _streams[j].deposit ∧
        r == _streams[j].refunded →
      [ setPaused(b == 1); ] (owner == o ∧ _streams[j].withdrawn == w ∧ _streams[j].deposit == d ∧
        _streams[j].refunded == r) } := by sol_prove

/-- `setRecipient(id, n)` of a stream that does not exist reverts. -/
theorem setRecipient_unknown :
    ⊢ dl!{ _streams[id].sender == 0 → [ setRecipient(id, n); ] false } := by sol_prove

/-- `setRecipient(id, n)` by any account but the recipient reverts. -/
theorem setRecipient_only_recipient :
    ⊢ dl!{ msg.sender != _streams[id].recipient → [ setRecipient(id, n); ] false } := by sol_prove

/-- `setRecipient(id, n)` returns only for `n != 0`, and then `n` is the recipient. -/
stream_theorem setRecipient_effect :
    ⊢ dl!{ [ setRecipient(id, n); ] (_streams[id].recipient == n ∧ n != 0) }

/-- `setRecipient(id, n)` keeps the accounting of every stream `j`. -/
theorem setRecipient_keeps :
    ⊢ dl!{ w == _streams[j].withdrawn ∧ d == _streams[j].deposit ∧ r == _streams[j].refunded →
      [ setRecipient(id, n); ]
      (_streams[j].withdrawn == w ∧ _streams[j].deposit == d ∧ _streams[j].refunded == r) } := by
  sol_prove

end Solidity.Examples.Stress.TokenStream.Admin

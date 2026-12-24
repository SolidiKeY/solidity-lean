import Solidity.Examples.Stress.TokenStream.Leaf
import Solidity.Examples.Stress.TokenStream.Contract

/-!
# Token stream: constructor, owner functions, `setRecipient`, `createStream`

A box `[ … ]` says what holds if the call returns, `false` after it that it never does, a diamond
`⟨ … ⟩` that it returns.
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

/-- `transferOwnership(n)` returns only for `n != 0`; then `n` owns the contract and the accounting of
every stream `j` is kept. -/
theorem transferOwnership_effect :
    ⊢ dl!{ w == _streams[j].withdrawn ∧ d == _streams[j].deposit ∧ r == _streams[j].refunded →
      [ transferOwnership(n); ] (owner == n ∧ n != 0 ∧
        _streams[j].withdrawn == w ∧ _streams[j].deposit == d ∧ _streams[j].refunded == r) } := by
  sol_prove

/-- `transferOwnership(n)` by the owner, `n != 0`, returns. -/
theorem transferOwnership_returns :
    ⊢ dl!{ msg.sender == owner ∧ n != 0 → ⟨ transferOwnership(n); ⟩ owner == n } := by sol_prove

/-- `setPaused(b)` by another account reverts. -/
theorem setPaused_only_owner :
    ⊢ dl!{ msg.sender != owner → [ setPaused(b == 1); ] false } := by sol_prove

/-- `setPaused(b)` sets the flag to `b`; the owner and the accounting of every stream `j` are kept. -/
theorem setPaused_effect :
    ⊢ dl!{ o == owner ∧ w == _streams[j].withdrawn ∧ d == _streams[j].deposit ∧
        r == _streams[j].refunded → [ setPaused(b == 1); ] ((paused == true ↔ b == 1) ∧ owner == o ∧
        _streams[j].withdrawn == w ∧ _streams[j].deposit == d ∧ _streams[j].refunded == r) } := by
  sol_prove

/-- `setPaused(true)` by the owner returns. -/
theorem setPaused_returns :
    ⊢ dl!{ msg.sender == owner → ⟨ setPaused(true); ⟩ paused == true } := by sol_prove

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

/-- `createStream(…)` while creation is paused reverts. -/
theorem createStream_paused :
    ⊢ dl!{ paused == true → [ createStream(to_, d, start, stop); ] false } := by sol_prove

/-- `createStream(…)` returns only for a deposit that is not 0, a recipient that is not 0 and a start
before the stop and not in the past. -/
stream_theorem createStream_valid : ⊢ dl!{ [ createStream(to_, d, start, stop); ]
    (d != 0 ∧ to_ != 0 ∧ start < stop ∧ ¬ start < block.timestamp) }

/-- `createStream(…)` stores a live stream at the next identifier: nothing withdrawn or refunded. -/
stream_theorem createStream_effect :
    ⊢ dl!{ id == nextStreamId → [ createStream(to_, d, start, stop); ]
      (_streams[id].sender == msg.sender ∧ _streams[id].recipient == to_ ∧
        _streams[id].deposit == d ∧ _streams[id].startTime == start ∧ _streams[id].stopTime == stop ∧
        _streams[id].withdrawn == 0 ∧ _streams[id].refunded == 0 ∧ _streams[id].canceled == false ∧
        nextStreamId == id + 1) }

/-- `createStream(…)` keeps the accounting of every other stream `j`. -/
theorem createStream_keeps :
    ⊢ dl!{ j != nextStreamId ∧ w == _streams[j].withdrawn ∧ dep == _streams[j].deposit ∧
        r == _streams[j].refunded → [ createStream(to_, d, start, stop); ]
      (_streams[j].withdrawn == w ∧ _streams[j].deposit == dep ∧ _streams[j].refunded == r) } := by
  sol_prove

end Solidity.Examples.Stress.TokenStream.Admin

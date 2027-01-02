import Solidity.Examples.Stress.HashedTimelock
import Solidity.Examples.Stress.HashedTimelock.GrownCall

/-!
# `claim`, its hash call read by a contract

`hashOf(preimage)` inlines a long encoding (`Blockers.lean`). `sol_call` reads the call by the contract `true`:
any result, no storage written. So these theorems hold whatever the hash is,
and **do not say that the preimage matched**: no clause can name the hash of a
word, and `claim_spec` says only that the preimage given is the one recorded.
Only the concrete runs of `SettledRuns.lean` test the match. Not proved either:
that the recipient's ledger entry moves (`Pay` in `Blockers.lean`).
-/

namespace Solidity.Examples.Stress.HashedTimelock.Claim

local instance : InContract := ⟨HashedTimelock⟩
open scoped Scoped

/-- **`claim`**: an open swap becomes `Claimed`, for its recipient, before the
deadline; the preimage is recorded, the two totals go down, and every other
swap keeps its status. -/
theorem claim_spec : ⊨ᶠ spec!{ claim } := by
  sol_call 51 2 .tt
  case hc => exact fun _ _ _ => trivial
  case post => sol_prove

/-- The claimed swap. This and `claim_frame` are clauses of `claim_spec`, in the
form `box_run` of `Runs.lean` reads (`b` is not used). -/
theorem claim_step : ⊨ᶠ dl!{ ∀ uint id; ∀ uint p; ∀ bool b; { old := storage } [ claim(id, p); ]
    (find(old, swaps[id].status) = 1 ∧ find(storage, swaps[id].status) = 2 ∧
      msg.sender = find(old, swaps[id].recipient) ∧
      ¬ block.timestamp >= find(old, swaps[id].deadline)) } := by
  sol_call 51 2 .tt
  case hc => exact fun _ _ _ => trivial
  case post => sol_prove

/-- Every other swap keeps its status. -/
theorem claim_frame : ⊨ᶠ dl!{ ∀ uint id; ∀ uint p; ∀ bool b; { old := storage } [ claim(id, p); ]
    (∀ uint k; (¬ k = id → find(storage, swaps[k].status) = find(old, swaps[k].status))) } := by
  sol_call 51 2 .tt
  case hc => exact fun _ _ _ => trivial
  case post => sol_prove

/-- No swap's sender, recipient or deadline changes. -/
theorem claim_terms : ⊨ᶠ dl!{ ∀ uint id; ∀ uint p; ∀ bool b; { old := storage } [ claim(id, p); ]
    (∀ uint k; (find(storage, swaps[k].sender) = find(old, swaps[k].sender) ∧
      find(storage, swaps[k].recipient) = find(old, swaps[k].recipient) ∧
      find(storage, swaps[k].deadline) = find(old, swaps[k].deadline))) } := by
  sol_call 51 2 .tt
  case hc => exact fun _ _ _ => trivial
  case post => sol_prove

/-- info: 'Solidity.Examples.Stress.HashedTimelock.Claim.claim_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms claim_spec

end Solidity.Examples.Stress.HashedTimelock.Claim

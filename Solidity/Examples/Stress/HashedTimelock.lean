import Solidity.Calculus.Closers
import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.SurfaceSpec
import Solidity.Frontend.Testing

/-!
# Stress test: a hashed timelock

`HashedTimelock/HashedTimelock.sol` is an atomic-swap escrow, written for this
test: `open` locks ether under a hash and a deadline, `claim` pays the
recipient who shows the preimage before the deadline, `refund` pays the sender
back after it. It has events, custom errors, modifiers, a guardian, `unchecked`
arithmetic, a struct in a mapping and a low-level call. It comes in by
`solc_import`, not `contract!`: solc has type-checked the file as written, and
the model reads its AST.

Per function, against the clauses in the source:

* proved: the constructor, `refund`, `setPaused`, `setGuardian`,
  `isRefundable`. The source has no clause for `refund`'s payment and none is
  proved here; `Pay` in `HashedTimelock/Blockers.lean` shows `sol_prove` leaving
  such a clause on a small contract;
* `claim`, in `HashedTimelock/Claim.lean` through a call rule of its own
  (`GrownCall.lean`): its clauses. They say neither that the preimage matched
  nor that the payment arrived;
* not proved: `open` (`HashedTimelock/AnyId.lean` proves clauses of
  a changed contract) and `getSwap`, whose `spec!` is refused;
* without clauses, `@custom:key skip`: `hashOf`, since no clause can name its
  hash, and the private `_release`, left to its two callers.

Runs are deterministic: the payee of `_release` does not call back in. No clause
here is shown under callbacks.

Part of the contract-wide property is in `HashedTimelock/Settled.lean`, over sequences of
`claim`, `refund`, `setPaused` and `setGuardian`: a swap is settled at most once
and by the right party. The constructor, `open` and the views are not steps there.
`HashedTimelock/Blockers.lean` pins refusals of the frontend and clauses the
closers leave on small contracts, and says which remarks it does not check.
-/

solc_import "HashedTimelock/HashedTimelock.ast.json" hash 0xf97ad535d94f3a41
  as Solidity.Examples.Stress.HashedTimelock.HashedTimelock testing

namespace Solidity.Examples.Stress.HashedTimelock

local instance : InContract := ⟨HashedTimelock⟩
open scoped Scoped

/-! ## The functions -/

theorem constructor_spec : ⊢ spec!{ constructor } := by sol_prove

theorem setPaused_spec : ⊢ spec!{ setPaused } := by sol_prove

theorem setGuardian_spec : ⊢ spec!{ setGuardian } := by sol_prove

theorem isRefundable_spec : ⊢ spec!{ isRefundable } := by sol_prove

/-- **`refund`**: an open swap becomes `Refunded`, for its sender, not before the
deadline; the two totals go down, and every other swap keeps its status. -/
theorem refund_spec : ⊢ spec!{ refund } := by sol_prove

/-- info: 'Solidity.Examples.Stress.HashedTimelock.refund_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms refund_spec
/-- info: 'Solidity.Examples.Stress.HashedTimelock.isRefundable_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms isRefundable_spec

end Solidity.Examples.Stress.HashedTimelock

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

* proved: the constructor, `refund` but for its payment, `setPaused`,
  `setGuardian`, `isRefundable`;
* `claim`: not by `sol_prove`, which runs out of heartbeats in its hash;
* not proved: `open` (`HashedTimelock/AnyId.lean` proves a changed contract),
  `getSwap` and `hashOf`, the two that carry `@custom:key skip`.

`HashedTimelock/Blockers.lean` pins what the frontend refuses and the closers
leave, each on the smallest contract that shows it.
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

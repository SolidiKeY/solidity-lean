import Solidity.Frontend.Testing
import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.SurfaceSpec
import Solidity.Calculus.Closers

/-!
# Subscriptions: recurring payments, imported from solc

A subscriber approves a plan with `subscribe`; anyone may then call `charge` once per period.
The source is `Subscriptions/Subscriptions.sol`, written for this test. It comes in as solc's
JSON AST (`solc_import`) and not as `sol{}`, because the claim is about a file that solc
compiles: solc resolves the constants, the modifiers and the interface before Lean reads it.

**One change to the source.** `_charge` was first written with
`if (!token.transferFrom(...)) revert TransferFailed();`. That form is refused
(`Subscriptions/Refusals.lean`), so the calls go through a helper `_pull` that writes
`try token.transferFrom(...) returns (bool ok) { ... }`. It differs in the revert data when the
token itself fails.

The `@custom:key` clauses of the source are the specifications: what a call changes, what it
keeps, and which guards held if it returned. This file proves those of the constructor and of
every function but `subscribe`, `createPlan` (`Subscriptions/Parts.lean`), `charge`
(`Subscriptions/Charge.lean`) and `chargeMany`, which has no proof
(`Subscriptions/Refusals.lean`). The other files of `Subscriptions/` build on these; each header
says what it proves.

**The reading.** `⊢` is about the deterministic run, where the token answers but does not call
back. It says what holds if a call returns, not that it does, so "reverts when" is a guard that
held on return. Events are not modelled, and no clause says that `charge` pays: no specification
can (`payment_unseen`, `Subscriptions/Refusals.lean`).
-/

solc_import "Subscriptions/Subscriptions.ast.json" hash 0xe3ed7a2d7b7dfaf2
  as Solidity.Examples.Stress.Subscriptions.Subscriptions testing

namespace Solidity.Examples.Stress.Subscriptions
open scoped Scoped
local instance : InContract := ⟨Subscriptions⟩

/-- The import accepts the constructor and every function, the private ones included. -/
example : Subscriptions.report.all (·.status == .elaborated) = true ∧
    Subscriptions.report.length = 17 := by decide +kernel

theorem constructor_spec : ⊢ spec!{ constructor } := by sol_prove
theorem setPrice_spec : ⊢ spec!{ setPrice } := by sol_prove
theorem closePlan_spec : ⊢ spec!{ closePlan } := by sol_prove
theorem cancel_spec : ⊢ spec!{ cancel } := by sol_prove
theorem cancelFor_spec : ⊢ spec!{ cancelFor } := by sol_prove
theorem isDue_spec : ⊢ spec!{ isDue } := by sol_prove
theorem setFee_spec : ⊢ spec!{ setFee } := by sol_prove
theorem setPaused_spec : ⊢ spec!{ setPaused } := by sol_prove
theorem transferOwnership_spec : ⊢ spec!{ transferOwnership } := by sol_prove
theorem acceptOwnership_spec : ⊢ spec!{ acceptOwnership } := by sol_prove

/-- The constructor refuses a zero token. The clause `token_ != 0 && feeRecipient_ != 0` does not
close (`Refusals.lean`), so the two halves are stated from the argument. -/
theorem constructor_token : ⊢ dl!{ ∀ uint t; ∀ uint f; ∀ uint b;
    (t == 0 → [ constructor(t, f, b); ] false) } := by sol_prove
/-- The constructor refuses a zero fee recipient. -/
theorem constructor_recipient : ⊢ dl!{ ∀ uint t; ∀ uint f; ∀ uint b;
    (f == 0 → t != 0 → [ constructor(t, f, b); ] false) } := by sol_prove

/-- info: 'Solidity.Examples.Stress.Subscriptions.cancelFor_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cancelFor_spec

end Solidity.Examples.Stress.Subscriptions

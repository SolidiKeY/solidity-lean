import Solidity.Examples.Stress.HookedToken.Model
import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.DecideComplete
import Solidity.Calculus.Closers

/-!
# HookedToken: the clauses proved of the constructor, `mint`, `burn` and `operatorBurn`

Of `HookedTokenModel.sol`. `⊢` reads an external call as one that leaves this contract's storage
alone; with a re-entrant hook these clauses can fail (`hook_reentered`, `Stress/HookedToken.lean`).
Every obligation is a box, so a call that reverts satisfies it.
-/

namespace Solidity.Examples.Stress.HookedToken.SupplyClauses
open scoped Solidity.Scoped
/-- `constructor(registry_)`: owner, registry and a zero supply. -/
theorem deploy : ⊢ spec[Src.HookedTokenModel]{ constructor } := by sol_prove
/-- `mint(to, amount)`: only the owner, not to zero, supply up by `amount`;
owner and other balances kept. Not here: the credit of `to`. -/
theorem mint : ⊢ spec[Src.HookedTokenModel]{ mint } := by sol_prove
/-- `burn(amount)`: owner and other balances kept. Not here: the debit and the supply. -/
theorem burn : ⊢ spec[Src.HookedTokenModel]{ burn } := by sol_prove
/-- `operatorBurn(from, amount)`: owner and other balances kept. Not here: also the
operator check. -/
theorem operatorBurn : ⊢ spec[Src.HookedTokenModel]{ operatorBurn } := by sol_prove
/-- info: 'Solidity.Examples.Stress.HookedToken.SupplyClauses.operatorBurn' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms operatorBurn
end Solidity.Examples.Stress.HookedToken.SupplyClauses

import Solidity.Examples.Stress.HookedToken.Model
import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.DecideComplete
import Solidity.Calculus.Closers

/-!
# HookedToken: the clauses proved of `send` and `transfer`

Of `HookedTokenModel.sol`, read as in `SupplyClauses.lean`. The two exact balance changes, the zero
checks and `transfer`'s result are not here: `sol_prove` closes none of those within a minute.
-/

namespace Solidity.Examples.Stress.HookedToken.MoveClauses
open scoped Solidity.Scoped
/-- `send(to, amount)`: supply, owner and the balances of third accounts kept. -/
theorem send : ⊢ spec[Src.HookedTokenModel]{ send } := by sol_prove
/-- `transfer(to, amount)`: the same. -/
theorem transfer : ⊢ spec[Src.HookedTokenModel]{ transfer } := by sol_prove
/-- info: 'Solidity.Examples.Stress.HookedToken.MoveClauses.transfer' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms transfer
end Solidity.Examples.Stress.HookedToken.MoveClauses

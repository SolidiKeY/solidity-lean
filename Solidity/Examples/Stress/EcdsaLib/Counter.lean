import Solidity.Examples.Stress.EcdsaLib

/-!
# EcdsaLib: the counter clause that `_accept`'s specification leaves out

With `accepted == \old(accepted) + 1` in the specification of `_accept`, `sol_prove` and `sol_auto`
time out. `Refused.countAccepted` has the same body and only that clause, and `sol_auto` closes it,
in most of a minute: the clause holds, and what costs is its combination with the other clauses.
-/
namespace Solidity.Examples.Stress.EcdsaLib
open scoped Scoped
local instance : InContract := ⟨Refused⟩
theorem countAccepted_spec : ⊢ spec!{ countAccepted } := by sol_auto
end Solidity.Examples.Stress.EcdsaLib

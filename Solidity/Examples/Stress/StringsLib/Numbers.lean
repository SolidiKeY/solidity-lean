import Solidity.Examples.Stress.StringsLib.Contract
import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.SurfaceSpec
import Solidity.Calculus.Surface
import Solidity.Calculus.Closers

/-!
# StringsLib: the functions that return a number

The obligations of the contract's own `@custom:key` clauses, closed by `sol_auto`; they speak of a
run that returns, and `decimalLength_returns` says that one does.  The clauses of
the two length functions are weak on purpose: that the result is the number of digits of `value`
needs a power, which the clause language lacks (`Refusals.lean`).
-/

namespace Solidity.StringsLib
local instance numbersContract : InContract := ⟨StringsLib⟩
open scoped Scoped

/-- `decimalLength`: at least one digit, and one below ten; the loop goes through by its invariant. -/
theorem decimalLength_spec : ⊢ spec!{decimalLength} := by sol_auto

/-- `decimalLength` returns, whatever its argument: the loop's variant falls. -/
theorem decimalLength_returns : ⊢ dl!{ ⟨ uint r = decimalLength(value); ⟩ r >= 1 } := by sol_auto

/-- `hexLength`: at least one digit, and one below sixteen. -/
theorem hexLength_spec : ⊢ spec!{hexLength} := by sol_auto

/-- `magnitude`: zero exactly at zero (`type(int256).min` included). -/
theorem magnitude_spec : ⊢ spec!{magnitude} := by sol_auto

end Solidity.StringsLib

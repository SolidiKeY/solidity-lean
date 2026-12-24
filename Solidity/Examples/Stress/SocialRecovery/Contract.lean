import Solidity.Frontend.Testing
import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.SurfaceSpec
import Solidity.Calculus.Closers

/-!
# The SocialRecovery wallet, imported

`SocialRecovery.sol` (written for this test, 237 lines) through solc's AST: the only input path
that takes a Solidity file as it is and reports, function by function, what it refuses.  15 of the
17 functions are read; `report_execute` and `report_constructor` pin the two refusals.
-/

solc_import "SocialRecovery.ast.json" hash 0x724d52982c119239
  as Solidity.Examples.Stress.SocialRecovery.SocialRecovery testing

namespace Solidity.Examples.Stress.SocialRecovery

/-- The functions read, by name. -/
example : (SocialRecovery.report.filter (·.status == .elaborated)).length = 15 := by decide

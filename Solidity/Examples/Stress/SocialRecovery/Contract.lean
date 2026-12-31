import Solidity.Frontend.Testing
import Solidity.Calculus.SurfaceSpec

/-!
# The SocialRecovery wallet, imported

`SocialRecovery.sol` (written for this test, 239 lines) through solc's AST: the only input path
that takes a Solidity file as it is and reports, function by function, what it refuses.  `refused`
pins the two refusals.
-/

solc_import "SocialRecovery.ast.json" hash 0xb1bcfefb45ca6e40
  as Solidity.Examples.Stress.SocialRecovery.SocialRecovery testing

namespace Solidity.Examples.Stress.SocialRecovery

/-- 15 of 17 functions are read, all but these two: a call with calldata is outside the modelled
language, and the constructor's `address[] memory` parameter is read as used whole. -/
theorem refused : (SocialRecovery.report.filter (·.status != .elaborated)).map
      (fun r => (r.name, r.status, r.reason)) =
    [("constructor", .unsupported, "SocialRecovery.sol:68: guardians has a narrow element, key or value: it is used through an index, `.length`, `.push`, `.pop` or `delete`, or whole where the same narrow positions are expected, not whole"),
     ("execute", .excluded, "SocialRecovery.sol:95: solidity.lowLevelCall: Arbitrary selector dispatch and byte-oriented external world effects exceed the recognized empty-data payment form.")] := by
  decide +kernel
#guard SocialRecovery.report.length == 17

end Solidity.Examples.Stress.SocialRecovery

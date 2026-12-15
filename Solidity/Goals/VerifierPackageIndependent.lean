import Solidity.Tools.Goal
import Solidity.Controls.VerifierPackageImports

/-! The plan goal `verifierPackageIndependent` (`pk1-verifier-package-split`), one module
per goal. -/

namespace Solidity.Goals

open Solidity.Goal
open Solidity.Controls

/-- The verifier library is independent of the rest of the repository: no member
imports a repository module outside the library, and no compiler-classified module is
a member. Members, import edges and the compiler classification are those of the
module inventory read by `Solidity.Controls.VerifierPackage`.

The Lake libraries `SolidityVerifier` and `SolidityCompiler` are bound to this partition:
`register.sh` generates their roots from the same candidate (as
`scripts/verifier-package-imports.mjs` lists it), and `register.sh --check` keeps them current. The statement is false while the snapshot reports
a crossing, so its theorem stays unnamed until no crossing is left. -/
@[goal Solidity.Controls.VerifierPackage.independent "pk1-verifier-package-split"]
def verifierPackageIndependent : Prop :=
  (∀ parent child : String, VerifierPackage.member parent →
      VerifierPackage.imports parent child → VerifierPackage.member child) ∧
    (∀ name : String, VerifierPackage.compilerClassified name → ¬ VerifierPackage.member name)

end Solidity.Goals

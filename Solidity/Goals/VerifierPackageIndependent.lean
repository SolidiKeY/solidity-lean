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

The statement is about the candidate library, not yet about Lake: it is false while
the snapshot reports a crossing, and its theorem stays unnamed until the Lake libraries
are bound to the checked partition (`pk1-verifier-package-split`). -/
@[goal Solidity.Controls.VerifierPackage.independent "pk1-verifier-package-split"]
def verifierPackageIndependent : Prop :=
  (∀ parent child : String, VerifierPackage.member parent →
      VerifierPackage.imports parent child → VerifierPackage.member child) ∧
    (∀ name : String, VerifierPackage.compilerClassified name → ¬ VerifierPackage.member name)

end Solidity.Goals

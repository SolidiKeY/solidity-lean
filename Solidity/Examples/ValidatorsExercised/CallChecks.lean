import Solidity.Correctness.Frontend.ValidatorsExercised.CallChecks
import Solidity.Frontend.SolcJson.CallMetadataControls

/-! Controls for `callChecks` on the pinned-compiler call-metadata fixture: a
static call to a `view` function is accepted, a static call site whose selected
target is not `view`/`pure` is refused, and a call whose declaration is missing
from the table is refused. -/
namespace Solidity.Examples.ValidatorsExercised.CallChecks
open Lean Solidity.Frontend Solidity.Frontend.CallMetadata Solidity.Frontend.CallMetadata.Data

abbrev legacy : Option Profile := Controls.profile legacyFixture

/-- Static call to the `view` function `peek`: accepted and static. -/
example : (inspect legacy legacyDeclarations legacyCall_peek).map
    (fun i => (i.isStatic, i.sourceName, i.mutability)) = .ok (true, "peek", "view") := by rfl

/-- The same call through `callChecks`: its declaration is from the table and is `view`. -/
example (info : Info) (h : inspect legacy legacyDeclarations legacyCall_peek = .ok info)
    (s : info.isStatic = true) : info.declaration ∈ legacyDeclarations ∧
    ((info.declaration.getObjValAs? String "stateMutability").toOption = some "pure" ∨
     (info.declaration.getObjValAs? String "stateMutability").toOption = some "view") :=
  let c := (ValidatorsExercised.callChecks.2.1 _ _ _ _ h)
  ⟨c.2.1, (c.2.2 s).2⟩

/-- A static (`pure`-typed) call site redirected to the nonpayable `put`: refused. -/
example : (inspect legacy legacyDeclarations Controls.spoofedPure).map (·.isStatic) =
    .error .mutability := by rfl

/-- The ordinary call to nonpayable `put` is accepted but never static. -/
example : (inspect legacy legacyDeclarations legacyCall_put).map (·.isStatic) = .ok false := by rfl

/-- Missing declaration: the referenced `peek` is not in the supplied table. -/
example : (inspect legacy [] legacyCall_peek).map (·.isStatic) = .error .declaration := by rfl

/-- A use of the profile clause: an accepted profile keeps its own fixture. -/
example (p : Profile) (h : readProfile legacyFixture = .ok p) : p.fixture = legacyFixture :=
  (ValidatorsExercised.callChecks.1 _ _ h).1

end Solidity.Examples.ValidatorsExercised.CallChecks

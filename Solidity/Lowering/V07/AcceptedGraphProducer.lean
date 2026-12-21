import Solidity.Lowering.V07.P8Bindings
import Solidity.Lowering.V07.RecursiveGraph
import Solidity.Lowering.V07.GraphAdmissionBoundary

/-! G18.01's computed graph producer bound to the EXACT frozen P8a origin.
Successful checks return a real certificate. None does not reject Source.
No assumption that all producer-admitted inputs pass these checks is supplied. Everything indexed by `P8a.Producer` is vacuous until P8-SPEC-LAW1 is
resolved: the frozen V1 `Producer` is uninhabited over the current `Nat`
resource (`Lowering/P8/ResourceContractLaw1.lean`). -/
namespace Solidity.Lowering.V07.AcceptedGraphProducer
open Solidity.Lowering.P8
open P8Bindings
variable {S : P8a.Spec} {reference : P8a.OperationalReference}
  {origins : P8a.SourceOrigins S} {roots : P8a.RootModel S}



end Solidity.Lowering.V07.AcceptedGraphProducer

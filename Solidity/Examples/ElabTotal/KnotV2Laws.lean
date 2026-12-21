import Solidity.Syntax.Elab.KnotV2
import Solidity.Correctness.Elab.Total
import Solidity.Correctness.Elab.StmtCongruence

namespace Solidity.Examples.ElabTotal.KnotV2Laws

variable [FreshNames]

example (C : Contract) :
    Goals.ElabKernelInduction C (elabRecV2 (fun _ _ => (0 : Nat)) C ()) :=
  Correctness.Elab.KnotLaws.elabRecV2_induction (fun _ _ => (0 : Nat)) C

example (C : Contract)
    (stable : ElabV2.Stable (ElabV2.rank C) (knotF C) (knotWith (ElabV2.rank C) C)) :
    ElabKernelNamesV2 (ElabV2.rank C) C :=
  (ElabKnotLaws.measuredLaws (ElabV2.rank C) C stable).2.1

end Solidity.Examples.ElabTotal.KnotV2Laws

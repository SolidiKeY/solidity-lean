import Solidity.Semantics.Run
import Solidity.Syntax.Elab.UncheckedEntryV2
import Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.Nat
import Solidity.Correctness.Elab.KnotStable.StmtTraceExistence

/-! Controls for the whole-knot arm assembly of the modified functional. -/
namespace Solidity.ModifiedCallbackClosureV2.AssemblyControls

local instance : FreshNames := .ofPrefixes "se" "sp" "ie" "mv"

/-- The whole-knot arm assembly instantiated at the measured modified knot. -/
example (C : Contract) (p : ElabV2.Call → ElabScope → Nat) :=
  Assembly.stable_of_decreases (C := C) p
    (ElabV2.fix (ElabV3.weightedRank C p) (modifiedKnotF C))

end Solidity.ModifiedCallbackClosureV2.AssemblyControls

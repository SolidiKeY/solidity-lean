import Solidity.Finish.VerifierAssembly

/-! Checks for `Solidity.Finish.verifier_finished_of_claimed`. -/

namespace Solidity.Finish.Examples

/-- info: 'Solidity.Finish.verifier_finished_of_claimed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.Finish.verifier_finished_of_claimed

end Solidity.Finish.Examples

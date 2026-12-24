import Solidity.Examples.Stress.SocialRecovery.Functions

/-! # Stress test: a social-recovery wallet

`Contract` imports the source, `Clauses` closes what `sol_auto` leaves, `Functions` proves every
function solc's AST gives a specification for. -/

namespace Solidity.Examples.Stress.SocialRecovery

/-- info: 'Solidity.Examples.Stress.SocialRecovery.proposeRecovery_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms proposeRecovery_ok

end Solidity.Examples.Stress.SocialRecovery

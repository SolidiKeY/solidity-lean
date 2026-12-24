import Solidity.Examples.Stress.SocialRecovery.Gaps
import Solidity.Examples.Stress.SocialRecovery.Guardians
import Solidity.Examples.Stress.SocialRecovery.Owner
import Solidity.Examples.Stress.SocialRecovery.Ownership
import Solidity.Examples.Stress.SocialRecovery.Reverts

/-! # Stress test: a social-recovery wallet

`Contract` imports the source and pins what is refused, `Clauses` closes what `sol_auto` leaves;
`Owner` and `Guardians` prove every function with a NatSpec specification that is read, `Reverts`
the conditions each reverts in; `Gaps` reproduces alone what the verifier lacks.
`Ownership` proves who changes the owner over any sequence of the calls read, from `Facts`.
The constructor and `execute` are not covered. -/

namespace Solidity.Examples.Stress.SocialRecovery

/-- info: 'Solidity.Examples.Stress.SocialRecovery.removeGuardian_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms removeGuardian_ok
/-- info: 'Solidity.Examples.Stress.SocialRecovery.proposeRecovery_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms proposeRecovery_ok
/-- info: 'Solidity.Examples.Stress.SocialRecovery.ownership' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ownership
/-- info: 'Solidity.Examples.Stress.SocialRecovery.recovered_in_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms recovered_in_time

end Solidity.Examples.Stress.SocialRecovery

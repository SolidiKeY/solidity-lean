import Solidity.Frontend.Testing
import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.SurfaceSpec
import Solidity.Calculus.Closers

/-! # The reward accumulator, and what the importer refuses

`RewardAccumulator.sol` (238 lines, written for this test) splits a reward
stream over staking pools by allocation points. solc 0.8.34 compiles it, and
`solc_import` reads the compiler's JSON: five of its 18 functions (counting
the constructor and three private ones) import as written. `RewardAccumulatorPort.sol` changes six of its lines, in two ways:

* the struct member `IERC20 stakeToken` is the `address` it holds (lines 15 and
  121, and the casts back in the token calls);
* `if (!token.transfer(…)) revert TransferFailed();` is a `try` that reverts
  with the same error, also when the token's call fails (lines 185, 200, 218
  and 235).

Everything imports then. The port also carries the `@custom:key` clauses that
`Solidity.Examples.Stress.RewardAccumulator` proves. -/

solc_import "RewardAccumulator.ast.json" hash 0x653b58c4896760a3
  as Solidity.Examples.Stress.RewardAccumulator.Original.RewardAccumulator testing
solc_import "RewardAccumulatorPort.ast.json" hash 0xb2843795b8e2fbaf
  as Solidity.Examples.Stress.RewardAccumulator.RewardAccumulator testing
solc_import "Refused.ast.json" hash 0xcb8a94b387a19ea7
  as Solidity.Examples.Stress.RewardAccumulator.Refused.TokenField testing
solc_import "Refused.ast.json" hash 0xcb8a94b387a19ea7
  as Solidity.Examples.Stress.RewardAccumulator.Refused.AddressField testing
solc_import "Refused.ast.json" hash 0xcb8a94b387a19ea7
  as Solidity.Examples.Stress.RewardAccumulator.Refused.CallInCondition testing
solc_import "Refused.ast.json" hash 0xcb8a94b387a19ea7
  as Solidity.Examples.Stress.RewardAccumulator.Refused.CallInTry testing

namespace Solidity.Examples.Stress.RewardAccumulator
/-- What the importer says about each function: `none` if it was accepted. -/
def refusals (r : List Frontend.ImportRow) : List (String × Option String) :=
  r.map fun x => (x.name, if x.status == .elaborated then none else some x.reason)

/-! ## The contract as written -/

#guard (refusals Original.RewardAccumulator.report).filterMap (fun r => if r.2.isNone then some r.1 else none) ==
  ["constructor", "transferOwnership", "acceptOwnership", "setPaused", "_settle"]
/-- Every other function but `_payReward` is refused for the one struct member. -/
def member : String := "struct `Pool`, member `stakeToken`: type declaration #29 is not among the visible structs"
#guard (refusals Original.RewardAccumulator.report).all fun r =>
  r.2.all fun reason => reason.endsWith member == (r.1 != "_payReward")
#guard (refusals Original.RewardAccumulator.report).lookup "_payReward" ==
  some (some "RewardAccumulator.sol:232: rewardToken.transfer(…): the callee is not a function value")

/-! ## The port -/

#guard RewardAccumulator.report.length == 18
#guard (refusals RewardAccumulator.report).all (·.2.isNone)

/-! ## The two refusals alone, each beside the form that is accepted -/

#guard refusals Refused.TokenField.report == [("token", some
  "Refused.sol:12: it reads the state variable `pool`: struct `Pool`, member `token`: type declaration #11 is not among the visible structs")]
#guard refusals Refused.AddressField.report == [("token", none)]
#guard refusals Refused.CallInCondition.report ==
  [("pay", some "Refused.sol:25: token.transfer(…): the callee is not a function value")]
#guard refusals Refused.CallInTry.report == [("pay", none)]
end Solidity.Examples.Stress.RewardAccumulator

import Solidity.Frontend.Testing
import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.SurfaceSpec
import Solidity.Calculus.Closers
/-!
# SlashingStaking: the contract and what the import refuses

`SlashingStaking.sol` is an original staking contract whose `slash` cuts the stake and every
queued entry of an account. It is read through `solc_import`, not `contract!{}`, so that solc
has compiled the source the statements are about. Seven of its ten functions (the constructor
counted) elaborate. The three that call the token are refused: the `bool` a call returns can
be used only as `try … returns`. `SlashingStakingTry.sol` differs in its name and these calls:
`if (!token.f(…)) revert TransferFailed();` became
`try token.f(…) returns (bool ok) { require(ok); } catch { revert(); }`, and the error is gone.
All of it elaborates. A failed payment then reverts with other data.
-/
namespace Solidity.Examples.Stress.SlashingStaking
solc_import "SlashingStaking.ast.json" hash 0x027ccf8121ab1db3
  as Solidity.Examples.Stress.SlashingStaking.SlashingStaking testing
solc_import "SlashingStakingTry.ast.json" hash 0x5111d3d51a47009d
  as Solidity.Examples.Stress.SlashingStaking.SlashingStakingTry testing
/-! The refused functions of the unchanged source, with the refusal. -/
#guard (SlashingStaking.report.filter (·.status.toStr != "elaborated")).map (fun r => (r.name, r.reason)) = [
  ("stake", "SlashingStaking.sol:97: token.transferFrom(…): the callee is not a function value"),
  ("withdraw", "SlashingStaking.sol:132: token.transfer(…): the callee is not a function value"),
  ("sweepSlashed", "SlashingStaking.sol:187: token.transfer(…): the callee is not a function value")]
#guard SlashingStaking.report.length = 10
#guard SlashingStakingTry.report.length = 10 && SlashingStakingTry.report.all (·.status.toStr == "elaborated")
end Solidity.Examples.Stress.SlashingStaking

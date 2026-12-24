import Solidity.Frontend.Testing

/-! `VoteEscrow.sol`, written for this test, and `VoteEscrowTry.sol`, the same contract but for its
name, its title comment and its three token calls: `if (!token.transfer(…)) revert TransferFailed();`
(and the two `transferFrom`) is there `try token.transfer(…) returns (bool ok) { if (!ok) revert
TransferFailed(); } catch { revert TransferFailed(); }`, the form the importer accepts.
When the token itself reverts, the copy gives `TransferFailed` in place of the token's data. Both are
imported from solc 0.8.34 JSON, so that solc itself checks the source. -/
solc_import "VoteEscrow.ast.json" hash 0xd064ddb40f98a99b
  as Solidity.Examples.Stress.VoteEscrow.VoteEscrow testing

solc_import "VoteEscrowTry.ast.json" hash 0x8d9f87c7c365526f
  as Solidity.Examples.Stress.VoteEscrow.VoteEscrowTry testing

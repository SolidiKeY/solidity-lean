import Solidity.Frontend.Testing

/-!
# NftMarketplace: the contract, as solc parses it

`NftMarketplace.sol` is an own contract of 249 lines (solc 0.8.34): fixed-price listings, offers
whose ether is held in escrow, a fee on every sale and pull payments, with events, custom errors,
modifiers, access control and two `unchecked` blocks. It comes in through `solc_import`, the solc
JSON path, so that solc checks the source and nothing is retyped; `sol{}` would take a copy.

13 of its 14 functions are accepted unchanged. `list` is refused for one line,
`if (IERC721(collection).ownerOf(tokenId) != msg.sender) revert …`: the frontend takes the value
of an interface call in a `try` clause only. `NftMarketplaceTry.sol` is the same source with that
line as `try … returns (address holder) { … } catch { revert TransferFailed(); }`; the difference
is the revert data of a token that reverts. The proofs are about that copy.
-/

-- both hashes pin the imported AST
solc_import "NftMarketplace.ast.json" hash 0x9ab08133781cb815
  as Solidity.Examples.Stress.NftMarketplace.NftMarketplace testing
solc_import "NftMarketplaceTry.ast.json" hash 0x5ae88d98dfc4e3e2
  as Solidity.Examples.Stress.NftMarketplace.NftMarketplaceTry testing

namespace Solidity.Examples.Stress.NftMarketplace

#guard NftMarketplace.report.length = 14
#guard (NftMarketplace.report.filter (·.status != .elaborated)).map (fun r => (r.name, r.reason)) =
  [("list", "NftMarketplace.sol:97: address(se1).ownerOf(…): the callee is not a function value")]
#guard NftMarketplaceTry.report.length = 14
#guard NftMarketplaceTry.report.all (·.status == .elaborated)

end Solidity.Examples.Stress.NftMarketplace

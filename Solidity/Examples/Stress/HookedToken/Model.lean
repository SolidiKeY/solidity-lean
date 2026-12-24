import Solidity.Frontend.Import

/-! # The import of `HookedTokenModel.sol`, shared by the proofs about it -/

namespace Solidity.Examples.Stress.HookedToken
solc_import "HookedTokenModel.ast.json" hash 0xa2f6708fad0b5462 as Src.HookedTokenModel testing
end Solidity.Examples.Stress.HookedToken

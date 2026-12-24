import Solidity.Frontend.Import

/-! # The import of `HookedTokenModel.sol`, shared by the proofs about it -/

namespace Solidity.Examples.Stress.HookedToken
solc_import "HookedTokenModel.ast.json" hash 0x3e9ea28c32c3a930 as Src.HookedTokenModel testing
end Solidity.Examples.Stress.HookedToken

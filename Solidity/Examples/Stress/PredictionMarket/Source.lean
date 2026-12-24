import Solidity.Frontend.Testing
import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.SurfaceSpec
import Solidity.Calculus.Closers

/-! # The prediction market, from solc's own syntax tree

`PredictionMarket.sol` was written for this stress test. solc 0.8.34 type-checks it as it
stands, and `solc_import` elaborates the tree it prints, so nothing here retypes the contract.
Regenerate the tree with `scripts/solc-ast.mjs`. -/

namespace Solidity.Examples.Stress.PredictionMarket
solc_import "PredictionMarket.ast.json" hash 0xfb02f38cd35d38f7
  as Solidity.Examples.Stress.PredictionMarket.PredictionMarket testing
/-- `spec!` and `dl!` here speak of the market. -/
scoped instance market : InContract := ⟨PredictionMarket⟩
end Solidity.Examples.Stress.PredictionMarket

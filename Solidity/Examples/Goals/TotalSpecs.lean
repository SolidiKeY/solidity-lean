import Solidity.Calculus.TotalSpec.Goal
import Solidity.Examples.TotalSpecs.AlwaysReverts
import Solidity.Examples.TotalSpecs.Coin
import Solidity.Examples.TotalSpecs.Counter
import Solidity.Examples.TotalSpecs.ERC20

/-- info: proved Solidity.Goals.totalFunctionSpecs ← Solidity.TotalSpec.totalFunctionSpecs_proof plan ts1-total-spec-new-modules -/
#guard_msgs in
#roadmap_goal Solidity.Goals.totalFunctionSpecs

open Lean Elab Command in
run_elab do
  for decl in [``Solidity.TotalSpec.totalFunctionSpecs_proof,
      ``Solidity.Examples.TotalSpecs.Counter.dec_total,
      ``Solidity.Examples.TotalSpecs.ERC20.burn_total,
      ``Solidity.Examples.TotalSpecs.Coin.mint_total,
      ``Solidity.Examples.TotalSpecs.AlwaysReverts.not_total] do
    let dependencies ← collectAxioms decl
    unless dependencies.all (fun name =>
        [``propext, ``Classical.choice, ``Quot.sound].contains name) do
      throwError "unexpected logical dependencies of {decl}: {dependencies}"

namespace Solidity.Examples.Goals.TotalSpecs

open Solidity

/-- Three benchmark functions that revert on bad input have total
specifications, and a body that always reverts meets the box contract of
`dec`'s clauses but not their total specification. -/
example : Solidity.Goals.totalFunctionSpecs := Solidity.TotalSpec.totalFunctionSpecs_proof

end Solidity.Examples.Goals.TotalSpecs

import Solidity.Calculus.TotalSpec.Goal
import Solidity.Examples.TotalSpecs.AlwaysReverts
import Solidity.Examples.TotalSpecs.Benchmarks

/-- info: proved Solidity.Goals.totalFunctionSpecs ← Solidity.TotalSpec.totalFunctionSpecs_proof plan ts1-total-spec-new-modules -/
#guard_msgs in
#roadmap_goal Solidity.Goals.totalFunctionSpecs

-- The proof and the benchmark total specifications rest on the standard axioms only.
open Lean Elab Command in
run_elab do
  for decl in [``Solidity.TotalSpec.totalFunctionSpecs_proof,
      ``Solidity.Examples.TotalSpecs.Benchmarks.Counter.dec_total,
      ``Solidity.Examples.TotalSpecs.Benchmarks.ERC20.burn_total,
      ``Solidity.Examples.TotalSpecs.Benchmarks.Coin.mint_total,
      ``Solidity.Examples.TotalSpecs.AlwaysReverts.not_total] do
    let deps ← collectAxioms decl
    unless deps.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "unexpected logical dependencies of {decl}: {deps}"

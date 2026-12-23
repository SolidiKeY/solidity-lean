import Solidity.Calculus.TotalSpec.Goal
import Solidity.Examples.TotalSpecs.Benchmarks

/-- info: proved Solidity.Goals.totalFunctionSpecs ← Solidity.TotalSpec.totalFunctionSpecs_proof plan ts1-total-spec-new-modules -/
#guard_msgs in
#roadmap_goal Solidity.Goals.totalFunctionSpecs

theorem Solidity.TotalSpec.totalFunctionSpecs_checked : Solidity.Goals.totalFunctionSpecs :=
  Solidity.TotalSpec.totalFunctionSpecs_proof

-- The proof and the benchmark total specifications rest on the standard axioms only.
open Lean Elab Command Solidity.Examples.TotalSpecs.Benchmarks in run_elab do
  for decl in [``Solidity.TotalSpec.totalFunctionSpecs_proof, ``Counter.dec_total,
      ``ERC20.burn_total, ``Coin.mint_total, ``AlwaysReverts.not_total] do
    let deps ← collectAxioms decl
    unless deps.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "unexpected logical dependencies of {decl}: {deps}"

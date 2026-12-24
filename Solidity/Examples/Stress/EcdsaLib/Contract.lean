import Solidity.Frontend.Testing

/-!
# EcdsaLib: the contract, through the solc JSON importer

`EcdsaLib.sol` is original; its header names the standards it follows. The importer is used
because it reads the Solidity file unchanged: `contract!{}` has no `library` or `using ... for`.
`testing` keeps the functions the model refuses out, with their diagnostics in the report.
-/

solc_import "EcdsaLib.ast.json" hash 0xc3618f554886af6c
  as Solidity.Examples.Stress.EcdsaLib.EcdsaLib testing

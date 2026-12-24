import Solidity.Frontend.Testing
import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.SurfaceSpec
import Solidity.Calculus.Closers

/-!
# Stress test, ClonesFactory: the two imported contracts

`ClonesFactory.sol` is an EIP-1167 factory written for this test from the public standards (EIP-1167,
EIP-1014). It comes in through the solc JSON import rather than `contract!{ … }` because the import takes
the `.sol` file as solc accepts it and turns each refused function into a report row, so one `assembly`
block does not hide the other functions. Regenerate the ASTs with `scripts/solc-ast.mjs` (solc 0.8.34).

`ClonesFactoryCreated.sol` is the same file with only the refused constructs replaced. The two
`create`/`create2` blocks, with the `_initCode` call that only feeds them, become `instance = created`,
where `created` is an extra parameter, so a proof holds for every address the opcode may return, `0` for a
failure included. In `cloneBatch` it is an extra array, and one shorter than `salts` reverts.
`instance.call(data)` becomes `instance.call{value: 0}("")`, and the parameter `data` is dropped.
-/

solc_import "ClonesFactory.ast.json" hash 0xae88fdbe0a949eef
  as Solidity.Examples.Stress.ClonesFactory.ClonesFactory testing
solc_import "ClonesFactoryCreated.ast.json" hash 0x98f86548143ed7fa
  as Solidity.Examples.Stress.ClonesFactory.ClonesFactoryCreated testing

namespace Solidity.Examples.Stress.ClonesFactory
open Solidity.Frontend

/-- The refused functions of an import, with the reasons. -/
def refused (rows : List ImportRow) : List (String × String) :=
  rows.filterMap fun r => match r.status with
    | .elaborated => none
    | _ => some (r.name, r.reason)

/-- Why every function that creates a clone is refused. -/
def assemblyReason (line : Nat) : String :=
  s!"ClonesFactory.sol:{line}: solidity.inlineAssembly: General Yul exposes machine memory, slots, \
    opcodes and fork-dependent effects; only the separately recognized whole-buffer rethrow is abstracted."

-- Five of the sixteen functions are refused, all of them for creating a clone or calling it with data.
#guard ClonesFactory.report.length == 16
#guard refused ClonesFactory.report == [
  ("clone", assemblyReason 111), ("cloneDeterministic", assemblyReason 190),
  ("cloneAndInitialize", "ClonesFactory.sol:137: solidity.lowLevelCall: Arbitrary selector dispatch and \
    byte-oriented external world effects exceed the recognized empty-data payment form."),
  ("cloneBatch", assemblyReason 190), ("_deploy", assemblyReason 190)]
#guard refused ClonesFactoryCreated.report == []
end Solidity.Examples.Stress.ClonesFactory

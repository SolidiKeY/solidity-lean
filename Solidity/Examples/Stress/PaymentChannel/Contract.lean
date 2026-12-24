import Solidity.Frontend.Testing
import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.SurfaceSpec
import Solidity.Calculus.Closers

/-!
# A payment channel: the contract

`PaymentChannel.sol` was written for this stress test, as a production version
would be: events, custom errors, modifiers, immutables, unchecked blocks,
EIP-712 vouchers.  It comes in through the solc JSON importer, not `contract!`,
so what is measured is the acceptance of a file that solc itself compiled.

Accepted unchanged: 12 of 14 functions.  Refused, each with its reason pinned
below: the constructor (`block.chainid`) and `closeWithSignature` (an
`assembly` block that reads the signature from calldata).

`Opening.sol` is the constructor again, with one change: the domain separator is
a parameter.
-/

solc_import "PaymentChannel.ast.json" hash 0xad3b3eeb65e67187
  as Solidity.Examples.Stress.PaymentChannel.PaymentChannel testing

solc_import "Opening.ast.json" hash 0x050ade925413f647
  as Solidity.Examples.Stress.PaymentChannel.Opening testing

namespace Solidity.Examples.Stress.PaymentChannel

#guard PaymentChannel.report.length == 14
#guard (PaymentChannel.report.filter (·.status != .elaborated)).map (fun r => (r.name, r.reason)) ==
  [("constructor", "PaymentChannel.sol:90: solidity.blockField.chainid: This profile supplies only \
      block.timestamp; chainid requires an additional chain input and premises (feasible in \
      another profile), not an invented constant. Fork gating remains solc's responsibility."),
   ("closeWithSignature", "PaymentChannel.sol:150: solidity.inlineAssembly: General Yul exposes \
      machine memory, slots, opcodes and fork-dependent effects; only the separately recognized \
      whole-buffer rethrow is abstracted.")]
#guard Opening.report.all (·.status == .elaborated)

end Solidity.Examples.Stress.PaymentChannel

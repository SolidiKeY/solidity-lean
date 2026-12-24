import Solidity.Frontend.Testing
import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.SurfaceSpec
import Solidity.Calculus.Closers

/-!
# The signature multisig and its admitted variant

`SignatureMultisigPort.sol` is `SignatureMultisig.sol` with three changes, each forced by a refusal
pinned in `Refusals.lean`: `block.chainid` is a private state
variable set by the constructor, the call sends no data and returns none, and `v[i]`, `r[i]`, `s[i]`
are read into locals before `ecrecover`.
-/
solc_import "SignatureMultisig.ast.json" hash 0x66c0fb86a69f13cc
  as Solidity.SignatureMultisig.SignatureMultisig testing
solc_import "SignatureMultisigPort.ast.json" hash 0xd4a440d16a4d5a10
  as Solidity.SignatureMultisig.SignatureMultisigPort testing

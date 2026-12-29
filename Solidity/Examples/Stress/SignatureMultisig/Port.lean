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
solc_import "SignatureMultisig.ast.json" hash 0xca90624dbc7c170e
  as Solidity.SignatureMultisig.SignatureMultisig testing
solc_import "SignatureMultisigPort.ast.json" hash 0x47a7e0a59475e743
  as Solidity.SignatureMultisig.SignatureMultisigPort testing

import Solidity.Examples.Stress.EcdsaLib.Specs
import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.Closers

/-!
# Stress test: an ECDSA recovery contract

`EcdsaLib/EcdsaLib.sol` recovers a signer from `(v, r, s)` and from the compact form of EIP-2098,
rejects a high `s` and a bad `v`, and accepts each digest once from an authorized key.

* `EcdsaLib/Forms.lean`: both forms recover the same address.
* `EcdsaLib/Specs.lean`: malleable signatures are rejected; `recover` meets its specification.
* `EcdsaLib/Accept.lean`: so do `recoverCompact`, `messageHash`, `accept` and `acceptCompact`.
* `EcdsaLib/Runs.lean`: a real signature is recovered, its malleable twin is not.
* `EcdsaLib/Counter.lean`: the counter, a clause that `_accept`'s specification leaves out.
* here: the constructor, the admin functions and `_accept` by `sol_prove`, and the refusals.

Not in any specification: events and the data of a custom error, which the model does not have.
-/

solc_import "EcdsaLib/Refused.ast.json" hash 0xa2659cb09c65a1d7
  as Solidity.Examples.Stress.EcdsaLib.Refused testing
namespace Solidity.Examples.Stress.EcdsaLib
open scoped Scoped
section
local instance : InContract := ⟨EcdsaLib⟩
theorem constructor_spec : ⊢ spec!{ constructor } := by sol_prove
theorem transferOwnership_spec : ⊢ spec!{ transferOwnership } := by sol_prove
theorem setAuthority_spec : ⊢ spec!{ setAuthority } := by sol_prove
theorem setPaused_spec : ⊢ spec!{ setPaused } := by sol_prove
theorem _accept_spec : ⊢ spec!{ _accept } := by sol_prove
end

/-! ## What is refused, and what a closer leaves open -/
/-- Everything of the contract is read, except the function with inline assembly. -/
def refused (r : List Frontend.ImportRow) := (r.filter (·.status != .elaborated)).map fun d => (d.name, d.reason)
#guard EcdsaLib.report.length == 11 && refused EcdsaLib.report == [("recoverBytes", "EcdsaLib.sol:54: " ++
  "solidity.inlineAssembly: General Yul exposes machine memory, slots, opcodes and fork-dependent effects; " ++
  "only the separately recognized whole-buffer rethrow is abstracted.")]
/-- A clause cannot cast (`uint256(s)`), recover, hash, or write `2**256`. -/
example : refused Refused.report = [
    ("castInClause", "Refused.sol:11: solidity.specificationSyntax: <input>:1:15: expected ';'"),
    ("recoverInClause", "Refused.sol:16: solidity.specificationSyntax: <input>:1:28: expected ';'"),
    ("hashInClause", "Refused.sol:21: solidity.specificationSyntax: <input>:1:28: expected ';'"),
    ("countModulo", "Refused.sol:44: solidity.specificationSyntax: <input>:1:44: expected ';'")] := by
  decide +kernel
section
local instance : InContract := ⟨Refused⟩
/-- `sol_prove` leaves an unchecked increment open; `sol_auto` closes it. -/
theorem count_spec : ⊢ spec!{ count } := by
  fail_if_success (solve | sol_prove)
  sol_auto
end
end Solidity.Examples.Stress.EcdsaLib

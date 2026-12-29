import Solidity.Examples.Stress.SignatureMultisig.Port

/-!
# What the signature multisig needs and does not get

One minimal contract of `Refusals.sol` for each refused construct, unstatable specification and
unclosed proof met in `SignatureMultisig.sol`, beside the nearest form that is accepted.
-/
solc_import "Refusals.ast.json" hash 0xe11fdae89f9124d5
  as Solidity.SignatureMultisig.ChainId testing
solc_import "Refusals.ast.json" hash 0xe11fdae89f9124d5
  as Solidity.SignatureMultisig.CallWithData testing
solc_import "Refusals.ast.json" hash 0xe11fdae89f9124d5
  as Solidity.SignatureMultisig.CallResult testing
solc_import "Refusals.ast.json" hash 0xe11fdae89f9124d5
  as Solidity.SignatureMultisig.EncodeElement testing
solc_import "Refusals.ast.json" hash 0xe11fdae89f9124d5
  as Solidity.SignatureMultisig.EncodeLocal testing
solc_import "Refusals.ast.json" hash 0xe11fdae89f9124d5
  as Solidity.SignatureMultisig.OwnersConstructor testing
solc_import "Refusals.ast.json" hash 0xe11fdae89f9124d5
  as Solidity.SignatureMultisig.OwnersConstructorWide testing
solc_import "Refusals.ast.json" hash 0xe11fdae89f9124d5
  as Solidity.SignatureMultisig.OwnersFunction testing
solc_import "Refusals.ast.json" hash 0xe11fdae89f9124d5
  as Solidity.SignatureMultisig.SignerSpec testing
solc_import "Refusals.ast.json" hash 0xe11fdae89f9124d5
  as Solidity.SignatureMultisig.HashSpec testing
solc_import "Refusals.ast.json" hash 0xe11fdae89f9124d5
  as Solidity.SignatureMultisig.LengthSpec testing
solc_import "Refusals.ast.json" hash 0xe11fdae89f9124d5
  as Solidity.SignatureMultisig.LengthSpecWide testing
solc_import "Refusals.ast.json" hash 0xe11fdae89f9124d5
  as Solidity.SignatureMultisig.Decrement testing
solc_import "Refusals.ast.json" hash 0xe11fdae89f9124d5
  as Solidity.SignatureMultisig.Encode testing

namespace Solidity.SignatureMultisig.Refusals
open scoped Solidity.Scoped

/-! ## What the importer admits -/

/-- The functions a report admits, and those it refuses with their reasons. -/
def admitted (rs : List Frontend.ImportRow) : List String × List (String × String) :=
  (rs.filterMap fun r => if r.status matches .elaborated then some (toString r.name) else none,
    rs.filterMap fun r => if r.status matches .elaborated then none else some (toString r.name, r.reason))

/-! The unchanged contract, then its variant. -/

#guard admitted SignatureMultisig.report ==
  (["receive", "cancelNonce", "addOwner", "removeOwner", "changeThreshold"], [("constructor", "SignatureMultisig.sol:51: owners has a narrow element, key or value: it is used through \
      an index, `.length`, `.push`, `.pop` or `delete`, or whole where the same narrow \
      positions are expected, not whole"),
    ("execute", "SignatureMultisig.sol:92: solidity.lowLevelCall: Arbitrary selector dispatch and \
      byte-oriented external world effects exceed the recognized empty-data payment form."),
    ("domainSeparator", "SignatureMultisig.sol:143: solidity.blockField.chainid: This profile supplies only \
      block.timestamp; chainid requires an additional chain input and premises (feasible in \
      another profile), not an invented constant. Fork gating remains solc's responsibility."),
    ("transactionDigest", "SignatureMultisig.sol:143: solidity.blockField.chainid: This profile supplies only \
      block.timestamp; chainid requires an additional chain input and premises (feasible in \
      another profile), not an invented constant. Fork gating remains solc's responsibility."),
    ("_checkSignatures", "SignatureMultisig.sol:176: s[i]: a value of this type is not ABI-encoded here")])

#guard admitted SignatureMultisigPort.report ==
  (["receive", "execute", "cancelNonce", "addOwner", "removeOwner", "changeThreshold", "domainSeparator", "transactionDigest", "_checkSignatures"], [("constructor", "SignatureMultisigPort.sol:53: owners has a narrow element, key or value: it is used \
      through an index, `.length`, `.push`, `.pop` or `delete`, or whole where the same narrow \
      positions are expected, not whole")])

/-! `return block.chainid;` -/

#guard admitted ChainId.report ==
  ([], [("f", "Refusals.sol:5: solidity.blockField.chainid: This profile supplies only block.timestamp; \
      chainid requires an additional chain input and premises (feasible in another profile), \
      not an invented constant. Fork gating remains solc's responsibility.")])

/-! `to.call(data)` -/

#guard admitted CallWithData.report ==
  ([], [("f", "Refusals.sol:10: solidity.lowLevelCall: Arbitrary selector dispatch and byte-oriented \
      external world effects exceed the recognized empty-data payment form.")])

/-! `(ok, result) = to.call{value: 1}("");` -/

#guard admitted CallResult.report ==
  ([], [("f", "Refusals.sol:18: solidity.lowLevelCall: Arbitrary selector dispatch and byte-oriented \
      external world effects exceed the recognized empty-data payment form.")])

/-! `ecrecover(h, v, r, s[0])`, against `bytes32 s0 = s[0]; ecrecover(h, v, r, s0)` -/

#guard admitted EncodeElement.report ==
  ([], [("f", "Refusals.sol:24: s[0]: a value of this type is not ABI-encoded here")])

#guard admitted EncodeLocal.report ==
  (["f"], [])

/-! `constructor(address[] memory owners)`, against `uint256[]` and against a function -/

#guard admitted OwnersConstructor.report ==
  ([], [("constructor", "Refusals.sol:38: owners has a narrow element, key or value: it is used through an index, \
      `.length`, `.push`, `.pop` or `delete`, or whole where the same narrow positions are \
      expected, not whole")])

#guard admitted OwnersConstructorWide.report ==
  (["constructor"], [])

#guard admitted OwnersFunction.report ==
  (["f"], [])

/-! `@custom:key ensures \result == ecrecover(h, v, r, s)` -/

#guard admitted SignerSpec.report ==
  ([], [("f", "Refusals.sol:53: solidity.specificationSyntax: <input>:1:28: expected ';'")])

/-! `@custom:key ensures \result == keccak256(abi.encode(a))` -/

#guard admitted HashSpec.report ==
  ([], [("f", "Refusals.sol:89: solidity.specificationSyntax: <input>:1:28: expected ';'")])

/-! ## Specifications that cannot be stated, and proofs that do not close -/

section
local instance : InContract := ⟨SignatureMultisigPort⟩

/-- error: Solidity elaboration failed: unknown name v -/
#guard_msgs in
noncomputable example := spec!{ execute }

/--
error: Solidity elaboration failed: uint8: a narrow integer type stands in the type of a local, a parameter, a return value, a state variable or a struct of the table (`structWidths`), not here
-/
#guard_msgs in
noncomputable example := dl!{ [ _checkSignatures(d, v, r, s); ] true
    where uint8[] memory v, bytes32[] memory r }
end

section
local instance : InContract := ⟨LengthSpec⟩

/-- error: Solidity elaboration failed: unknown name v -/
#guard_msgs in
noncomputable example := spec!{ f }
end

section
local instance : InContract := ⟨LengthSpecWide⟩

/-- `require(v.length >= 1)` on a `uint256[]`: a parameter that is no narrow array has a length. -/
example : ⊨ᶠ spec!{ f } := by sol_spec
end

section
local instance : InContract := ⟨Decrement⟩

/-- `if (n <= low) revert(); n -= 1;` lowers `n` by one. -/
example : ⊨ᶠ spec!{ g } := by sol_spec

/-- `if (n <= low) revert(); unchecked { --n; }` does too, but `sol_spec` does not close it. -/
example : True := by
  fail_if_success have : ⊨ᶠ spec!{ f } := by sol_spec
  trivial

/-- What `sol_spec` does close: `n` is lowered. -/
example : ⊨ᶠ dl!{ 0 <= low ∧ 0 <= n ∧
    n <= 115792089237316195423570985008687907853269984665640564039457584007913129639935
    →
    { old := storage } [ f(); ] n < find(old, n) } := by sol_spec
end

section
local instance : InContract := ⟨Encode⟩

/--
error: Tactic `simp` failed with a nested error:
maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
use `set_option diagnostics true` to get diagnostic information
-/
#guard_msgs in
example : ⊨ᶠ dl!{ [ f(a); ] true } := by sol_spec
end

end Solidity.SignatureMultisig.Refusals

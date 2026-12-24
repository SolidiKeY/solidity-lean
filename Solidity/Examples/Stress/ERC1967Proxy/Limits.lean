import Solidity.Examples.Stress.ERC1967Proxy

/-!
# Stress test: what cannot be imported, stated or proved of the proxy, as checked facts

`Refusals.sol` holds the smallest text found for each construct that `ERC1967Proxy.sol` or its
specification needs and the frontend refuses. `UpgradeToAndCall.lean` has the proofs the automation
does not find for that function.
-/

solc_import "Refusals.ast.json" hash 0xd73826167c6833f9
  as Solidity.Examples.Stress.ERC1967Proxy.Limits.Refusals testing

namespace Solidity.Examples.Stress.ERC1967Proxy.Limits

open Solidity Solidity.Frontend
open scoped Scoped

/-- The refusals of an import: function, construct and source line. -/
def reasons (rows : List ImportRow) : List (String × String × Nat) :=
  rows.filterMap fun r => r.sourceDiagnostic.map fun d => (r.name, d.name.toString, d.line)

/-! ## The original contract -/

/- Eighteen of twenty-three bodies are refused, each for one statement it runs: the two slot
accessors' `assembly` (153, 162, 166), `code.length` (157), the setup `delegatecall` (145) and
the `assembly` of `_delegate` (171). -/
#guard reasons Original.ERC1967Proxy.report ==
  [("constructor", "solidity.inlineAssembly", 166), ("fallback", "solidity.inlineAssembly", 171),
   ("receive", "solidity.inlineAssembly", 171), ("implementation", "solidity.inlineAssembly", 153),
   ("admin", "solidity.inlineAssembly", 162), ("proposeAdmin", "solidity.inlineAssembly", 162),
   ("acceptAdmin", "solidity.inlineAssembly", 162), ("setApproval", "solidity.inlineAssembly", 162),
   ("freezeUpgrades", "solidity.inlineAssembly", 162), ("upgradeTo", "solidity.addressCode", 157),
   ("upgradeToAndCall", "solidity.addressCode", 157), ("_upgradeTo", "solidity.addressCode", 157),
   ("_upgradeToAndCall", "solidity.delegatecall", 145),
   ("_getImplementation", "solidity.inlineAssembly", 153),
   ("_setImplementation", "solidity.addressCode", 157), ("_getAdmin", "solidity.inlineAssembly", 162),
   ("_setAdmin", "solidity.inlineAssembly", 166), ("_delegate", "solidity.inlineAssembly", 171)]
#guard Original.ERC1967Proxy.report.length == 23

/-! ## One construct at a time -/

/- `sload`, `sstore`, `code.length`, `delegatecall`, a `bytes` parameter of a constructor (refused
in lowering) and `type(uint256).max` in a clause (refused by the grammar of specifications). The
importer names the `fallback` of this file `receive`. -/
#guard reasons Refusals.report ==
  [("constructor", "solidity.lowering", 0), ("readSlot", "solidity.inlineAssembly", 14),
   ("writeSlot", "solidity.inlineAssembly", 18), ("hasCode", "solidity.addressCode", 22),
   ("setup", "solidity.delegatecall", 26), ("receive", "solidity.inlineAssembly", 31),
   ("clauseTypeMax", "solidity.specificationSyntax", 36)]

/- The constructor's refusal in full: a `bytes` argument passed whole to a body that only reads its
`.length`. The same parameter of `clauseData` is accepted. -/
#guard Refusals.report.any fun r => r.name == "constructor" && r.reason ==
  "Refusals.sol:9: data has a narrow element, key or value: it is used through an index, `.length`, `.push`, `.pop` or `delete`, or whole where the same narrow positions are expected, not whole"
#guard Refusals.report.any fun r => r.name == "clauseData" && r.status == .elaborated

/-! ## Specifications that cannot be written -/

section
local instance : InContract := ⟨Refusals⟩

/- A clause cannot name a reference parameter, so `upgradeToAndCall` cannot say that it returns
in the model only for empty `data`. -/
/-- error: Solidity elaboration failed: unknown name data -/
#guard_msgs in
#check (spec!{ clauseData })
end
section
local instance : InContract := ⟨Model.ERC1967Proxy⟩

/- A formula has no free `bytes` variable; `new bytes(n)` is used in its place. -/
/-- error: Solidity elaboration failed: d has narrow positions none where ·[] 8 bits wide, ·[]#bytes 1 bits wide are expected: solc converts no reference type to one of another element type -/
#guard_msgs in
#check (dl!{ [ upgradeToAndCall(a, d); ] _implementation == a })

/- The wrapping sum is not an operand of `==`, so the unchecked counter needs a bound. -/
/-- error: `==` compares program expressions: names, `e.f`, `e[e]`, `a + b`, `a - b`, numbers -/
#guard_msgs in
#check (dl!{ _upgradeCount == c0 → [ upgradeTo(a); ] _upgradeCount == c0 +% 1 })

/- With a bound it can be stated and `sol_auto` does not prove it under the standard budget; it is
true (`ContractWide.admin_upgrades` runs it). -/
example : True := by
  fail_if_success have : ⊢ dl!{
    _upgradeCount == c0 && c0 < 7 → [ upgradeTo(a); ] _upgradeCount == c0 + 1 } := by sol_auto
  trivial

/-- After the guards and the external call it is proved. -/
theorem counter_tail :
    ⊢ dl!{ _upgradeCount == c0 && c0 < 7 → [ _upgradeTo(a); ] _upgradeCount == c0 + 1 } := by sol_auto
end

/-! ## `upgradeTo` cannot be promised to return -/

/-- `⟨ upgradeTo(a); ⟩ true` has no proof from facts of the proxy alone: the check of the new
implementation is a call, and it reverts in a transaction where address `7` does not answer. -/
theorem checkProxiable_may_revert :
    ¬ (⊨ᶠ (Fml.all (.user "newImplementation") .uint
      (.modal .diamond Model.ERC1967Proxy._checkProxiable .nil .tt) : Fml Model.ERC1967Proxy [])) := by
  intro h
  have h := (h (State.init _) (uintOfNat 7)).1
  unfold Prog.runFrames at h
  have he : ∃ e, Prog.run ((State.init Model.ERC1967Proxy).push (t := .val .uint) (uintOfNat 7))
      Model.ERC1967Proxy._checkProxiable = .error e ∧ e = .revert := ⟨_, rfl, rfl⟩
  obtain ⟨e, he, rfl⟩ := he
  rw [he] at h
  exact nomatch h

/-- info: 'Solidity.Examples.Stress.ERC1967Proxy.Limits.checkProxiable_may_revert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms checkProxiable_may_revert
end Solidity.Examples.Stress.ERC1967Proxy.Limits

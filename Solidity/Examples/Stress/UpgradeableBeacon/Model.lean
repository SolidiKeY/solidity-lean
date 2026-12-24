import Solidity.Frontend.Testing
import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.SurfaceSpec
import Solidity.Calculus.Closers

/-!
# The beacon and the proxy without the refused constructs

`BeaconModel.sol` is `UpgradeableBeacon.sol` with each change marked `CHANGED`: `x.code.length == 0`
is `x == address(0)` (address 0 has no code, so the model reverts less often), the bare call
`IBeacon(b).implementation()` is a `try` that reverts, and the code that needs `delegatecall`
(`fallback`, `receive`, `_delegate`, the constructor's `data`) is left out.  Proved here: the
functions the original's import refuses; the others are proved on the original.
-/

solc_import "BeaconModel.ast.json" hash 0x775efa668e8bb0a2
  as Solidity.Examples.Stress.UpgradeableBeacon.BeaconModel testing
solc_import "BeaconModel.ast.json" hash 0x775efa668e8bb0a2
  as Solidity.Examples.Stress.UpgradeableBeacon.ProxyModel testing

namespace Solidity.Examples.Stress.UpgradeableBeacon
open scoped Scoped

#guard (BeaconModel.report ++ ProxyModel.report).all (·.status == .elaborated)

section Beacon
local instance : InContract := ⟨BeaconModel⟩
/-- `constructor`: implementation, owner, no pending owner, version 1. -/
theorem spec_constructor : ⊢ spec!{ constructor } := by sol_prove
/-- `upgradeTo`: the owner's; implementation and version only, the version wrapping. -/
theorem spec_upgradeTo : ⊢ spec!{ upgradeTo } := by sol_auto
/-- Anyone else's `upgradeTo` reverts. -/
theorem upgradeTo_owner : ⊢ dl!{ msg.sender != _owner → [ upgradeTo(a); ] false } := by sol_prove
/-- So does one to address 0. -/
theorem upgradeTo_zero : ⊢ dl!{ [ upgradeTo(0); ] false } := by sol_prove
/-- The owner's to another address succeeds. -/
theorem upgradeTo_succeeds : ⊢ dl!{ msg.sender == _owner ∧ a != 0 → ⟨ upgradeTo(a); ⟩ _implementation == a } := by
  sol_auto
/-- What `upgradeTo` stores, for `World.lean`. -/
theorem upgradeTo_sets : ⊢ dl!{ [ upgradeTo(a); ] _implementation == a } := by sol_prove
end Beacon

section Proxy
local instance : InContract := ⟨ProxyModel⟩
/-- The proxy's `constructor` attaches it to its argument. -/
theorem spec_proxyConstructor : ⊢ spec!{ constructor } := by sol_prove
/-- `proxyImplementation` changes nothing; what it returns is `World.lean`'s `resolves`. -/
theorem spec_proxyImplementation : ⊢ spec!{ proxyImplementation } := by sol_prove
end Proxy

/-- info: 'Solidity.Examples.Stress.UpgradeableBeacon.spec_upgradeTo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms spec_upgradeTo
end Solidity.Examples.Stress.UpgradeableBeacon

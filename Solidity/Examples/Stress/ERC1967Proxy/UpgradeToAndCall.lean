import Solidity.Examples.Stress.ERC1967Proxy

/-!
# Stress test: `upgradeToAndCall` of the model, in parts

The whole specification is not proved: a `fail_if_success` below pins that `sol_auto` does not find a
proof under the standard budget, not that the formula is false. These parts take as `data` a fresh zero
array of any length `n`: a formula has no free `bytes` variable. `ContractWide.upgradeToAndCall_admin`
holds for arbitrary `data`.
-/

namespace Solidity.Examples.Stress.ERC1967Proxy.UpgradeToAndCall

local instance : InContract := ⟨Model.ERC1967Proxy⟩
open scoped Scoped
set_option Elab.async false

theorem upgradeToAndCall_ensures :
    ⊢ dl!{ [ bytes memory d = new bytes(n); upgradeToAndCall(a, d); ]
        msg.sender == _admin && _frozen == false && _approved[a] == true && _implementation == a } := by
  sol_auto
theorem upgradeToAndCall_keeps :
    ⊢ dl!{ p0 == _pendingAdmin && a0 == _admin →
        [ bytes memory d = new bytes(n); upgradeToAndCall(a, d); ] _pendingAdmin == p0 && _admin == a0 } := by
  sol_auto
/-- In the model only: the original makes the setup call here. -/
theorem upgradeToAndCall_data_reverts :
    ⊢ dl!{ n > 0 → [ bytes memory d = new bytes(n); upgradeToAndCall(a, d); ] false } := by sol_auto
theorem upgradeToAndCall_value_reverts :
    ⊢ dl!{ msg.value > 0 → [ bytes memory d = new bytes(n); upgradeToAndCall(a, d); ] false } := by sol_auto

/- The whole specification: `data` is an arbitrary array, and the obligation speaks of the old state.
Proved instead: the parts above. -/
example : True := by
  fail_if_success have : ⊢ spec!{ upgradeToAndCall } := by sol_auto
  trivial

/- The two revert conditions in one postcondition; each alone is proved above. -/
example : True := by
  fail_if_success have : ⊢ dl!{
    [ bytes memory d = new bytes(n); upgradeToAndCall(a, d); ] n == 0 && msg.value == 0 } := by sol_auto
  trivial

/-- info: 'Solidity.Examples.Stress.ERC1967Proxy.UpgradeToAndCall.upgradeToAndCall_ensures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms upgradeToAndCall_ensures
end Solidity.Examples.Stress.ERC1967Proxy.UpgradeToAndCall

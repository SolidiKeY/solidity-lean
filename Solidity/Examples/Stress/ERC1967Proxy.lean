import Solidity.Frontend.Testing
import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.SurfaceSpec
import Solidity.Calculus.Closers

/-!
# Stress test: an ERC-1967 proxy with a UUPS-style upgrade

`ERC1967Proxy/ERC1967Proxy.sol` is written from the texts of ERC-1967 and ERC-1822. It comes in
through `solc_import`, not `sol{}`: the contract needs constants, modifiers, events, custom errors,
a `fallback` and `assembly`, and the importer reports a refusal per function.

`ERC1967ProxyModel.sol` is **not** the same contract. The importer refuses `assembly`,
`.code.length`, `delegatecall` and a constructor's `bytes`, so the model keeps the two slot words in
state variables and drops `fallback`, `receive`, the constructor's `data`, the setup call (it reverts)
and the code check. Each edit is marked `CHANGED`. Every theorem named after a function is about
the model. Logs are not modelled, so no spec speaks of an event, and a run does not check that a
nonpayable function gets no value: solc's own revert there is not covered.

`UpgradeToAndCall.lean` has the last function, proved in part; `ContractWide.lean` who changes the
implementation, and the layout; `Limits.lean` the refusals and the specs that cannot be written.
-/

solc_import "ERC1967Proxy/ERC1967Proxy.ast.json" hash 0xb0a079a945b33bba
  as Solidity.Examples.Stress.ERC1967Proxy.Original.ERC1967Proxy testing
solc_import "ERC1967Proxy/ERC1967ProxyModel.ast.json" hash 0x3ca82164fdb0a35b
  as Solidity.Examples.Stress.ERC1967Proxy.Model.ERC1967Proxy testing

namespace Solidity.Examples.Stress.ERC1967Proxy

local instance : InContract := ⟨Model.ERC1967Proxy⟩
open Solidity.Frontend
open scoped Scoped
set_option Elab.async false

/-! ## What the importer accepts -/

/-- The model imports whole. -/
theorem model_imports : Model.ERC1967Proxy.report.all (·.status == .elaborated) = true := by decide +kernel

/-- Of the original, four getters and `_checkProxiable` become programs. -/
theorem original_accepted :
    ((Original.ERC1967Proxy.report.filter (·.status == .elaborated)).map (·.name)) =
      ["pendingAdmin", "upgradeCount", "frozen", "isApproved", "_checkProxiable"] := by
  decide +kernel

/-! ## The NatSpec specifications of the model

Each is `requires` and the invariant `_admin != address(0)` to `ensures`, the invariant, and
nothing written outside `assignable`, for every run that returns. -/

theorem constructor_spec : ⊢ spec!{ constructor } := by sol_auto
theorem implementation_spec : ⊢ spec!{ implementation } := by sol_auto
theorem admin_spec : ⊢ spec!{ admin } := by sol_auto
theorem pendingAdmin_spec : ⊢ spec!{ pendingAdmin } := by sol_auto
theorem upgradeCount_spec : ⊢ spec!{ upgradeCount } := by sol_auto
theorem frozen_spec : ⊢ spec!{ frozen } := by sol_auto
theorem isApproved_spec : ⊢ spec!{ isApproved } := by sol_auto
theorem proposeAdmin_spec : ⊢ spec!{ proposeAdmin } := by sol_auto
/-- Its `requires msg.sender != address(0)` is a fact of the chain; without it address zero could
accept an unset proposal and break the invariant. -/
theorem acceptAdmin_spec : ⊢ spec!{ acceptAdmin } := by sol_auto
theorem setApproval_spec : ⊢ spec!{ setApproval } := by sol_auto
theorem freezeUpgrades_spec : ⊢ spec!{ freezeUpgrades } := by sol_auto
/-- Says nothing of `_upgradeCount` but that it may change (`Limits.lean`). -/
theorem upgradeTo_spec : ⊢ spec!{ upgradeTo } := by sol_auto

/-! ## When a call reverts: `[ f(); ] false` is "no run returns" -/

theorem proposeAdmin_reverts : ⊢ dl!{ msg.sender != _admin → [ proposeAdmin(a); ] false } := by sol_auto
theorem proposeAdmin_zero_reverts : ⊢ dl!{ [ proposeAdmin(a); ] a != 0 } := by sol_auto
theorem acceptAdmin_reverts : ⊢ dl!{ msg.sender != _pendingAdmin → [ acceptAdmin(); ] false } := by sol_auto
theorem setApproval_reverts : ⊢ dl!{ msg.sender != _admin → [ setApproval(a, true); ] false } := by sol_auto
theorem setApproval_zero_reverts : ⊢ dl!{ [ setApproval(a, false); ] a != 0 } := by sol_auto
theorem freezeUpgrades_reverts : ⊢ dl!{ msg.sender != _admin → [ freezeUpgrades(); ] false } := by sol_auto
theorem freezeUpgrades_twice_reverts : ⊢ dl!{ _frozen == true → [ freezeUpgrades(); ] false } := by sol_auto
theorem upgradeTo_reverts : ⊢ dl!{ msg.sender != _admin → [ upgradeTo(a); ] false } := by sol_auto
theorem upgradeTo_frozen_reverts : ⊢ dl!{ _frozen == true → [ upgradeTo(a); ] false } := by sol_auto
theorem upgradeTo_unapproved_reverts : ⊢ dl!{ _approved[a] == false → [ upgradeTo(a); ] false } := by sol_auto

/-! ## When a call returns: `⟨ f(); ⟩` -/

theorem proposeAdmin_returns :
    ⊢ dl!{ msg.sender == _admin && a != 0 → ⟨ proposeAdmin(a); ⟩ _pendingAdmin == a } := by sol_auto
theorem acceptAdmin_returns :
    ⊢ dl!{ msg.sender == _pendingAdmin → ⟨ acceptAdmin(); ⟩ _admin == msg.sender } := by sol_auto
theorem setApproval_returns :
    ⊢ dl!{ msg.sender == _admin && a != 0 → ⟨ setApproval(a, true); ⟩ _approved[a] == true } := by sol_auto
theorem freezeUpgrades_returns :
    ⊢ dl!{ msg.sender == _admin && _frozen == false → ⟨ freezeUpgrades(); ⟩ _frozen == true } := by sol_auto
theorem setApproval_revokes :
    ⊢ dl!{ msg.sender == _admin && a != 0 → ⟨ setApproval(a, false); ⟩ _approved[a] == false } := by sol_auto
/-- The part of `upgradeTo` after the call to the new implementation; that call can fail (`ContractWide.upgradeTo_checks_uuid`). -/
theorem upgradeTo_tail_returns :
    ⊢ dl!{ _approved[a] == true → ⟨ _upgradeTo(a); ⟩ _implementation == a } := by sol_auto

/-- info: 'Solidity.Examples.Stress.ERC1967Proxy.upgradeTo_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms upgradeTo_spec
end Solidity.Examples.Stress.ERC1967Proxy

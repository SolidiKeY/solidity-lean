import Solidity.Examples.Stress.CdpVault.Contract
/-!
# CdpVault: what stopped the import or a proof, in small

`Blockers.sol` has one function for each.
* `assigned`, `declared`: the results of an external call in a tuple assignment or declaration.
* `tried`: the same call as a `try` elaborates, but the rule under `⟨ ⟩` closes it to `false`, so
  no theorem says that a call which asks the oracle returns.
* `debit`: an `unchecked` subtraction past its guard, with the frame of a position. The checked
  one closes, and so does the clause without the frame.
-/
namespace Solidity.Examples.Stress.CdpVault
solc_import "Blockers.ast.json" hash 0x94a9327d2b922941
  as Solidity.Examples.Stress.CdpVault.Blockers testing
#guard (Blockers.report.filter (·.status.toStr != "elaborated")).map (fun r => (r.name, r.reason)) = [
  ("assigned", "Blockers.sol:22: " ++ refusal), ("declared", "Blockers.sol:27: " ++ refusal)]
local instance : InContract := ⟨Blockers⟩
open scoped Scoped
/-- error: sol_auto: no tactic closes leaf1:
  dl{ true, { se3 := find(storage, oracle) } ⟹ false } -/
#guard_msgs (whitespace := lax) in
example : ⊢ dl!{ true → ⟨ tried(); ⟩ true } := by sol_auto
/-- What does hold of `tried`: on runs that commit. -/
theorem tried_box : ⊢ dl!{ true → [ tried(); ] true } := by sol_auto
/-- error: sol_auto: no tactic closes leaf1: dl{ (0 <= amount ∧ amount <=
  115792089237316195423570985008687907853269984665640564039457584007913129639935) ∧ (∀ uint k1; 0 <=
  find(storage, positions[k1].collateral) ∧ find(storage, positions[k1].collateral) <=
  115792089237316195423570985008687907853269984665640564039457584007913129639935) ∧ (∀ uint k1; 0 <=
  find(storage, positions[k1].debt) ∧ find(storage, positions[k1].debt) <=
  115792089237316195423570985008687907853269984665640564039457584007913129639935) ∧ msg.value = 0, { old :=
  storage }, { se1 := amount }, { sp2 := positions[msg.sender] }, { se3 := find(storage, sp2.collateral) }, {
  se4 := se3 < se1 }, se4 = false, { se5 := se3 -% se1 }, { storage := save(storage, sp2.collateral, se5) } ⟹
  find(storage, positions[msg.sender].collateral) = find(old, positions[msg.sender].collateral) - amount ∧
  find(storage, oracle) = find(old, oracle) ∧ find(storage, lastPrice) = find(old, lastPrice) ∧ (∀ uint k1; ¬k1
  = msg.sender → find(storage, positions[k1].collateral) = find(old, positions[k1].collateral)) ∧ (∀ uint k1;
  find(storage, positions[k1].debt) = find(old, positions[k1].debt)) } -/
#guard_msgs (whitespace := lax) in
example : ⊢ spec!{ debit } := by sol_auto
theorem checkedDebit_spec : ⊢ spec!{ checkedDebit } := by sol_auto
theorem debit_clause : ⊢ dl!{ c == positions[msg.sender].collateral → [ debit(a); ]
    positions[msg.sender].collateral == c - a } := by sol_auto
end Solidity.Examples.Stress.CdpVault

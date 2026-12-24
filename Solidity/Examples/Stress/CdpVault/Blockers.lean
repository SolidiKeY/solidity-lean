import Solidity.Examples.Stress.CdpVault.Contract
/-!
# CdpVault: what stopped the import or a proof, in small

`Blockers.sol` has one function for each. Not here: the time and memory of the longer functions.
* `assigned`, `declared`: the results of an external call in a tuple assignment or declaration.
* `tried`: the same call as a `try` elaborates, but `⟨ ⟩` over a `try` closes to `false`. This goal is
  not valid (the call may fail), and no precondition can say that the oracle answers.
* `debit`: an `unchecked` subtraction past its guard, with the frame of a position. The checked
  one closes, and so does the clause without the frame.
* `ratioTest`, `seize`: two clauses of `liquidate` that `sol_prove` leaves open.
-/
namespace Solidity.Examples.Stress.CdpVault
solc_import "Blockers.ast.json" hash 0x22eba036d3ca2b64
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
/-- error: unsolved goals case leaf1 ⊢ dl{ ∀ uint p, ∀ uint c, ∀ uint x, ∀ uint d, d = find(storage,
  positions[x].debt) ∧ c = find(storage, positions[x].collateral), { se1 := x }, { se2 := p }, { sp3 := positions[se1]
  }, { se4 := find(storage, sp3.debt) }, { se6 := se4 == 0 }, se6 = false, { se8 := find(storage, sp3.collateral) }, {
  se7 := se8 * se2 }, { se10 := find(storage, lastPrice) }, { se9 := se4 * se10 }, { se5 := se7 >= se9 }, { se5 := se5
  || false }, se5 = false, { storage := save(storage, sp3.debt, 0) } ⟹ c * p < d * find(storage, lastPrice) } -/
#guard_msgs (whitespace := lax) in
example : ⊢ dl!{ d == positions[x].debt ∧ c == positions[x].collateral → [ ratioTest(x, p); ]
    c * p < d * lastPrice } := by sol_prove
/-- error: unsolved goals case leaf1 ⊢ dl{ ∀ uint a, ∀ uint c, c = find(storage, positions[msg.sender].collateral), {
  s := 0 }, { se1 := a }, { se2 := 0 }, { sp3 := positions[msg.sender] }, { se4 := find(storage, sp3.collateral) }, {
  se2 := se1 }, { se5 := se2 > se4 }, { se2 := (se5 ? se4 : se2) }, { se6 := se4 -% se2 }, { storage := save(storage,
  sp3.collateral, se6) }, { s := se2 } ⟹ find(storage, positions[msg.sender].collateral) = c - s } -/
#guard_msgs (whitespace := lax) in
example : ⊢ dl!{ c == positions[msg.sender].collateral → [ uint s = seize(a); ]
    positions[msg.sender].collateral == c - s } := by sol_prove
end Solidity.Examples.Stress.CdpVault

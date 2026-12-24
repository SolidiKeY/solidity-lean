import Solidity.Examples.Stress.CdpVault.Contract
/-!
# CdpVault: what stopped the import or a proof, in small

`Blockers.sol` has one function for each. Not here: the time and memory of the longer functions.
* `assigned`, `declared`: the results of an external call in a tuple assignment or declaration.
* `tried`: the same call as a `try` elaborates, but `⟨ ⟩` over a `try` closes to `false`. This goal is
  not valid (the call may fail), and no precondition can say that the oracle answers.
* `debit`: an `unchecked` subtraction past its guard, with the frame of a position. `sol_auto` closes
  it with `Elab.async` off, as set here, and gave up on it with the default. The same step inside
  `repay` and `liquidate` was not closed; that failure is not reproduced here.
* `ratioTest`, `seize`: two clauses of `liquidate` that `sol_prove` leaves open. In trial runs
  `sol_auto` closed `seize` and not `ratioTest`.
-/
namespace Solidity.Examples.Stress.CdpVault
solc_import "Blockers.ast.json" hash 0x22eba036d3ca2b64
  as Solidity.Examples.Stress.CdpVault.Blockers testing
#guard (Blockers.report.filter (·.status.toStr != "elaborated")).map (fun r => (r.name, r.reason)) = [
  ("assigned", "Blockers.sol:22: " ++ refusal), ("declared", "Blockers.sol:27: " ++ refusal)]
local instance : InContract := ⟨Blockers⟩
open scoped Scoped
set_option Elab.async false
/-- error: sol_auto: no tactic closes leaf1:
  dl{ true, { se3 := find(storage, oracle) } ⟹ false } -/
#guard_msgs (whitespace := lax) in
example : ⊢ dl!{ true → ⟨ tried(); ⟩ true } := by sol_auto
/-- What does hold of `tried`: on runs that commit. -/
theorem tried_box : ⊢ dl!{ true → [ tried(); ] true } := by sol_auto
/-- The debit costs `sol_auto` a leaf search near the heartbeat limit; `sol_prove` alone closes the checked one. -/
theorem debit_spec : ⊢ spec!{ debit } := by sol_auto
theorem checkedDebit_spec : ⊢ spec!{ checkedDebit } := by sol_prove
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

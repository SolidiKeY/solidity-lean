import Solidity.Calculus.CallFrames.Notation
import Solidity.Calculus.WalkSyntax
import Solidity.Calculus.Close
import Solidity.Examples.Benchmark.Tokens.ERC20Burnable

/-!
# `burnFrom` of the ERC20Burnable benchmark, two effectful calls

`burnFrom` spends the caller's allowance, then burns.  `_spendAllowance`
writes `_allowances[owner][spender]` only, so `_burn` still finds the balance
the caller knew: without that frame the balance `_burn` checks would be any.
-/

namespace Solidity.Examples.CallFrames.BurnFrom

open Solidity.CallFrames
open scoped Scoped

local instance : InContract := ⟨Benchmark.Tokens.ERC20Burnable.ERC20Burnable⟩

/-- A successful `burnFrom(account, amount)` burns no more than `account` had
before it. -/
theorem burnFrom_funds : ⊨ᶠ dl!{ _balances[account] == b →
    [ burnFrom(account, amount); ] amount <= b } := by
  iterate 8 sol_step
  core_contract_frame
    locs![address owner, address spender, uint amount | _allowances[owner][spender]]
    keep (_balances[account]) cdlIn![uint o, uint s, uint v]{ true }
    cdlIn![uint o, uint s, uint v, old, oldNet]{ true }
  case hc =>
    sol_symex
    sol_close
  case pre =>
    sol_symex
    sol_close
  case post =>
    iterate 7 sol_step
    core_contract_frame locs![address account, uint amount | _balances[account], _totalSupply]
      keep (\nothing) cdlIn![uint a, uint v]{ true }
      cdlIn![uint a, uint v, old, oldNet]{ v <= find(old, _balances[a]) }
    case hc =>
      sol_symex
      sol_close
    case pre =>
      sol_symex
      sol_close
    case post =>
      sol_symex
      sol_close_unwrap
      sol_close_reads_all

/-- info: 'Solidity.Examples.CallFrames.BurnFrom.burnFrom_funds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms burnFrom_funds

end Solidity.Examples.CallFrames.BurnFrom

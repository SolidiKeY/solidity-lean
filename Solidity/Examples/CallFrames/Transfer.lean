import Solidity.Calculus.CallFrames.Notation
import Solidity.Calculus.WalkSyntax
import Solidity.Calculus.Close
import Solidity.Examples.Benchmark.Tokens.ERC20Pausable

/-!
# `transfer` of the ERC20Pausable benchmark, by `_transfer`'s frame

`_transfer`'s contract here promises nothing (`ensures true`); what is left of
the caller's facts after the call comes from its frame alone, the benchmark's
`assignable _balances[holder], _balances[to]`.
-/

namespace Solidity.Examples.CallFrames.Transfer

open Solidity.CallFrames
open scoped Scoped

local instance : InContract := ⟨Benchmark.Tokens.ERC20Pausable.ERC20Pausable⟩

/-- A third party's balance: `c`, neither the sender nor `to`, has after
`transfer(to, amount)` what it had before. -/
theorem transfer_keeps : ⊨ᶠ dl!{ c != msg.sender ∧ c != to ∧ _balances[c] == b →
    [ bool ok = transfer(to, amount); ] _balances[c] == b } := by
  iterate 10 sol_step
  core_contract_frame
    locs![address holder, address to, uint amount | _balances[holder], _balances[to]]
    keep (_balances[c]) cdlIn![uint h, uint t, uint v]{ true }
    cdlIn![uint h, uint t, uint v, old, oldNet]{ true }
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

/-- info: 'Solidity.Examples.CallFrames.Transfer.transfer_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms transfer_keeps

end Solidity.Examples.CallFrames.Transfer

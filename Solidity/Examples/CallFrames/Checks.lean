import Solidity.Calculus.CallFrames.Notation
import Solidity.Calculus.WalkSyntax
import Solidity.Calculus.Close
import Solidity.Calculus.Surface
import Solidity.Calculus.Closers
import Solidity.Tools.Counterexample

/-!
# Location sets, checked and refused

One small contract: its `assignable` and `reads` locations written with
`locs![…]`, a callee checked against each, one refused and its claim refuted.
-/

namespace Solidity.Examples.CallFrames.Checks

open Solidity.CallFrames

/-- `credit` writes one entry, `creditAll` also `total`; `quote` reads. -/
def Bank : Contract := contract!{
  uint total;
  uint fee;
  mapping(address => uint) balances;
  function credit(address to, uint v) { balances[to] = v; }
  function creditAll(address to, uint v) { balances[to] = v; total = v; }
  function quote(address a) returns (uint) { return balances[a] + fee; }
}

local instance : InContract := ⟨Bank⟩

open scoped Scoped

/-! ## Writing and printing -/

/-- info: "balances[to], total, balances[*], balances[msg.sender]" -/
#guard_msgs in
#eval LocSet.str ["v", "to"]
  locs![address to, uint v | balances[to], total, balances[*], balances[msg.sender]]

/-- error: a key is a local, a literal or a value of the environment, not who -/
#guard_msgs in
#check locs![address to | balances[who]]

/-- error: unknown state variable supply -/
#guard_msgs in
#check locs![address to | supply]

/-- error: a key of another type is expected here -/
#guard_msgs in
#check locs![bool b | balances[b]]

/-! ## `assignable` -/

/-- `credit` writes only `balances[to]`. -/
theorem credit_assigns : assigns (rs := []) locs![address to, uint v | balances[to]]
    (callee% (dl!{ [ credit(a, 4); ] true })) = true := by rfl

/-- `creditAll` is refused at `balances[to]`: it writes `total`. -/
theorem creditAll_refused : assigns (rs := []) locs![address to, uint v | balances[to]]
    (callee% (dl!{ [ creditAll(a, 4); ] true })) = false := by rfl

/--
error: core_contract_frame: the callee may write outside its frame, assignable balances[se1]
-/
#guard_msgs in
example : ⊨ᶠ dl!{ total == 0 → [ creditAll(to, 4); ] total == 0 } := by
  core_contract_frame locs![address to, uint v | balances[to]]
    keep (total) cdlIn![uint a, uint v]{ true } cdlIn![uint a, uint v, old, oldNet]{ true }

/-- What the refused frame would prove is false: `creditAll(to, 4);` leaves
`total` at `4`. -/
theorem creditAll_refuted : ¬ (⊨ᶠ dl!{ total == 0 → [ creditAll(to, 4); ] total == 0 }) := by
  sol_refute

/-- With `total` in the frame `creditAll` is checked, and `total` is no
longer a location to keep. -/
theorem creditAll_assigns : assigns (rs := []) locs![address to, uint v | balances[to], total]
    (callee% (dl!{ [ creditAll(a, 4); ] true })) = true := by rfl

/-- error: core_contract_frame: a location the frame covers, or not a word or an array -/
#guard_msgs in
example : ⊨ᶠ dl!{ total == 0 → [ creditAll(to, 4); ] total == 0 } := by
  core_contract_frame locs![address to, uint v | balances[to], total]
    keep (total) cdlIn![uint a, uint v]{ true } cdlIn![uint a, uint v, old, oldNet]{ true }

/-! ## `reads` -/

/-- `quote` reads `balances[a]` and `fee`. -/
theorem quote_reads : reads (rs := [.val .uint]) locs![address a | balances[a], fee]
    (callee% (dl!{ [ r = quote(a); ] true })) = true := by rfl

/-- `quote` is refused at `balances[a]` alone: it reads `fee`. -/
theorem quote_refused : reads (rs := [.val .uint]) locs![address a | balances[a]]
    (callee% (dl!{ [ r = quote(a); ] true })) = false := by rfl

/-- A write of `total` is apart from what `quote` reads, so `quote` runs the
same after it (`reads_framed`); one of `balances[*]` is not. -/
theorem total_apart :
    LocSet.disjoint locs![address a | total] locs![address a | balances[a], fee] = true ∧
    LocSet.disjoint locs![address a | balances[*]] locs![address a | balances[a], fee] = false :=
  ⟨rfl, rfl⟩

/-! ## A call in a branch -/

/-- The call is in one branch of an `if`; `total` is kept over it. -/
theorem branch_keeps : ⊨ᶠ dl!{ total == 0 →
    [ if (fee == 0) { credit(to, 4); } else { fee = 1; }; ] total == 0 } := by
  iterate 7 sol_step
  core_contract_split
  · core_contract_frame locs![address to, uint v | balances[to]]
      keep (total) cdlIn![uint a, uint v]{ true } cdlIn![uint a, uint v, old, oldNet]{ true }
    case hc => sol_symex; sol_close
    case pre => sol_symex; sol_close
    case post => sol_symex; sol_close
  · sol_symex
    sol_close

end Solidity.Examples.CallFrames.Checks

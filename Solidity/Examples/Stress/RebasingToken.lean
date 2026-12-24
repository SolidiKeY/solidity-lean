import Solidity.Examples.Stress.RebasingToken.Allowance
import Solidity.Examples.Stress.RebasingToken.Shares
import Solidity.Examples.Stress.RebasingToken.Transfer
import Solidity.Examples.Stress.RebasingToken.TransferFrom

/-!
# Stress test: a rebasing token that stores shares

`RebasingToken/RebasingToken.sol` keeps shares; a balance is `sharesOf[a] * index / ONE`, and
`rebase` moves every balance by writing `index`. `RebasingToken/Contract.lean` reads it through
`contract!`, not the solc JSON import, because `spec!` and `dl!` read its functions and clauses
by name. Changes for that: `1e18` is `10 ** 18`, `//` comments are gone, parameters named `from`
are renamed, `if (c) revert E();` has braces, and `_moveShares` stands before its callers. The
checks below show each refusal, then the form accepted, and then on a minimal contract each specification the automation leaves open,
followed by the weaker one it proves. Not proved here: that a call moving shares succeeds, and
that `sum(sharesOf) == totalShares` is kept, which is not a clause but needs `MappingSum`.
-/
namespace Solidity.Examples.Stress.RebasingToken
open scoped Scoped
/-- Does the grammar refuse `text`? -/
def refused (cat : Lean.Name) (text : String) : Lean.CoreM Bool :=
  return (Lean.Parser.runParserCategory (← Lean.getEnv) cat text).toOption.isNone
/-- info: [true, false, true, false, true, false, true, false, true, true] -/
#guard_msgs in #eval [(`sol_expr, "1e18"), (`sol_expr, "10 ** 18"),
  (`sol_stmt, "if (c) revert E();"), (`sol_stmt, "if (c) { revert E(); }"),
  (`sol_expr, "x // note\n + y"), (`sol_expr, "x + y"),
  (`sol_member, "event E(address from);"), (`sol_member, "event E(address sender);"),
  (`spec_expr, "\\sum address a; s[a]"), (`spec_expr, "a -% b")].mapM fun (c, t) => refused c t

def Gaps : Contract := contract!{
  string name; uint256 constant ONE = 10; uint256 t; uint256 i;
  mapping(address => uint256) s; mapping(address => mapping(address => uint256)) al;
  function debit(uint256 x) external { uint256 h = s[msg.sender]; if (h < x) { revert(); } unchecked { s[msg.sender] = h - x; } }
  function burn(uint256 x) external { unchecked { s[msg.sender] -= x; t -= x; } }
  function value(address a) external view returns (uint256) { return s[a] * i / t; }
  ensures \forall address a; \forall address c; a != msg.sender || c != b -> al[a][c] == \old(al[a][c]);
  function allow(address b, uint256 x) external { al[msg.sender][b] = x; }
  ensures t == v; assignable t;
  function set(uint256 v) external { t = v; }
  function early(uint256 v) external { late(v); }
  function late(uint256 v) internal { t = v; } }
local instance : InContract := ⟨Gaps⟩
/-- error: Solidity elaboration failed: late is not a function declared before this one -/
#guard_msgs in #check dl!{ [ early(v); ] true }
/-- `sol_prove` leaves the formula open. -/
local macro "leaves_open " f:term : command => `(example : True := by
  fail_if_success (have : ⊢ $f := by solve | sol_prove)
  trivial)
/-! The exact effect of an unchecked write, and its guard, against the wrapping effect and the revert. -/
leaves_open dl!{ s[msg.sender] = s0 → [ debit(x); ] s[msg.sender] = s0 - x }
leaves_open dl!{ s[msg.sender] = s0 → [ debit(x); ] s0 >= x }
example : ⊢ dl!{ s[msg.sender] = s0 ∧ s1 = s0 -% x → [ debit(x); ] s[msg.sender] = s1 } := by sol_prove
example : ⊢ dl!{ s[msg.sender] = s0 ∧ s0 < x → [ debit(x); ] false } := by sol_prove
/-! Two wrapping effects at once, against one. -/
leaves_open dl!{ s[msg.sender] = s0 ∧ s1 = s0 -% x ∧ t = t0 ∧ t1 = t0 -% x → [ burn(x); ] s[msg.sender] = s1 ∧ t = t1 }
example : ⊢ dl!{ t = t0 ∧ t1 = t0 -% x → [ burn(x); ] t = t1 } := by sol_prove
/-! A frame guarded by a disjunction of keys, against one key. -/
leaves_open spec!{ allow }
example : ⊢ dl!{ al[a][c] = l ∧ c != b → [ allow(b, x); ] al[a][c] = l } := by sol_prove
/-! An `assignable` frame beside a `string`, against the clause without the frame. -/
leaves_open spec!{ set }
example : ⊢ dl!{ [ set(v); ] t == v } := by sol_prove
/-! Success of a product divided by a word, against its value when it succeeds. -/
leaves_open dl!{ msg.value == 0 ∧ s[a] = s0 ∧ i = n ∧ t = w ∧ w != 0 ∧ p = s0 * n → ⟨ uint256 r = value(a); ⟩ true }
example : ⊢ dl!{ s[a] = s0 ∧ i = n ∧ t = w ∧ q = s0 * n / w → [ uint256 r = value(a); ] r = q } := by sol_prove
/-! A constant is a stored word: its value is not known, only that it is kept. -/
leaves_open dl!{ [ set(v); ] ONE == 10 }
example : ⊢ dl!{ ONE = u → [ set(v); ] ONE = u } := by sol_prove
/-! Events are dropped: contracts that emit different ones are equal, so no formula tells them apart. -/
example : (contract!{ event E(uint256 x); event F(uint256 x); function f(uint256 x) external { emit E(x); } } : Contract) =
    contract!{ event E(uint256 x); event F(uint256 x); function f(uint256 x) external { emit F(x); } } := rfl
/-- info: 'Solidity.Examples.Stress.RebasingToken.approve_sets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms approve_sets
/-- info: 'Solidity.Examples.Stress.RebasingToken.burnShares_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms burnShares_total
/-- info: 'Solidity.Examples.Stress.RebasingToken.transfer_credits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms transfer_credits
/-- info: 'Solidity.Examples.Stress.RebasingToken.transferFrom_allowance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms transferFrom_allowance
/-- info: 'Solidity.Examples.Stress.RebasingToken.transferFrom_self_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms transferFrom_self_finite
end Solidity.Examples.Stress.RebasingToken

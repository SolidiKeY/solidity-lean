import Solidity.Examples.Benchmark.Tokens.SolmateERC20
import Solidity.Calculus.LeafExport.Tactic

/-!
# Solmate ERC20 leaves closed as plain Lean goals

`Examples/Benchmark/Tokens/SolmateERC20.lean` leaves its five full
obligations unknown: guarded two-key allowance frames and unchecked `+%`/`-%`
updates, outside the closer's fragment.  After `sol_prove`, `sol_export`
(`Calculus/LeafExport/Tactic.lean`) reads each leaf as a goal over `Int` and
functions `Int → Int`, `Int → Int → Int` (each mapping before and after each
write, the write's frame as a disequality of keys, the unchecked result as
`% 2^256`), and `sol_plain` splits it into its conjuncts, each closed by
`omega` or `grind`.  Back to the calculus through `sol_leaf_keep`
(`Proves.closeValid`, that is `Proves.closeHolds`).

A leaf whose export and proof do not fit one declaration's heartbeats is
split in two: `transferPlain` exports the leaf and hands back its plain
statement, and `transfer_plain` proves that statement.
`transferFrom` stays unknown: its evaluation alone (`sol_close_eval`) passes
a declaration's heartbeats.
-/
namespace Solidity.Examples.Benchmark.LeafExport.SolmateERC20

open Solidity.Examples.Benchmark.Tokens.SolmateERC20

local instance : InContract := ⟨SolmateERC20⟩
open scoped Scoped

/-- The full `approve` obligation:
```solidity
ensures \result && allowance[msg.sender][spender] == amount;
ensures totalSupply == \old(totalSupply);
ensures \forall address a; balanceOf[a] == \old(balanceOf[a]);
assignable allowance[msg.sender][spender];
function approve(address spender, uint amount) returns (bool) {
  allowance[msg.sender][spender] = amount;
  return true;
}
``` -/
theorem approve_proved : ⊢ approve_obligation := by
  sol_prove
  all_goals sol_export
  all_goals sol_plain

/-- `_mint`'s walk (`function _mint(address to, uint amount)`), its one leaf handed back. -/
def mintLeaves : (L : Prop) ×' (L → ⊢ mint_obligation) := by
  apply PSigma.mk; intro l
  sol_prove
  case leaf1 => sol_leaf_keep; exact l

/-- `_mint`'s leaf: `totalSupply += amount; unchecked { balanceOf[to] += amount; }`,
the checked supply addition and the unchecked credit. -/
theorem mint_leaf : mintLeaves.1 := by
  show Fml.Valid _
  sol_export
  sol_plain

/-- The full `_mint` obligation:
```solidity
ensures totalSupply == \old(totalSupply) + amount;
ensures \old(balanceOf[to]) <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - amount -> balanceOf[to] == \old(balanceOf[to]) + amount;
ensures \old(balanceOf[to]) > 115792089237316195423570985008687907853269984665640564039457584007913129639935 - amount -> balanceOf[to] == \old(balanceOf[to]) - (115792089237316195423570985008687907853269984665640564039457584007913129639935 - amount) - 1;
ensures \forall address a; a != to -> balanceOf[a] == \old(balanceOf[a]);
assignable totalSupply, balanceOf[to];
function _mint(address to, uint amount) {
  totalSupply += amount;
  unchecked { balanceOf[to] += amount; }
}
``` -/
theorem mint_proved : ⊢ mint_obligation := mintLeaves.2 mint_leaf

/-- `_burn`'s walk (`function _burn(address holder, uint amount)`), its one leaf handed back. -/
def burnLeaves : (L : Prop) ×' (L → ⊢ burn_obligation) := by
  apply PSigma.mk; intro l
  sol_prove
  case leaf1 => sol_leaf_keep; exact l

/-- `_burn`'s leaf: `balanceOf[holder] -= amount; unchecked { totalSupply -= amount; }`,
the checked debit and the unchecked supply subtraction. -/
theorem burn_leaf : burnLeaves.1 := by
  show Fml.Valid _
  sol_export
  sol_plain

/-- The full `_burn` obligation:
```solidity
ensures \old(balanceOf[holder]) >= amount && balanceOf[holder] == \old(balanceOf[holder]) - amount;
ensures \old(totalSupply) >= amount -> totalSupply == \old(totalSupply) - amount;
ensures \old(totalSupply) < amount -> totalSupply == 115792089237316195423570985008687907853269984665640564039457584007913129639935 - (amount - \old(totalSupply)) + 1;
ensures \forall address a; a != holder -> balanceOf[a] == \old(balanceOf[a]);
assignable balanceOf[holder], totalSupply;
function _burn(address holder, uint amount) {
  balanceOf[holder] -= amount;
  unchecked { totalSupply -= amount; }
}
``` -/
theorem burn_proved : ⊢ burn_obligation := burnLeaves.2 burn_leaf

/-- `transfer`'s walk (`function transfer(address to, uint amount)`), its one leaf handed back. -/
def transferLeaves : (L : Prop) ×' (L → ⊢ transfer_obligation) := by
  apply PSigma.mk; intro l
  sol_prove
  case leaf1 => sol_leaf_keep; exact l

/-- `transfer`'s leaf (`balanceOf[msg.sender] -= amount; unchecked { balanceOf[to] += amount; }`)
exported, its plain statement handed back: exporting and closing it in one
declaration exceeds one declaration's heartbeat budget. -/
def transferPlain : (P : Prop) ×' (P → transferLeaves.1) := by
  apply PSigma.mk; intro p
  show Fml.Valid _
  sol_export_into p

/-- The exported `transfer` leaf, over `Int` and `balanceOf` as a function
`Int → Int`: each conjunct by `omega` or `grind`. -/
theorem transfer_plain : transferPlain.1 := by
  unfold transferPlain; dsimp only
  sol_plain

/-- `transfer`'s leaf, from its plain statement. -/
theorem transfer_leaf : transferLeaves.1 := transferPlain.2 transfer_plain

/-- The full `transfer` obligation:
```solidity
ensures \result && totalSupply == \old(totalSupply) && \old(balanceOf[msg.sender]) >= amount;
ensures msg.sender != to -> balanceOf[msg.sender] == \old(balanceOf[msg.sender]) - amount;
ensures msg.sender != to && \old(balanceOf[to]) <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - amount -> balanceOf[to] == \old(balanceOf[to]) + amount;
ensures msg.sender != to && \old(balanceOf[to]) > 115792089237316195423570985008687907853269984665640564039457584007913129639935 - amount -> balanceOf[to] == \old(balanceOf[to]) - (115792089237316195423570985008687907853269984665640564039457584007913129639935 - amount) - 1;
ensures msg.sender == to -> balanceOf[to] == \old(balanceOf[to]);
ensures \forall address a; a != msg.sender && a != to -> balanceOf[a] == \old(balanceOf[a]);
assignable balanceOf[msg.sender], balanceOf[to];
function transfer(address to, uint amount) returns (bool) {
  balanceOf[msg.sender] -= amount;
  unchecked { balanceOf[to] += amount; }
  return true;
}
``` -/
theorem transfer_proved : ⊢ transfer_obligation := transferLeaves.2 transfer_leaf

end Solidity.Examples.Benchmark.LeafExport.SolmateERC20

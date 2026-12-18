import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.DecideComplete
import Solidity.Calculus.SurfaceSpec
import Solidity.Calculus.Surface
import Solidity.Calculus.Closers

/-!
# Solmate ERC20 accounting

Source: <https://raw.githubusercontent.com/transmissions11/solmate/89365b880c4f3c786bdd453d4b8e8fe410344a69/src/tokens/ERC20.sol>.
The five accounting functions keep the published bodies, including the checked
debit and unchecked credit, and the infinite-allowance shortcut of transferFrom.
Events, metadata, the constructor that only sets metadata, and the EIP-2612
permit/domain-separator code (ecrecover, chain id) are omitted.

The unchecked credits cannot wrap in storage reachable from zero-initialized
balances (every balance is at most totalSupply). The separate sum specification
and proof in `Examples/Goals/SumInvariants.lean` establish conservation on
committed runs. The obligations below still cover both word cases of each
unchecked operation for arbitrary typed stores.
Verdicts are on the declarations below: a `theorem` is proved by sol_prove,
a `def` keeps the full obligation as UNKNOWN.
-/
namespace Solidity.Examples.Benchmark.Tokens.SolmateERC20

def SolmateERC20 : Contract := contract!{
  uint totalSupply;
  mapping(address => uint) balanceOf;
  mapping(address => mapping(address => uint)) allowance;

  ensures \result && allowance[msg.sender][spender] == amount;
  ensures totalSupply == \old(totalSupply);
  ensures \forall address a; balanceOf[a] == \old(balanceOf[a]);
  assignable allowance[msg.sender][spender];
  function approve(address spender, uint amount) returns (bool) {
    allowance[msg.sender][spender] = amount;
    return true;
  }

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

  ensures \result && totalSupply == \old(totalSupply) && \old(balanceOf[holder]) >= amount;
  ensures \old(allowance[holder][msg.sender]) == 115792089237316195423570985008687907853269984665640564039457584007913129639935 -> allowance[holder][msg.sender] == 115792089237316195423570985008687907853269984665640564039457584007913129639935;
  ensures \old(allowance[holder][msg.sender]) != 115792089237316195423570985008687907853269984665640564039457584007913129639935 -> \old(allowance[holder][msg.sender]) >= amount && allowance[holder][msg.sender] == \old(allowance[holder][msg.sender]) - amount;
  ensures holder != to -> balanceOf[holder] == \old(balanceOf[holder]) - amount;
  ensures holder != to && \old(balanceOf[to]) <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - amount -> balanceOf[to] == \old(balanceOf[to]) + amount;
  ensures holder != to && \old(balanceOf[to]) > 115792089237316195423570985008687907853269984665640564039457584007913129639935 - amount -> balanceOf[to] == \old(balanceOf[to]) - (115792089237316195423570985008687907853269984665640564039457584007913129639935 - amount) - 1;
  ensures holder == to -> balanceOf[to] == \old(balanceOf[to]);
  ensures \forall address a; a != holder && a != to -> balanceOf[a] == \old(balanceOf[a]);
  assignable allowance[holder][msg.sender], balanceOf[holder], balanceOf[to];
  function transferFrom(address holder, address to, uint amount) returns (bool) {
    uint allowed = allowance[holder][msg.sender];
    if (allowed != 115792089237316195423570985008687907853269984665640564039457584007913129639935) { allowance[holder][msg.sender] = allowed - amount; }
    balanceOf[holder] -= amount;
    unchecked { balanceOf[to] += amount; }
    return true;
  }

  ensures totalSupply == \old(totalSupply) + amount;
  ensures \old(balanceOf[to]) <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - amount -> balanceOf[to] == \old(balanceOf[to]) + amount;
  ensures \old(balanceOf[to]) > 115792089237316195423570985008687907853269984665640564039457584007913129639935 - amount -> balanceOf[to] == \old(balanceOf[to]) - (115792089237316195423570985008687907853269984665640564039457584007913129639935 - amount) - 1;
  ensures \forall address a; a != to -> balanceOf[a] == \old(balanceOf[a]);
  assignable totalSupply, balanceOf[to];
  function _mint(address to, uint amount) {
    totalSupply += amount;
    unchecked { balanceOf[to] += amount; }
  }

  ensures \old(balanceOf[holder]) >= amount && balanceOf[holder] == \old(balanceOf[holder]) - amount;
  ensures \old(totalSupply) >= amount -> totalSupply == \old(totalSupply) - amount;
  ensures \old(totalSupply) < amount -> totalSupply == 115792089237316195423570985008687907853269984665640564039457584007913129639935 - (amount - \old(totalSupply)) + 1;
  ensures \forall address a; a != holder -> balanceOf[a] == \old(balanceOf[a]);
  assignable balanceOf[holder], totalSupply;
  function _burn(address holder, uint amount) {
    balanceOf[holder] -= amount;
    unchecked { totalSupply -= amount; }
  }
}
local instance : InContract := ⟨SolmateERC20⟩
open scoped Scoped

/-- UNKNOWN: result, written slot and the guarded two-key allowance frame
(save-read through `allowance[k1][k2]` under `¬(k1 = msg.sender ∧ k2 = spender)`). -/
def approve_obligation := spec!{ approve }
/-- UNKNOWN: checked debit then unchecked credit; `+%` piecewise normalization and frame. -/
def transfer_obligation := spec!{ transfer }
/-- UNKNOWN: finite/infinite allowance split, two-key frame and `+%` normalization. -/
def transferFrom_obligation := spec!{ transferFrom }
/-- UNKNOWN: checked supply addition, unchecked `+%` credit and frame. -/
def mint_obligation := spec!{ _mint }
/-- UNKNOWN: checked debit, unchecked `-%` supply and frame. -/
def burn_obligation := spec!{ _burn }

/-- Component only: approve returns true and writes the allowance slot. -/
theorem approve_writtenSlot : ⊢ dl!{ [ bool ok = approve(spender, amount); ]
    ok == true && allowance[msg.sender][spender] == amount } := by
  sol_prove

end Solidity.Examples.Benchmark.Tokens.SolmateERC20

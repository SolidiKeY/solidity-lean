import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.DecideComplete
import Solidity.Calculus.SurfaceSpec
import Solidity.Calculus.Surface
import Solidity.Calculus.Closers

/-!
# Hardhat tutorial Token

Source: <https://raw.githubusercontent.com/NomicFoundation/hardhat-boilerplate/638fd58ec882990d3b654d45e37907eb15695bd2/contracts/Token.sol>.
The constructor, transfer and balanceOf bodies are the published ones. The
name/symbol strings, the Transfer event and the console.log debugging call are
omitted; the totalSupply initializer is written as the first constructor
statement (its Solidity evaluation order).

Natural specification: deployment gives the whole fixed supply to the deployer
and nothing to anyone else; a transfer needs funds, moves exactly amount between
two distinct accounts, is the identity for a self-transfer, and changes neither
any other balance nor the supply or owner. Supply = sum of balances is not
expressible (no finite-support mapping sum) and stays UNKNOWN. Its two-account
corollary `balances[msg.sender] + balances[to]` is unchanged for distinct
accounts follows arithmetically from the proved exact debit/credit clause, but
as an extra ensures clause it leaves sol_prove stuck (a sum of two reads of
the twice-saved mapping), so it is recorded here as UNKNOWN for the closer and
is not part of the proved contract.
Verdicts are on the declarations below.
-/
namespace Solidity.Examples.Benchmark.Tokens.HardhatToken

def HardhatToken : Contract := contract!{
  uint totalSupply;
  address owner;
  mapping(address => uint) balances;

  ensures totalSupply == 1000000 && owner == msg.sender && balances[msg.sender] == 1000000;
  ensures \forall address a; a != msg.sender -> balances[a] == 0;
  constructor() {
    totalSupply = 1000000;
    balances[msg.sender] = totalSupply;
    owner = msg.sender;
  }

  ensures \old(balances[msg.sender]) >= amount;
  ensures msg.sender != to -> balances[msg.sender] == \old(balances[msg.sender]) - amount && balances[to] == \old(balances[to]) + amount;
  ensures msg.sender == to -> balances[msg.sender] == \old(balances[msg.sender]);
  ensures \forall address a; a != msg.sender && a != to -> balances[a] == \old(balances[a]);
  assignable balances[msg.sender], balances[to];
  function transfer(address to, uint amount) {
    require(balances[msg.sender] >= amount);
    balances[msg.sender] -= amount;
    balances[to] += amount;
  }

  ensures \result == balances[account];
  assignable \nothing;
  function balanceOf(address account) returns (uint) {
    return balances[account];
  }
}
local instance : InContract := ⟨HardhatToken⟩
open scoped Scoped

/-- PROVED: the deployer receives the whole supply, everyone else nothing. -/
theorem constructor_obligation : ⊢ spec!{ constructor } := by
  sol_prove
/-- PROVED: funds guard, exact debit/credit, self-transfer and frame. -/
theorem transfer_obligation : ⊢ spec!{ transfer } := by
  sol_prove
/-- PROVED: balance getter and full storage frame. -/
theorem balanceOf_obligation : ⊢ spec!{ balanceOf } := by
  sol_prove

end Solidity.Examples.Benchmark.Tokens.HardhatToken

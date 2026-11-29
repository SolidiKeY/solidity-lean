import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.DecideComplete
import Solidity.Calculus.SurfaceSpec
import Solidity.Calculus.Surface
import Solidity.Calculus.Closers

/-!
# OpenZeppelin ERC20Pausable

Sources (OpenZeppelin 4.9.6, commit dc44c9f1a4c3b10af99492eed84f83ed244203f6):
<https://raw.githubusercontent.com/OpenZeppelin/openzeppelin-contracts/dc44c9f1a4c3b10af99492eed84f83ed244203f6/contracts/token/ERC20/extensions/ERC20Pausable.sol>,
and the same commit's `contracts/security/Pausable.sol` and
`contracts/token/ERC20/ERC20.sol`.
Inheritance is flattened: the Pausable state machine, the overriding
_beforeTokenTransfer hook and the base _transfer/transfer bodies (unchecked
debit after the funds check, unchecked credit) are kept. Events, _msgSender
(read as msg.sender), the empty base hooks, metadata, allowances and mint/burn
(see ERC20, ERC20Capped, ERC20Burnable) are omitted. The parameter `from` is
spelled `holder`.

Natural specification: pause/unpause toggle the flag only from the opposite
state; a successful transfer happened while not paused, between nonzero
addresses, with funds, and has the exact word effect of the base transfer
without touching the flag. The unchecked credit cannot wrap in reachable
storage, but that needs the inexpressible supply-sum invariant, so both word
cases are specified. Verdicts are on the declarations below.
-/
namespace Solidity.Examples.Benchmark.Tokens.ERC20Pausable

def ERC20Pausable : Contract := contract!{
  bool _paused;
  mapping(address => uint) _balances;

  ensures _paused == false;
  constructor() { _paused = false; }
  modifier whenNotPaused() { _requireNotPaused(); _; }
  modifier whenPaused() { _requirePaused(); _; }
  ensures \result == _paused;
  assignable \nothing;
  function paused() returns (bool) { return _paused; }
  ensures _paused == false;
  assignable \nothing;
  function _requireNotPaused() { require(!paused()); }
  ensures _paused == true;
  assignable \nothing;
  function _requirePaused() { require(paused()); }
  ensures \old(_paused) == false && _paused == true;
  assignable _paused;
  function _pause() whenNotPaused { _paused = true; }
  ensures \old(_paused) == true && _paused == false;
  assignable _paused;
  function _unpause() whenPaused { _paused = false; }

  ensures _paused == false;
  assignable \nothing;
  function _beforeTokenTransfer(address holder, address to, uint amount) {
    require(!paused());
  }

  ensures _paused == false && holder != address(0) && to != address(0) && \old(_balances[holder]) >= amount;
  ensures holder != to -> _balances[holder] == \old(_balances[holder]) - amount;
  ensures holder != to && \old(_balances[to]) <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - amount -> _balances[to] == \old(_balances[to]) + amount;
  ensures holder != to && \old(_balances[to]) > 115792089237316195423570985008687907853269984665640564039457584007913129639935 - amount -> _balances[to] == \old(_balances[to]) - (115792089237316195423570985008687907853269984665640564039457584007913129639935 - amount) - 1;
  ensures holder == to -> _balances[to] == \old(_balances[to]);
  assignable _balances[holder], _balances[to];
  function _transfer(address holder, address to, uint amount) {
    require(holder != address(0));
    require(to != address(0));
    _beforeTokenTransfer(holder, to, amount);
    uint fromBalance = _balances[holder];
    require(fromBalance >= amount);
    unchecked {
      _balances[holder] = fromBalance - amount;
      _balances[to] += amount;
    }
  }

  ensures \result && _paused == false && msg.sender != address(0) && to != address(0) && \old(_balances[msg.sender]) >= amount;
  ensures msg.sender != to -> _balances[msg.sender] == \old(_balances[msg.sender]) - amount;
  ensures msg.sender != to && \old(_balances[to]) <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - amount -> _balances[to] == \old(_balances[to]) + amount;
  ensures msg.sender != to && \old(_balances[to]) > 115792089237316195423570985008687907853269984665640564039457584007913129639935 - amount -> _balances[to] == \old(_balances[to]) - (115792089237316195423570985008687907853269984665640564039457584007913129639935 - amount) - 1;
  ensures msg.sender == to -> _balances[to] == \old(_balances[to]);
  assignable _balances[msg.sender], _balances[to];
  function transfer(address to, uint amount) returns (bool) {
    address owner = msg.sender;
    _transfer(owner, to, amount);
    return true;
  }
}
local instance : InContract := ⟨ERC20Pausable⟩
open scoped Scoped

/-- PROVED: deployment starts unpaused. -/
theorem constructor_obligation : ⊢ spec!{ constructor } := by
  sol_prove
/-- PROVED: flag getter and frame. -/
theorem paused_obligation : ⊢ spec!{ paused } := by
  sol_prove
/-- PROVED: returns only when not paused, changing nothing. -/
theorem requireNotPaused_obligation : ⊢ spec!{ _requireNotPaused } := by
  sol_prove
/-- PROVED: returns only when paused, changing nothing. -/
theorem requirePaused_obligation : ⊢ spec!{ _requirePaused } := by
  sol_prove
/-- PROVED: pause only from the unpaused state; balances framed. -/
theorem pause_obligation : ⊢ spec!{ _pause } := by
  sol_prove
/-- PROVED: unpause only from the paused state; balances framed. -/
theorem unpause_obligation : ⊢ spec!{ _unpause } := by
  sol_prove
/-- PROVED: the overriding hook returns only when not paused. -/
theorem hook_obligation : ⊢ spec!{ _beforeTokenTransfer } := by
  sol_prove
/-- UNKNOWN: exact word effect of the unchecked debit/credit (`-%`, `+%`) and frame. -/
def transferCore_obligation := spec!{ _transfer }
/-- UNKNOWN: same clauses through the public wrapper. -/
def transfer_obligation := spec!{ transfer }
/-- Component only: no successful transfer while paused. -/
theorem transfer_notPaused : ⊢ dl!{ [ bool ok = transfer(to, amount); ]
    (ok == true ∧ _paused == false) } := by
  sol_prove

end Solidity.Examples.Benchmark.Tokens.ERC20Pausable

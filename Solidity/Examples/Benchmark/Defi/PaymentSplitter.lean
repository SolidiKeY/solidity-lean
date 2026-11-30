import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.DecideComplete
import Solidity.Calculus.SurfaceSpec
import Solidity.Calculus.Surface
import Solidity.Calculus.Closers

/-!
# DeFi: Ether payment splitter

Source: OpenZeppelin Contracts v4.9.6, `finance/PaymentSplitter.sol`:
<https://github.com/OpenZeppelin/openzeppelin-contracts/blob/v4.9.6/contracts/finance/PaymentSplitter.sol>.

Changes: the Ether half only (the ERC20 overloads and their two mappings call
another contract and are omitted); events, the empty `receive()` and the
getters `totalShares()`, `shares(account)`, `payee(index)` are omitted, and
`totalReleased()`, `released(account)` are kept because `releasable` calls
them; `Address.sendValue(account, payment)` is `transfer`, this model's
payment without a recipient callback. The `unchecked` credit in `release`,
the statement order and the `require` messages are the source's.

The clauses state the pull-payment arithmetic: an account's pending payment
is its share of everything ever received less what it already took, and
`release` books and pays exactly that. After `release`, `_released[account]`
is the account's whole share of the total received, which also says the
`unchecked` credit did not wrap. `net(a)` is what `a` has paid in, so a
payment to `a` lowers it. The share clause of `release` reads the state
after the payment: for `account != this` the balance fell by what
`_totalReleased` rose, so their sum is still the total received.

Changes also: `_pendingPayment` and `_addPayee` stand before their callers
(a function is declared before it is called here), and the constructor's
loop carries an `invariant` and a `decreases` annotation.

Verdicts: `totalReleased`, `released`, `_pendingPayment`, `releasable` and
`_addPayee` proved; `release` unknown; the constructor unknown at admission.
-/
namespace Solidity.Examples.Benchmark.Defi.PaymentSplitter

def PaymentSplitter : Contract := contract!{
  uint256 private _totalShares;
  uint256 private _totalReleased;
  mapping(address => uint256) private _shares;
  mapping(address => uint256) private _released;
  address[] private _payees;
  ensures \result == totalReceived * _shares[account] / _totalShares - alreadyReleased;
  function _pendingPayment(address account, uint256 totalReceived, uint256 alreadyReleased) private view returns (uint256) {
    return (totalReceived * _shares[account]) / _totalShares - alreadyReleased;
  }
  ensures account != 0 && shares_ > 0 && \old(_shares[account]) == 0;
  ensures _shares[account] == shares_ && _totalShares == \old(_totalShares) + shares_;
  ensures _payees.length == \old(_payees.length) + 1 && _payees[_payees.length - 1] == account;
  function _addPayee(address account, uint256 shares_) private {
    require(account != address(0), "PaymentSplitter: account is the zero address");
    require(shares_ > 0, "PaymentSplitter: shares are 0");
    require(_shares[account] == 0, "PaymentSplitter: account already has shares");
    _payees.push(account);
    _shares[account] = shares_;
    _totalShares = _totalShares + shares_;
  }
  ensures \forall uint256 j; j < payees.length -> _shares[payees[j]] == shares_[j];
  ensures _payees.length == \old(_payees.length) + payees.length;
  constructor(address[] memory payees, uint256[] memory shares_) payable {
    require(payees.length == shares_.length, "PaymentSplitter: payees and shares length mismatch");
    require(payees.length > 0, "PaymentSplitter: no payees");
    /// @custom:key invariant i <= payees.length
    /// @custom:key decreases payees.length - i
    for (uint256 i = 0; i < payees.length; i++) {
      _addPayee(payees[i], shares_[i]);
    }
  }
  ensures \result == _totalReleased;
  function totalReleased() public view returns (uint256) {
    return _totalReleased;
  }
  ensures \result == _released[account];
  function released(address account) public view returns (uint256) {
    return _released[account];
  }
  ensures \result == (address(this).balance + _totalReleased) * _shares[account] / _totalShares - _released[account];
  function releasable(address account) public view returns (uint256) {
    uint256 totalReceived = address(this).balance + totalReleased();
    return _pendingPayment(account, totalReceived, released(account));
  }
  ensures \old(_shares[account]) > 0;
  ensures account != this ->
    _released[account] == (address(this).balance + _totalReleased) * _shares[account] / _totalShares;
  ensures _totalReleased - \old(_totalReleased) == _released[account] - \old(_released[account]);
  ensures _totalReleased > \old(_totalReleased);
  ensures account != this -> net(account) == \old(net(account)) - (_totalReleased - \old(_totalReleased));
  ensures account == this -> net(account) == \old(net(account));
  function release(address payable account) public {
    require(_shares[account] > 0, "PaymentSplitter: account has no shares");
    uint256 payment = releasable(account);
    require(payment != 0, "PaymentSplitter: account is not due payment");
    _totalReleased += payment;
    unchecked {
      _released[account] += payment;
    }
    account.transfer(payment);
  }
}
local instance : InContract := ⟨PaymentSplitter⟩
open scoped Scoped

/-- `totalReleased()` returns the Ether released so far. -/
theorem totalReleased_spec : ⊢ spec!{ totalReleased } := by sol_prove
/-- `released(account)` returns what the account has taken. -/
theorem released_spec : ⊢ spec!{ released } := by sol_prove
/-- `_pendingPayment`: the account's share of the total, less what it took. -/
theorem _pendingPayment_spec : ⊢ spec!{ _pendingPayment } := by sol_prove
/-- `releasable(account)`: the pending payment against balance plus released. -/
theorem releasable_spec : ⊢ spec!{ releasable } := by sol_prove
/-- `_addPayee`: a new nonzero payee with positive shares is appended and counted. -/
theorem _addPayee_spec : ⊢ spec!{ _addPayee } := by sol_prove
/-- `release(account)`: books and pays the pending payment. Unknown:
`sol_auto` stops at the one leaf, after
`save(storage, _totalReleased, … + se2)`, `{ se20 := se21 +% se2 }`,
`save(storage, _released[se1], se20)` and `{ pay(se1,se2) }`, with `se2` the
inlined pending payment. Missing: `+%` read as `+` from the bound
`se21 + se2 <= (selfBalance + _totalReleased) * _shares[se1] / _totalShares`
(the checked `-` that returned), the paid `selfBalance` against that sum,
and the `oldNet` debit across the two saves. -/
def release_obligation : Fml PaymentSplitter [] := spec!{ release }

/-! The constructor is unknown at admission: its obligation does not read the
memory-array parameters (`payees`, `shares_`) its clauses and its loop name.
The clauses are the natural ones: every listed payee holds its listed shares
(a repeated payee reverts in `_addPayee`), and each is appended once. -/

/-- error: Solidity elaboration failed: unknown name payees -/
#guard_msgs in #check spec!{ constructor }

end Solidity.Examples.Benchmark.Defi.PaymentSplitter

// SPDX-License-Identifier: UNLICENSED
// Reconstructed local Lean DSL fixture; not historical original Solidity.
// Source: Solidity/Examples/Benchmark/Defi/PaymentSplitter.lean
pragma solidity 0.8.34;

// Local Contract definition PaymentSplitter at source line 39
contract PaymentSplitter {

  uint256 private _totalShares;
  uint256 private _totalReleased;
  mapping(address => uint256) private _shares;
  mapping(address => uint256) private _released;
  address[] private _payees;
// Lean specification: ensures \result == totalReceived * _shares[account] / _totalShares - alreadyReleased;
  function _pendingPayment(address account, uint256 totalReceived, uint256 alreadyReleased) private view returns (uint256) {
    return (totalReceived * _shares[account]) / _totalShares - alreadyReleased;
  }
// Lean specification: ensures account != 0 && shares_ > 0 && \old(_shares[account]) == 0;
// Lean specification: ensures _shares[account] == shares_ && _totalShares == \old(_totalShares) + shares_;
// Lean specification: ensures _payees.length == \old(_payees.length) + 1 && _payees[_payees.length - 1] == account;
  function _addPayee(address account, uint256 shares_) private {
    require(account != address(0), "PaymentSplitter: account is the zero address");
    require(shares_ > 0, "PaymentSplitter: shares are 0");
    require(_shares[account] == 0, "PaymentSplitter: account already has shares");
    _payees.push(account);
    _shares[account] = shares_;
    _totalShares = _totalShares + shares_;
  }
// Lean specification: ensures \forall uint256 j; j < payees.length -> _shares[payees[j]] == shares_[j];
// Lean specification: ensures _payees.length == \old(_payees.length) + payees.length;
  constructor(address[] memory payees, uint256[] memory shares_) payable {
    require(payees.length == shares_.length, "PaymentSplitter: payees and shares length mismatch");
    require(payees.length > 0, "PaymentSplitter: no payees");
    /// @custom:key invariant i <= payees.length
    /// @custom:key decreases payees.length - i
    for (uint256 i = 0; i < payees.length; i++) {
      _addPayee(payees[i], shares_[i]);
    }
  }
// Lean specification: ensures \result == _totalReleased;
  function totalReleased() public view returns (uint256) {
    return _totalReleased;
  }
// Lean specification: ensures \result == _released[account];
  function released(address account) public view returns (uint256) {
    return _released[account];
  }
// Lean specification: ensures \result == (address(this).balance + _totalReleased) * _shares[account] / _totalShares - _released[account];
  function releasable(address account) public view returns (uint256) {
    uint256 totalReceived = address(this).balance + totalReleased();
    return _pendingPayment(account, totalReceived, released(account));
  }
// Lean specification: ensures \old(_shares[account]) > 0;
// Lean specification: ensures account != this ->
// Lean specification: _released[account] == (address(this).balance + _totalReleased) * _shares[account] / _totalShares;
// Lean specification: ensures _totalReleased - \old(_totalReleased) == _released[account] - \old(_released[account]);
// Lean specification: ensures _totalReleased > \old(_totalReleased);
// Lean specification: ensures account != this -> net(account) == \old(net(account)) - (_totalReleased - \old(_totalReleased));
// Lean specification: ensures account == this -> net(account) == \old(net(account));
  function release(address payable account) public {
    require(_shares[account] > 0, "PaymentSplitter: account has no shares");
    uint256 payment = releasable(account);
    require(payment != 0, "PaymentSplitter: account is not due payment");
    _totalReleased += payment;
    unchecked {
      _released[account] += payment;
    }
    payable(account).transfer(payment);
  }
}

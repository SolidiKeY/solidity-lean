// SPDX-License-Identifier: UNLICENSED
// Reconstructed local Lean DSL fixture; not historical original Solidity.
// Source: Solidity/Examples/Benchmark/Patterns/TwoStepOwnership.lean
pragma solidity 0.8.34;

// Local Contract definition Unitroller at source line 25
contract Unitroller {

  enum Error { NO_ERROR, UNAUTHORIZED }
  address public admin;
  address public pendingAdmin;
  event NewPendingAdmin(address oldPendingAdmin, address newPendingAdmin);
  event NewAdmin(address oldAdmin, address newAdmin);
// Lean specification: ensures admin == msg.sender;
  constructor() {
    admin = msg.sender;
  }
// Lean specification: ensures admin == \old(admin);
// Lean specification: ensures \result == 0 -> msg.sender == admin && pendingAdmin == newPendingAdmin;
// Lean specification: ensures \result != 0 -> msg.sender != admin && pendingAdmin == \old(pendingAdmin);
  function _setPendingAdmin(address newPendingAdmin) public returns (uint) {
    if (msg.sender != admin) {
      return uint(Error.UNAUTHORIZED);
    }
    address oldPendingAdmin = pendingAdmin;
    pendingAdmin = newPendingAdmin;
    emit NewPendingAdmin(oldPendingAdmin, newPendingAdmin);
    return uint(Error.NO_ERROR);
  }
// Lean specification: ensures \result == 0 -> msg.sender == \old(pendingAdmin) && msg.sender != 0 && admin == msg.sender && pendingAdmin == 0;
// Lean specification: ensures \result != 0 -> (msg.sender != \old(pendingAdmin) || msg.sender == 0) && admin == \old(admin) && pendingAdmin == \old(pendingAdmin);
  function _acceptAdmin() public returns (uint) {
    if (msg.sender != pendingAdmin || msg.sender == address(0)) {
      return uint(Error.UNAUTHORIZED);
    }
    address oldAdmin = admin;
    address oldPendingAdmin = pendingAdmin;
    admin = pendingAdmin;
    pendingAdmin = address(0);
    emit NewAdmin(oldAdmin, admin);
    emit NewPendingAdmin(oldPendingAdmin, pendingAdmin);
    return uint(Error.NO_ERROR);
  }

  // Preparatory editor call; forwards to the retained local callable.
  function editorPerfPendingAdmin(address newPendingAdmin) public returns (uint) { return _setPendingAdmin(newPendingAdmin); }
}

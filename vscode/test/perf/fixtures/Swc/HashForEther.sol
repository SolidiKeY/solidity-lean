// SPDX-License-Identifier: UNLICENSED
// Reconstructed local Lean DSL fixture; not historical original Solidity.
// Source: Solidity/Examples/Benchmark/Swc/HashForEther.lean
pragma solidity 0.8.34;

// Local Contract definition HashForEther at source line 30
contract HashForEther {

// Lean specification: ensures msg.sender % 4294967296 == 0;
  function _sendWinnings() public {
    payable(msg.sender).transfer(address(this).balance);
  }
// Lean specification: ensures msg.sender % 4294967296 == 0;
  function withdrawWinnings() public {
    require(uint32(uint160(msg.sender)) == 0);
    _sendWinnings();
  }
}

// SPDX-License-Identifier: UNLICENSED
// Reconstructed local Lean DSL fixture; not historical original Solidity.
// Source: Solidity/Examples/Benchmark/Defi/FixedRateVault.lean
pragma solidity 0.8.34;

// Local Contract definition FixedRateVault at source line 23
contract FixedRateVault {

  uint public totalAssets;
  uint public totalSupply;
  mapping(address => uint) public shares;
// Lean specification: ensures shares[msg.sender] == \old(shares[msg.sender]) + msg.value;
// Lean specification: ensures totalAssets == \old(totalAssets) + msg.value;
// Lean specification: ensures totalSupply == \old(totalSupply) + msg.value;
  function deposit() public payable {
    shares[msg.sender] += msg.value;
    totalAssets += msg.value;
    totalSupply += msg.value;
  }
// Lean specification: ensures shares[msg.sender] == \old(shares[msg.sender]) - assets;
// Lean specification: ensures totalAssets == \old(totalAssets) - assets;
// Lean specification: ensures totalSupply == \old(totalSupply) - assets;
  function withdraw(uint assets) public {
    shares[msg.sender] -= assets;
    totalAssets -= assets;
    totalSupply -= assets;
    payable(msg.sender).transfer(assets);
  }

  // Preparatory forwarding entry point; not part of the historical source.
  function callDeposit() external payable {
    deposit();
  }
}

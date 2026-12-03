// SPDX-License-Identifier: UNLICENSED
// Reconstructed local Lean DSL fixture; not historical original Solidity.
// Source: Solidity/Examples/Benchmark/Patterns/Mutex.lean
pragma solidity 0.8.34;

// Local Contract definition EtherStore at source line 26
contract EtherStore {

  bool internal locked;
  mapping(address => uint256) public balances;
  modifier noReentrant() {
    require(!locked, "No re-entrancy");
    locked = true;
    _;
    locked = false;
  }
// Lean specification: ensures balances[msg.sender] == \old(balances[msg.sender]) + msg.value && (locked <-> \old(locked));
  function deposit() public payable {
    balances[msg.sender] += msg.value;
  }
// Lean specification: ensures !\old(locked) && !locked && \old(balances[msg.sender]) > 0 && balances[msg.sender] == 0;
// Lean specification: ensures msg.sender != this -> net(msg.sender) == \old(net(msg.sender)) - \old(balances[msg.sender]);
  function withdraw() public noReentrant {
    uint256 bal = balances[msg.sender];
    require(bal > 0);
    (bool sent,) = payable(msg.sender).call{value: bal}("");
    require(sent, "Failed to send Ether");
    balances[msg.sender] = 0;
  }
// Lean specification: ensures \result == address(this).balance;
  function getBalance() public view returns (uint256) {
    return address(this).balance;
  }

  // Preparatory editor call; forwards to the retained local callable.
  function editorPerfBalance() public view returns (uint256) { return getBalance(); }
}

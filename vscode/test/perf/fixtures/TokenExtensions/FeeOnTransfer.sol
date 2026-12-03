// SPDX-License-Identifier: UNLICENSED
// Reconstructed local Lean DSL fixture; not historical original Solidity.
// Source: Solidity/Examples/Benchmark/TokenExtensions/FeeOnTransfer.lean
pragma solidity 0.8.34;

// Local Contract definition TransferFeeToken at source line 20
contract TransferFeeToken {

  uint256 totalSupply;
  mapping(address => uint) balanceOf;
  mapping(address => mapping(address => uint)) allowance;
  uint immutable fee;
// Lean specification: ensures fee == _fee && totalSupply == _totalSupply && balanceOf[msg.sender] == _totalSupply;
  constructor(uint _totalSupply, uint _fee) {
    totalSupply = _totalSupply;
    balanceOf[msg.sender] = _totalSupply;
    fee = _fee;
  }
// Lean specification: requires balanceOf[src] >= wad;
// Lean specification: ensures \result && totalSupply == \old(totalSupply);
// Lean specification: ensures src != dst && src != address(0) && dst != address(0) -> balanceOf[src] + balanceOf[dst] + balanceOf[address(0)] == \old(balanceOf[src]) + \old(balanceOf[dst]) + \old(balanceOf[address(0)]);
// Lean specification: ensures src != dst && src != address(0) && dst != address(0) -> balanceOf[src] == \old(balanceOf[src]) - wad && balanceOf[dst] == \old(balanceOf[dst]) + (wad - fee) && balanceOf[address(0)] == \old(balanceOf[address(0)]) + fee;
// Lean specification: ensures \forall address a; a != src && a != dst && a != address(0) -> balanceOf[a] == \old(balanceOf[a]);
// Lean specification: ensures src != msg.sender && \old(allowance[src][msg.sender]) != 115792089237316195423570985008687907853269984665640564039457584007913129639935 -> allowance[src][msg.sender] == \old(allowance[src][msg.sender]) - wad;
  function transferFrom(address src, address dst, uint wad) internal returns (bool) {
    require(balanceOf[src] >= wad);
    if (src != msg.sender && allowance[src][msg.sender] != 115792089237316195423570985008687907853269984665640564039457584007913129639935) {
      require(allowance[src][msg.sender] >= wad);
      allowance[src][msg.sender] = allowance[src][msg.sender] - wad;
    }
    balanceOf[src] = balanceOf[src] - wad;
    balanceOf[dst] = balanceOf[dst] + (wad - fee);
    balanceOf[address(0)] = balanceOf[address(0)] + fee;
    return true;
  }
// Lean specification: requires balanceOf[msg.sender] >= wad;
// Lean specification: ensures \result && totalSupply == \old(totalSupply);
// Lean specification: ensures msg.sender != dst && msg.sender != address(0) && dst != address(0) -> balanceOf[msg.sender] + balanceOf[dst] + balanceOf[address(0)] == \old(balanceOf[msg.sender]) + \old(balanceOf[dst]) + \old(balanceOf[address(0)]);
// Lean specification: ensures msg.sender != dst && msg.sender != address(0) && dst != address(0) -> balanceOf[msg.sender] == \old(balanceOf[msg.sender]) - wad && balanceOf[dst] == \old(balanceOf[dst]) + (wad - fee) && balanceOf[address(0)] == \old(balanceOf[address(0)]) + fee;
// Lean specification: ensures \forall address a; a != msg.sender && a != dst && a != address(0) -> balanceOf[a] == \old(balanceOf[a]);
  function transfer(address dst, uint wad) internal returns (bool) {
    bool ok = transferFrom(msg.sender, dst, wad);
    return ok;
  }
}

// Preparatory literal-call scenario; not a verifier result or historical source.
contract TransferFeeTokenEditorLiterals is TransferFeeToken {
  constructor(uint supply, uint fee_) TransferFeeToken(supply, fee_) {}
  function transferOneForEditor(address recipient) external returns (bool) {
    return transfer(recipient, 1);
  }
}

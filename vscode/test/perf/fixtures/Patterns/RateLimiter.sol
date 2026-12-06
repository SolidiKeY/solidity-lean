// SPDX-License-Identifier: UNLICENSED
// Reconstructed local Lean DSL fixture; not historical original Solidity.
// Source: Solidity/Examples/Benchmark/Patterns/RateLimiter.lean
pragma solidity 0.8.34;

// Local Contract definition RateLimiter at source line 26
contract RateLimiter {

  uint internal period;
  uint internal limit;
  uint internal currentPeriodEnd;
  uint internal currentPeriodAmount;
// Lean specification: ensures period == _period && limit == _limit && currentPeriodEnd == block.timestamp + _period;
  constructor(uint _period, uint _limit) {
    period = _period;
    limit = _limit;
    currentPeriodEnd = block.timestamp + period;
  }
  function updatePeriod() internal {
    if (currentPeriodEnd < block.timestamp) {
      currentPeriodEnd = block.timestamp + period;
      currentPeriodAmount = 0;
    }
  }
// Lean specification: ensures currentPeriodAmount < limit && period == \old(period) && limit == \old(limit);
// Lean specification: ensures \old(currentPeriodEnd) < block.timestamp -> currentPeriodAmount == amount && currentPeriodEnd == block.timestamp + period;
// Lean specification: ensures \old(currentPeriodEnd) >= block.timestamp -> currentPeriodAmount == \old(currentPeriodAmount) + amount && currentPeriodEnd == \old(currentPeriodEnd);
// Lean specification: ensures msg.sender != this -> net(msg.sender) == \old(net(msg.sender)) - amount;
  function withdraw(uint amount) public {
    updatePeriod();
    uint totalAmount = currentPeriodAmount + amount;
    require(totalAmount >= currentPeriodAmount, "overflow");
    require(currentPeriodAmount + amount < limit, "exceeds period limit");
    currentPeriodAmount += amount;
    payable(msg.sender).transfer(amount);
  }
}

// Preparatory literal-call scenario; not a verifier result or historical source.
contract RateLimiterEditorLiterals is RateLimiter {
  constructor(uint _period, uint _limit) RateLimiter(_period, _limit) {}
  function withdrawOneForEditor() external { withdraw(1); }
}

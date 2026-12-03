// SPDX-License-Identifier: UNLICENSED
// Reconstructed local Lean DSL fixture; not historical original Solidity.
// Source: Solidity/Examples/Benchmark/Defi/StakingRewards.lean
pragma solidity 0.8.34;

// Local Contract definition StakingRewards at source line 27
contract StakingRewards {

// Lean specification: ensures supply == 0 -> \result == stored;
// Lean specification: ensures supply != 0 -> \result == stored + elapsed * rate * 1000000000000000000 / supply;
  function rewardPerToken(uint supply, uint stored, uint elapsed, uint rate)
      public pure returns (uint) {
    if (supply == 0) { return stored; }
    return stored + elapsed * rate * 1000000000000000000 / supply;
  }
// Lean specification: ensures \result == balance * (accumulator - paid) / 1000000000000000000 + stored;
  function earned(uint balance, uint accumulator, uint paid, uint stored)
      public pure returns (uint) {
    return balance * (accumulator - paid) / 1000000000000000000 + stored;
  }

  // Preparatory forwarding entry point; not part of the historical source.
  function callRewardPerToken(uint supply, uint stored, uint elapsed, uint rate) external pure returns (uint) {
    return rewardPerToken(supply, stored, elapsed, rate);
  }
}

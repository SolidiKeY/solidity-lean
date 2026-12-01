// H4280 reconstructed local DSL fixture; not recovered original Solidity.
// Input: Solidity/Examples/Benchmark/FixedPoint/Vesting.lean
// Input revision: 89cbbcb4da9f35276177a2866c8ac8ac0d683a19
// Source correspondence and unresolved identity are recorded in the corpus manifest.
pragma solidity 0.8.34;

contract Vesting {
  uint256 released;
  uint256 start;
  uint256 duration;
  // DSL specification: ensures \result <= totalAllocation;
  function vestingSchedule(uint256 totalAllocation, uint256 timestamp) public view returns (uint256) {
    if (timestamp < start) {
      return 0;
    } else if (timestamp > start + duration) {
      return totalAllocation;
    } else {
      return (totalAllocation * (timestamp - start)) / duration;
    }
  }
  // DSL specification: ensures released <= balance + \old(released);
  // DSL specification: ensures released >= \old(released);
  function release(uint256 balance) public {
    uint256 amount = vestingSchedule(balance + released, block.timestamp) - released;
    released += amount;
  }
}

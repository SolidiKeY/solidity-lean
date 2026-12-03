// H4280 reconstructed local DSL fixture; not recovered original Solidity.
// Input: Solidity/Examples/Benchmark/FixedPoint/LinearInterest.lean
// Input revision: 89cbbcb4da9f35276177a2866c8ac8ac0d683a19
// Source correspondence and unresolved identity are recorded in the corpus manifest.
pragma solidity 0.8.34;

contract LinearInterest {
  // DSL specification: ensures \result >= 1000000000000000000000000000;
  // DSL specification: ensures \result == rate * (block.timestamp - lastUpdateTimestamp) / 31536000 + 1000000000000000000000000000;
  function calculateLinearInterest(uint256 rate, uint256 lastUpdateTimestamp) public view returns (uint256) {
    uint256 timeDifference = block.timestamp - lastUpdateTimestamp;
    return (rate * timeDifference / 31536000) + 1000000000000000000000000000;
  }

  // Preparatory forwarding entry point; not part of the historical source.
  function callCalculateLinearInterest(uint256 rate, uint256 lastUpdateTimestamp) external view returns (uint256) {
    return calculateLinearInterest(rate, lastUpdateTimestamp);
  }
}

// H4280 reconstructed local DSL fixture; not recovered original Solidity.
// Input: Solidity/Examples/Benchmark/FixedPoint/FeeSplit.lean
// Input revision: 89cbbcb4da9f35276177a2866c8ac8ac0d683a19
// Source correspondence and unresolved identity are recorded in the corpus manifest.
pragma solidity 0.8.34;

contract FeeSplit {
  // DSL specification: ensures (\result + alreadyReleased) * totalShares <= totalReceived * shares;
  function pendingPayment(uint256 totalReceived, uint256 shares, uint256 totalShares, uint256 alreadyReleased)
      public pure returns (uint256) {
    return (totalReceived * shares) / totalShares - alreadyReleased;
  }
  // DSL specification: ensures \result <= totalReceived;
  function splitTwo(uint256 totalReceived, uint256 s1, uint256 s2) public pure returns (uint256) {
    uint256 p1 = pendingPayment(totalReceived, s1, s1 + s2, 0);
    uint256 p2 = pendingPayment(totalReceived, s2, s1 + s2, 0);
    return p1 + p2;
  }
}

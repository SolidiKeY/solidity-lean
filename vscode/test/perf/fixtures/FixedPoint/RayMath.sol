// H4280 reconstructed local DSL fixture; not recovered original Solidity.
// Input: Solidity/Examples/Benchmark/FixedPoint/RayMath.lean
// Input revision: 89cbbcb4da9f35276177a2866c8ac8ac0d683a19
// Source correspondence and unresolved identity are recorded in the corpus manifest.
pragma solidity 0.8.34;

contract RayMath {
  // DSL specification: ensures \result * 1000000000000000000000000000 <= a * b + 500000000000000000000000000;
  // DSL specification: ensures a * b + 500000000000000000000000000 - \result * 1000000000000000000000000000 < 1000000000000000000000000000;
  function rayMul(uint256 a, uint256 b) public pure returns (uint256) {
    if (a == 0 || b == 0) {
      return 0;
    }
    require(a <= (type(uint256).max - 500000000000000000000000000) / b, "48");
    return (a * b + 500000000000000000000000000) / 1000000000000000000000000000;
  }
  // DSL specification: ensures \result * b <= a * 1000000000000000000000000000 + b / 2;
  // DSL specification: ensures a * 1000000000000000000000000000 + b / 2 - \result * b < b;
  function rayDiv(uint256 a, uint256 b) public pure returns (uint256) {
    require(b != 0, "50");
    uint256 halfB = b / 2;
    require(a <= (type(uint256).max - halfB) / 1000000000000000000000000000, "48");
    return (a * 1000000000000000000000000000 + halfB) / b;
  }

  // Preparatory forwarding entry point; not part of the historical source.
  function callRayMul(uint256 a, uint256 b) external pure returns (uint256) {
    return rayMul(a, b);
  }
}

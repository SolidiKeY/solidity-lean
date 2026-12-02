// H4280 reconstructed local DSL fixture; not recovered original Solidity.
// Input: Solidity/Examples/Benchmark/FixedPoint/WadMath.lean
// Input revision: 89cbbcb4da9f35276177a2866c8ac8ac0d683a19
// Source correspondence and unresolved identity are recorded in the corpus manifest.
pragma solidity 0.8.34;

contract WadMath {
  // DSL specification: ensures \result * d <= x * y;
  // DSL specification: ensures x * y - \result * d < d;
  function mulDivDown(uint256 x, uint256 y, uint256 d) public pure returns (uint256) {
    return (x * y) / d;
  }
  // DSL specification: ensures \result == 0 -> x * y == 0;
  // DSL specification: ensures \result > 0 -> (\result - 1) * d < x * y && x * y - (\result - 1) * d <= d;
  function mulDivUp(uint256 x, uint256 y, uint256 d) public pure returns (uint256) {
    return (x * y + (d - 1)) / d;
  }
  // DSL specification: ensures \result * 1000000000000000000 <= x * y;
  // DSL specification: ensures x * y - \result * 1000000000000000000 < 1000000000000000000;
  function wMulDown(uint256 x, uint256 y) public pure returns (uint256) {
    return mulDivDown(x, y, 1000000000000000000);
  }
  // DSL specification: ensures \result * y <= x * 1000000000000000000;
  // DSL specification: ensures x * 1000000000000000000 - \result * y < y;
  function wDivDown(uint256 x, uint256 y) public pure returns (uint256) {
    return mulDivDown(x, 1000000000000000000, y);
  }
  // DSL specification: ensures \result == 0 -> x * 1000000000000000000 == 0;
  // DSL specification: ensures \result > 0 -> (\result - 1) * y < x * 1000000000000000000 && x * 1000000000000000000 - (\result - 1) * y <= y;
  function wDivUp(uint256 x, uint256 y) public pure returns (uint256) {
    return mulDivUp(x, 1000000000000000000, y);
  }
}

// H4280 reconstructed local DSL fixture; not recovered original Solidity.
// Input: Solidity/Examples/Benchmark/Algorithms/Division.lean
// Input revision: 89cbbcb4da9f35276177a2866c8ac8ac0d683a19
// Source correspondence and unresolved identity are recorded in the corpus manifest.
pragma solidity 0.8.34;

contract Division {
  // DSL specification: requires b > 0;
  // DSL specification: ensures \result * b <= a;
  // DSL specification: ensures a - \result * b < b;
  function divide(uint a, uint b) public pure returns (uint) {
    uint q = 0; uint r = a;
    /// @custom:key invariant q * b + r == a
    /// @custom:key decreases r
    while (r >= b) { r -= b; q++; }
    return q;
  }

  // Preparatory forwarding entry point; not part of the historical source.
  function callDivide(uint a, uint b) external pure returns (uint) {
    return divide(a, b);
  }
}

// H4280 reconstructed local DSL fixture; not recovered original Solidity.
// Input: Solidity/Examples/Benchmark/Algorithms/FastExponentiation.lean
// Input revision: 89cbbcb4da9f35276177a2866c8ac8ac0d683a19
// Source correspondence and unresolved identity are recorded in the corpus manifest.
pragma solidity 0.8.34;

contract FastExponentiation {
  function power(uint base, uint exponent) public pure returns (uint) {
    uint r = 1; uint x = base; uint e = exponent;
    /// @custom:key invariant e <= exponent
    /// @custom:key decreases e
    while (e > 0) {
      if (e % 2 == 1) { r *= x; }
      e = e / 2;
      if (e > 0) { x *= x; }
    }
    return r;
  }

  // Preparatory forwarding entry point; not part of the historical source.
  function callPower(uint base, uint exponent) external pure returns (uint) {
    return power(base, exponent);
  }
}

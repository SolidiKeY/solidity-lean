// H4280 reconstructed local DSL fixture; not recovered original Solidity.
// Input: Solidity/Examples/Benchmark/Algorithms/Gcd.lean
// Input revision: 89cbbcb4da9f35276177a2866c8ac8ac0d683a19
// Source correspondence and unresolved identity are recorded in the corpus manifest.
pragma solidity 0.8.34;

contract Gcd {
  // DSL specification: ensures \result == 0 <-> a == 0 && b == 0;
  // DSL specification: ensures \forall uint d; d > 0 -> ((a % d == 0 && b % d == 0) <-> \result % d == 0);
  function gcd(uint a, uint b) public pure returns (uint) {
    uint x = a; uint y = b;
    /// @custom:key invariant (x == 0 && y == 0) == (a == 0 && b == 0)
    /// @custom:key invariant \forall uint d; d > 0 && a % d == 0 && b % d == 0 -> x % d == 0 && y % d == 0
    /// @custom:key invariant \forall uint d; d > 0 && x % d == 0 && y % d == 0 -> a % d == 0 && b % d == 0
    /// @custom:key decreases y
    while (y != 0) {
      uint r = x % y; x = y; y = r;
    }
    return x;
  }

  // Preparatory forwarding entry point; not part of the historical source.
  function callGcd(uint a, uint b) external pure returns (uint) {
    return gcd(a, b);
  }
}

// H4280 reconstructed local DSL fixture; not recovered original Solidity.
// Input: Solidity/Examples/Benchmark/Bytes/StringEquality.lean
// Input revision: 89cbbcb4da9f35276177a2866c8ac8ac0d683a19
// Source correspondence and unresolved identity are recorded in the corpus manifest.
pragma solidity 0.8.34;

contract StringEquality {
  // DSL specification: ensures (a.length == b.length && \forall uint i; i < a.length -> a[i] == b[i]) -> \result;
  // DSL specification: ensures \result -> a.length == b.length;
  function equal(string memory a, string memory b) internal pure returns (bool) {
    return bytes(a).length == bytes(b).length && keccak256(bytes(a)) == keccak256(bytes(b));
  }

  // Preparatory forwarding entry point; not part of the historical source.
  function callEqual(string memory a, string memory b) external pure returns (bool) {
    return equal(a, b);
  }
}

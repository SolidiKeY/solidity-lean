// H4280 reconstructed local DSL fixture; not recovered original Solidity.
// Input: Solidity/Examples/Benchmark/MemoryAlgorithms/ArrayEquals.lean
// Input revision: 89cbbcb4da9f35276177a2866c8ac8ac0d683a19
// Source correspondence and unresolved identity are recorded in the corpus manifest.
pragma solidity 0.8.34;

contract ArrayEquals {
  // DSL specification: ensures \result == true -> a.length == b.length && (\forall uint j; j < a.length -> a[j] == b[j]);
  // DSL specification: ensures a.length == b.length && (\forall uint j; j < a.length -> a[j] == b[j]) -> \result == true;
  function equals(uint[] memory a, uint[] memory b) public pure returns (bool) {
    if (a.length != b.length) { return false; }
    uint i = 0;
    /// @custom:key invariant i <= a.length && a.length == b.length
    /// @custom:key invariant \forall uint j; j < i -> a[j] == b[j]
    /// @custom:key decreases a.length - i
    while (i < a.length && a[i] == b[i]) { i++; }
    return i == a.length;
  }

  // Preparatory editor call; forwards to the retained local callable.
  function editorPerfEquals(uint[] memory a, uint[] memory b) public pure returns (bool) { return equals(a, b); }
}

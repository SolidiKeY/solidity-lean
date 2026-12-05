// H4280 reconstructed local DSL fixture; not recovered original Solidity.
// Input: Solidity/Examples/Benchmark/MemoryAlgorithms/Rotate.lean
// Input revision: 89cbbcb4da9f35276177a2866c8ac8ac0d683a19
// Source correspondence and unresolved identity are recorded in the corpus manifest.
pragma solidity 0.8.34;

contract Rotate {
  // DSL specification: requires xs.length > 0 && r.length == xs.length;
  // DSL specification: ensures \forall uint j; j < xs.length -> r[(j + k % xs.length) % xs.length] == xs[j];
  function rotate(uint[] memory xs, uint k, uint[] memory r) public pure {
    uint n = xs.length;
    uint i = 0;
    /// @custom:key invariant i <= n && n == xs.length && r.length == n
    /// @custom:key invariant \forall uint j; j < i -> r[(j + k % n) % n] == xs[j]
    /// @custom:key decreases n - i
    while (i < n) { r[(i + k % n) % n] = xs[i]; i++; }
  }

  // Preparatory editor call; forwards to the retained local callable.
  function editorPerfRotate(uint[] memory xs, uint k, uint[] memory r) public pure returns (uint[] memory) { rotate(xs, k, r); return r; }
}

// Preparatory literal-call scenario; not a verifier result or historical source.
contract RotateEditorLiterals is Rotate {
  function rotateByOneForEditor(uint[] memory xs, uint[] memory r) external pure returns (uint[] memory) {
    rotate(xs, 1, r); return r;
  }
}

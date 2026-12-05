// H4280 reconstructed local DSL fixture; not recovered original Solidity.
// Input: Solidity/Examples/Benchmark/MemoryAlgorithms/PairSum.lean
// Input revision: 89cbbcb4da9f35276177a2866c8ac8ac0d683a19
// Source correspondence and unresolved identity are recorded in the corpus manifest.
pragma solidity 0.8.34;

contract PairSum {
  // DSL specification: requires \forall uint p; \forall uint q; p < q && q < xs.length -> xs[p] <= xs[q];
  // DSL specification: ensures \result == true -> (\exists uint p; \exists uint q; p < q && q < xs.length && xs[p] + xs[q] == t);
  // DSL specification: ensures (\exists uint p; \exists uint q; p < q && q < xs.length && xs[p] + xs[q] == t) -> \result == true;
  function hasPair(uint[] memory xs, uint t) public pure returns (bool) {
    if (xs.length < 2) { return false; }
    uint lo = 0; uint hi = xs.length - 1; bool found = false;
    /// @custom:key invariant lo <= hi && hi < xs.length
    /// @custom:key invariant !found || (lo < hi && xs[lo] + xs[hi] == t)
    /// @custom:key invariant \forall uint p; \forall uint q; p < q && q < xs.length && (p < lo || q > hi) -> xs[p] + xs[q] != t
    /// @custom:key decreases hi - lo
    while (!found && lo < hi) {
      uint s = xs[lo] + xs[hi];
      if (s == t) { found = true; } else { if (s < t) { lo++; } else { hi -= 1; } }
    }
    return found;
  }

  // Preparatory editor call; forwards to the retained local callable.
  function editorPerfHasPair(uint[] memory xs, uint t) public pure returns (bool) { return hasPair(xs, t); }
}

// Preparatory literal-call scenario; not a verifier result or historical source.
contract PairSumEditorLiterals is PairSum {
  function hasPairSummingToTenForEditor(uint[] memory xs) external pure returns (bool) { return hasPair(xs, 10); }
}

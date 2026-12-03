// H4280 reconstructed local DSL fixture; not recovered original Solidity.
// Input: Solidity/Examples/Benchmark/Bytes/SliceCopy.lean
// Input revision: 89cbbcb4da9f35276177a2866c8ac8ac0d683a19
// Source correspondence and unresolved identity are recorded in the corpus manifest.
pragma solidity 0.8.34;

contract SliceCopy {
  bytes stored;
  // DSL specification: ensures stored.length == endIndex - startIndex;
  function keep(bytes calldata data, uint256 startIndex, uint256 endIndex) external {
    stored = data[startIndex:endIndex];
  }

  // Preparatory forwarding entry point; not part of the historical source.
  function callKeep(bytes calldata data, uint256 startIndex, uint256 endIndex) external {
    storeSlice(data, startIndex, endIndex);
  }
  // Same slice assignment as keep, callable without an external receiver.
  function storeSlice(bytes calldata data, uint256 startIndex, uint256 endIndex) internal {
    stored = data[startIndex:endIndex];
  }
}

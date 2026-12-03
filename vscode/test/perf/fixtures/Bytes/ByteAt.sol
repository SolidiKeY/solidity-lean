// H4280 reconstructed local DSL fixture; not recovered original Solidity.
// Input: Solidity/Examples/Benchmark/Bytes/ByteAt.lean
// Input revision: 89cbbcb4da9f35276177a2866c8ac8ac0d683a19
// Source correspondence and unresolved identity are recorded in the corpus manifest.
pragma solidity 0.8.34;

contract ByteAt {
  bytes data;
  // DSL specification: requires i < data.length;
  // DSL specification: ensures \result == data[i];
  function byteAt(uint256 i) public view returns (bytes1) {
    return data[i];
  }

  // Preparatory forwarding entry point; not part of the historical source.
  function callByteAt(uint256 i) external view returns (bytes1) {
    return byteAt(i);
  }
}

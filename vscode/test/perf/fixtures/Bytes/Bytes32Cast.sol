// H4280 reconstructed local DSL fixture; not recovered original Solidity.
// Input: Solidity/Examples/Benchmark/Bytes/Bytes32Cast.lean
// Input revision: 89cbbcb4da9f35276177a2866c8ac8ac0d683a19
// Source correspondence and unresolved identity are recorded in the corpus manifest.
pragma solidity 0.8.34;

contract Bytes32Cast {
  // DSL specification: ensures \result == x;
  function toBytes32(uint256 x) public pure returns (bytes32) {
    return bytes32(x);
  }
  // DSL specification: ensures \result == b;
  function toUint256(bytes32 b) public pure returns (uint256) {
    return uint256(b);
  }
  // DSL specification: ensures \result == x;
  function uintRoundTrip(uint256 x) public pure returns (uint256) {
    return uint256(bytes32(x));
  }
  // DSL specification: ensures \result == b;
  function bytesRoundTrip(bytes32 b) public pure returns (bytes32) {
    return bytes32(uint256(b));
  }

  // Preparatory forwarding entry point; not part of the historical source.
  function callToBytes32(uint256 x) external pure returns (bytes32) {
    return toBytes32(x);
  }
}

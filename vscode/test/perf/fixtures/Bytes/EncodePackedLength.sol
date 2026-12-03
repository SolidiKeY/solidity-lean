// H4280 reconstructed local DSL fixture; not recovered original Solidity.
// Input: Solidity/Examples/Benchmark/Bytes/EncodePackedLength.lean
// Input revision: 89cbbcb4da9f35276177a2866c8ac8ac0d683a19
// Source correspondence and unresolved identity are recorded in the corpus manifest.
pragma solidity 0.8.34;

contract EncodePackedLength {
  // DSL specification: ensures \result == 18;
  function documented() public pure returns (uint256) {
    return abi.encodePacked(int16(-1), bytes1(0x42), uint16(0x03), string("Hello, world!")).length;
  }
  // DSL specification: ensures \result == 5;
  function packedValues(int16 a, bytes1 b, uint16 c) public pure returns (uint256) {
    return abi.encodePacked(a, b, c).length;
  }

  // Preparatory forwarding entry point; not part of the historical source.
  function callDocumented() external pure returns (uint256) {
    return documented();
  }
}

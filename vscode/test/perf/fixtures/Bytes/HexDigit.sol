// H4280 reconstructed local DSL fixture; not recovered original Solidity.
// Input: Solidity/Examples/Benchmark/Bytes/HexDigit.lean
// Input revision: 89cbbcb4da9f35276177a2866c8ac8ac0d683a19
// Source correspondence and unresolved identity are recorded in the corpus manifest.
pragma solidity 0.8.34;

contract HexDigit {
  // DSL specification: ensures value % 16 < 10 -> \result == 48 + value % 16;
  // DSL specification: ensures value % 16 >= 10 -> \result == 87 + value % 16;
  function hexDigit(uint256 value) public pure returns (bytes1) {
    bytes16 HEX_DIGITS = "0123456789abcdef";
    return HEX_DIGITS[value & 0xf];
  }

  // Preparatory forwarding entry point; not part of the historical source.
  function callHexDigit(uint256 value) external pure returns (bytes1) {
    return hexDigit(value);
  }
}

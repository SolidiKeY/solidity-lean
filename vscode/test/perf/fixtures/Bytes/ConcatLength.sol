// H4280 reconstructed local DSL fixture; not recovered original Solidity.
// Input: Solidity/Examples/Benchmark/Bytes/ConcatLength.lean
// Input revision: 89cbbcb4da9f35276177a2866c8ac8ac0d683a19
// Source correspondence and unresolved identity are recorded in the corpus manifest.
pragma solidity 0.8.34;

contract ConcatLength {
  string s = "Storage";
  function f(bytes calldata bc, string memory sm, bytes16 b) public view {
    string memory concatString = string.concat(s, string(bc), "Literal", sm);
    assert((bytes(s).length + bc.length + 7 + bytes(sm).length) == bytes(concatString).length);
    bytes memory concatBytes = bytes.concat(bytes(s), bc, bc[:2], "Literal", bytes(sm), b);
    assert((bytes(s).length + bc.length + 2 + 7 + bytes(sm).length + b.length) == concatBytes.length);
  }

  // Preparatory forwarding entry point; not part of the historical source.
  function callF(bytes calldata bc, string memory sm, bytes16 b) external view {
    f(bc, sm, b);
  }
}

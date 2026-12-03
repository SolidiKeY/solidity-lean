// H4280 reconstructed local DSL fixture; not recovered original Solidity.
// Input: Solidity/Examples/Benchmark/DataStructures/RingBuffer.lean
// Input revision: 89cbbcb4da9f35276177a2866c8ac8ac0d683a19
// Source correspondence and unresolved identity are recorded in the corpus manifest.
pragma solidity 0.8.34;

contract RingBuffer {
  uint256 _count;
  bytes32[4] _data;
  // DSL specification: ensures _count == \old(_count) + 1;
  // DSL specification: ensures _data[\old(_count) % 4] == value;
  // DSL specification: ensures \forall uint256 j; j < 4 && j != \old(_count) % 4 -> _data[j] == \old(_data[j]);
  function push(bytes32 value) public {
    uint256 index = _count++;
    uint256 modulus = _data.length;
    _data[index % modulus] = value;
  }
  // DSL specification: ensures _count < 4 -> \result == _count;
  // DSL specification: ensures _count >= 4 -> \result == 4;
  function count() public view returns (uint256) {
    if (_count < _data.length) {
      return _count;
    }
    return _data.length;
  }
  // DSL specification: requires i < _count && i < 4;
  // DSL specification: ensures \result == _data[(_count - i - 1) % 4];
  function last(uint256 i) public view returns (bytes32) {
    uint256 index = _count;
    uint256 modulus = _data.length;
    uint256 total = modulus;
    if (index < modulus) {
      total = index;
    }
    if (i >= total) {
      revert();
    }
    return _data[(index - i - 1) % modulus];
  }

  // Preparatory forwarding entry point; not part of the historical source.
  function callPush(bytes32 value) external {
    push(value);
  }
}

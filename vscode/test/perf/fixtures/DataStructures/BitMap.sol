// H4280 reconstructed local DSL fixture; not recovered original Solidity.
// Input: Solidity/Examples/Benchmark/DataStructures/BitMap.lean
// Input revision: 89cbbcb4da9f35276177a2866c8ac8ac0d683a19
// Source correspondence and unresolved identity are recorded in the corpus manifest.
pragma solidity 0.8.34;

contract BitMap {
  mapping(uint256 => uint256) _data;
  function get(uint256 index) public view returns (bool) {
    uint256 bucket = index >> 8;
    uint256 mask = 1 << (index & 0xff);
    return _data[bucket] & mask != 0;
  }
  // DSL specification: ensures \forall uint256 b; b != index / 256 -> _data[b] == \old(_data[b]);
  function set(uint256 index) public {
    uint256 bucket = index >> 8;
    uint256 mask = 1 << (index & 0xff);
    _data[bucket] |= mask;
  }
  // DSL specification: ensures \forall uint256 b; b != index / 256 -> _data[b] == \old(_data[b]);
  function unset(uint256 index) public {
    uint256 bucket = index >> 8;
    uint256 mask = 1 << (index & 0xff);
    _data[bucket] &= ~mask;
  }

  // Preparatory forwarding entry point; not part of the historical source.
  function callGet(uint256 index) external view returns (bool) {
    return get(index);
  }
}

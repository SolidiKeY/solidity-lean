// H4280 reconstructed local DSL fixture; not recovered original Solidity.
// Input: Solidity/Examples/Benchmark/DataStructures/Queue.lean
// Input revision: 89cbbcb4da9f35276177a2866c8ac8ac0d683a19
// Source correspondence and unresolved identity are recorded in the corpus manifest.
pragma solidity 0.8.34;

contract Queue {
  int128 _begin;
  int128 _end;
  mapping(int128 => bytes32) _data;
  error Empty();
  // DSL specification: requires _end < 170141183460469231731687303715884105727;
  // DSL specification: ensures _data[\old(_end)] == value && _end == \old(_end) + 1 && _begin == \old(_begin);
  // DSL specification: ensures \forall int k; k != \old(_end) -> _data[k] == \old(_data[k]);
  function pushBack(bytes32 value) public {
    int128 backIndex = _end;
    _data[backIndex] = value;
    unchecked {
      _end = backIndex + 1;
    }
  }
  // DSL specification: ensures \result == \old(_data[_begin]) && _begin == \old(_begin) + 1 && _end == \old(_end);
  // DSL specification: ensures _data[\old(_begin)] == 0;
  // DSL specification: ensures \forall int k; k != \old(_begin) -> _data[k] == \old(_data[k]);
  function popFront() public returns (bytes32 value) {
    if (_end <= _begin) {
      revert Empty();
    }
    int128 frontIndex = _begin;
    value = _data[frontIndex];
    delete _data[frontIndex];
    unchecked {
      _begin = frontIndex + 1;
    }
  }
  // DSL specification: ensures \result == _data[_begin];
  function front() public view returns (bytes32 value) {
    if (_end <= _begin) {
      revert Empty();
    }
    int128 frontIndex = _begin;
    return _data[frontIndex];
  }

  // Preparatory forwarding entry point; not part of the historical source.
  function callPushBack(bytes32 value) external {
    pushBack(value);
  }
}

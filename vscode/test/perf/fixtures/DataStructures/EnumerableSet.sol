// H4280 reconstructed local DSL fixture; not recovered original Solidity.
// Input: Solidity/Examples/Benchmark/DataStructures/EnumerableSet.lean
// Input revision: 89cbbcb4da9f35276177a2866c8ac8ac0d683a19
// Source correspondence and unresolved identity are recorded in the corpus manifest.
pragma solidity 0.8.34;

contract EnumerableSet {
  uint256[] _values;
  mapping(uint256 => uint256) _indexes;
  // DSL specification: requires \forall uint256 j; j < _values.length -> _indexes[_values[j]] == j + 1;
  // DSL specification: requires \forall uint256 v; _indexes[v] != 0 -> _indexes[v] <= _values.length && _values[_indexes[v] - 1] == v;
  // DSL specification: ensures \result == (\old(_indexes[value]) == 0);
  // DSL specification: ensures _indexes[value] != 0 && _values[_indexes[value] - 1] == value;
  // DSL specification: ensures \old(_indexes[value]) == 0 -> _values.length == \old(_values.length) + 1;
  // DSL specification: ensures \old(_indexes[value]) != 0 -> _values.length == \old(_values.length);
  // DSL specification: ensures \forall uint256 j; j < _values.length -> _indexes[_values[j]] == j + 1;
  // DSL specification: ensures \forall uint256 v; _indexes[v] != 0 -> _indexes[v] <= _values.length && _values[_indexes[v] - 1] == v;
  function add(uint256 value) public returns (bool) {
    if (!(_indexes[value] != 0)) {
      _values.push(value);
      _indexes[value] = _values.length;
      return true;
    } else {
      return false;
    }
  }
  // DSL specification: requires \forall uint256 j; j < _values.length -> _indexes[_values[j]] == j + 1;
  // DSL specification: requires \forall uint256 v; _indexes[v] != 0 -> _indexes[v] <= _values.length && _values[_indexes[v] - 1] == v;
  // DSL specification: ensures \result == (\old(_indexes[value]) != 0);
  // DSL specification: ensures _indexes[value] == 0;
  // DSL specification: ensures \old(_indexes[value]) != 0 -> _values.length == \old(_values.length) - 1;
  // DSL specification: ensures \old(_indexes[value]) == 0 -> _values.length == \old(_values.length);
  // DSL specification: ensures \forall uint256 j; j < _values.length -> _indexes[_values[j]] == j + 1;
  // DSL specification: ensures \forall uint256 v; _indexes[v] != 0 -> _indexes[v] <= _values.length && _values[_indexes[v] - 1] == v;
  function remove(uint256 value) public returns (bool) {
    uint256 valueIndex = _indexes[value];
    if (valueIndex != 0) {
      uint256 toDeleteIndex = valueIndex - 1;
      uint256 lastIndex = _values.length - 1;
      if (lastIndex != toDeleteIndex) {
        uint256 lastValue = _values[lastIndex];
        _values[toDeleteIndex] = lastValue;
        _indexes[lastValue] = valueIndex;
      }
      _values.pop();
      delete _indexes[value];
      return true;
    } else {
      return false;
    }
  }
  // DSL specification: ensures \result == (_indexes[value] != 0);
  function contains(uint256 value) public view returns (bool) {
    return _indexes[value] != 0;
  }

  // Preparatory forwarding entry point; not part of the historical source.
  function callAdd(uint256 value) external returns (bool) {
    return add(value);
  }
}

// H4280 reconstructed local DSL fixture; not recovered original Solidity.
// Input: Solidity/Examples/Benchmark/DataStructures/LinkedList.lean
// Input revision: 89cbbcb4da9f35276177a2866c8ac8ac0d683a19
// Source correspondence and unresolved identity are recorded in the corpus manifest.
pragma solidity 0.8.34;

contract LinkedList {
  mapping(uint256 => mapping(bool => uint256)) list;
  uint256 size;
  // DSL specification: requires list[list[_node][true]][false] == _node;
  // DSL specification: ensures \result == (!(\old(list[_new][false]) != 0 || \old(list[_new][true]) != 0 || \old(list[0][true]) == _new) && (\old(list[_node][false]) != 0 || \old(list[_node][true]) != 0 || \old(list[0][true]) == _node));
  // DSL specification: ensures \result -> list[_node][true] == _new && list[_new][false] == _node;
  // DSL specification: ensures \result -> list[_new][true] == \old(list[_node][true]) && list[\old(list[_node][true])][false] == _new;
  // DSL specification: ensures \result -> size == \old(size) + 1;
  // DSL specification: ensures !\result -> size == \old(size);
  // DSL specification: ensures !\result -> \forall uint256 a; list[a][false] == \old(list[a][false]) && list[a][true] == \old(list[a][true]);
  function insertAfter(uint256 _node, uint256 _new) public returns (bool) {
    bool newExists = list[_new][false] != 0 || list[_new][true] != 0 || list[0][true] == _new;
    bool nodeExists = list[_node][false] != 0 || list[_node][true] != 0 || list[0][true] == _node;
    if (!newExists && nodeExists) {
      uint256 c = list[_node][true];
      list[_new][false] = _node;
      list[_node][true] = _new;
      list[c][false] = _new;
      list[_new][true] = c;
      size += 1;
      return true;
    }
    return false;
  }
  // DSL specification: requires _node != 0 && (list[_node][false] != 0 || list[_node][true] != 0 || list[0][true] == _node);
  // DSL specification: requires list[list[_node][false]][true] == _node && list[list[_node][true]][false] == _node;
  // DSL specification: requires list[_node][false] != _node && list[_node][true] != _node;
  // DSL specification: ensures \result == _node;
  // DSL specification: ensures list[\old(list[_node][false])][true] == \old(list[_node][true]);
  // DSL specification: ensures list[\old(list[_node][true])][false] == \old(list[_node][false]);
  // DSL specification: ensures list[_node][false] == 0 && list[_node][true] == 0;
  function remove(uint256 _node) public returns (uint256) {
    bool nodeExists = list[_node][false] != 0 || list[_node][true] != 0 || list[0][true] == _node;
    if (_node == 0 || !nodeExists) {
      return 0;
    }
    uint256 p = list[_node][false];
    uint256 n = list[_node][true];
    list[n][false] = p;
    list[p][true] = n;
    delete list[_node][false];
    delete list[_node][true];
    size -= 1;
    return _node;
  }

  // Preparatory forwarding entry point; not part of the historical source.
  function callInsertAfter(uint256 _node, uint256 _new) external returns (bool) {
    return insertAfter(_node, _new);
  }
}

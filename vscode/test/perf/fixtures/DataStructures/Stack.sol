// H4280 reconstructed local DSL fixture; not recovered original Solidity.
// Input: Solidity/Examples/Benchmark/DataStructures/Stack.lean
// Input revision: 89cbbcb4da9f35276177a2866c8ac8ac0d683a19
// Source correspondence and unresolved identity are recorded in the corpus manifest.
pragma solidity 0.8.34;

contract Stack {
  uint256[] public arr;
  // DSL specification: ensures arr.length == \old(arr.length) + 1;
  // DSL specification: ensures arr[\old(arr.length)] == i;
  // DSL specification: ensures \forall uint256 j; j < \old(arr.length) -> arr[j] == \old(arr[j]);
  function push(uint256 i) public {
    arr.push(i);
  }
  // DSL specification: ensures arr.length == \old(arr.length) - 1;
  // DSL specification: ensures \forall uint256 j; j < arr.length -> arr[j] == \old(arr[j]);
  function pop() public {
    arr.pop();
  }
  // DSL specification: ensures \result == arr[arr.length - 1];
  function top() public view returns (uint256) {
    return arr[arr.length - 1];
  }

  // Preparatory forwarding entry point; not part of the historical source.
  function callPush(uint256 i) external {
    push(i);
  }
}

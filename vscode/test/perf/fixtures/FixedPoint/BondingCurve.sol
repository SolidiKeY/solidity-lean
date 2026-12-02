// H4280 reconstructed local DSL fixture; not recovered original Solidity.
// Input: Solidity/Examples/Benchmark/FixedPoint/BondingCurve.lean
// Input revision: 89cbbcb4da9f35276177a2866c8ac8ac0d683a19
// Source correspondence and unresolved identity are recorded in the corpus manifest.
pragma solidity 0.8.34;

contract BondingCurve {
  uint256 slope;
  uint256 initialPrice;
  uint256 totalPurchased;
  uint256 reserve;
  function getPoolBalance(uint256 tokenSupply) public view returns (uint256) {
    return slope * (tokenSupply * tokenSupply / 1000000000000000000) / 1000000000000000000
        * 1000000000000000000 / 2000000000000000000 + tokenSupply * initialPrice / 1000000000000000000;
  }
  // DSL specification: ensures totalPurchased == \old(totalPurchased) + amount;
  // DSL specification: ensures reserve == \old(reserve) + \result;
  function buy(uint256 amount) public returns (uint256) {
    uint256 cost = getPoolBalance(totalPurchased + amount) - getPoolBalance(totalPurchased);
    totalPurchased += amount;
    reserve += cost;
    return cost;
  }
  // DSL specification: ensures totalPurchased == \old(totalPurchased) - amount;
  // DSL specification: ensures reserve == \old(reserve) - \result;
  function sell(uint256 amount) public returns (uint256) {
    uint256 refund = getPoolBalance(totalPurchased) - getPoolBalance(totalPurchased - amount);
    totalPurchased -= amount;
    reserve -= refund;
    return refund;
  }
}

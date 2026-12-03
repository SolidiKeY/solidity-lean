// SPDX-License-Identifier: UNLICENSED
// Reconstructed local Lean DSL fixture; not historical original Solidity.
// Source: Solidity/Examples/Benchmark/Defi/ConstantProduct.lean
pragma solidity 0.8.34;

// Local Contract definition ConstantProduct at source line 22
contract ConstantProduct {

  uint public reserve0;
  uint public reserve1;
// Lean specification: ensures reserve0 == \old(reserve0) + amountIn;
// Lean specification: ensures reserve1 == \old(reserve1) - amountOut;
// Lean specification: ensures reserve0 * reserve1 >= \old(reserve0) * \old(reserve1);
  function swap(uint amountIn, uint amountOut) public {
    require(amountIn > 0);
    require(amountOut < reserve1);
    uint x = reserve0 + amountIn;
    uint y = reserve1 - amountOut;
    require(x * y >= reserve0 * reserve1);
    reserve0 = x;
    reserve1 = y;
  }

  // Preparatory forwarding entry point; not part of the historical source.
  function callSwap(uint amountIn, uint amountOut) external {
    swap(amountIn, amountOut);
  }
}

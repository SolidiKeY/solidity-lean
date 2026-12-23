// SPDX-License-Identifier: UNLICENSED
// Reconstructed local Lean DSL fixture; not historical original Solidity.
// Source: Solidity/Examples/Benchmark/Defi/ERC4626.lean
pragma solidity 0.8.34;

// Declares only the two functions the contract calls through I.
interface I {
  function transferFrom(address from, address to, uint256 value) external returns (bool);
  function transfer(address to, uint256 value) external returns (bool);
}

// Local Contract definition ERC4626 at source line 53
contract ERC4626 {

  uint256 public asset;
  uint256 public totalAssets;
  uint256 public totalSupply;
  mapping(address => uint256) public balanceOf;
// Lean specification: ensures \result == assets * (totalSupply + 1) / (totalAssets + 1);
  function _convertToShares(uint256 assets) internal view returns (uint256) {
    return assets * (totalSupply + 1) / (totalAssets + 1);
  }
// Lean specification: ensures \result == shares * (totalAssets + 1) / (totalSupply + 1);
  function _convertToAssets(uint256 shares) internal view returns (uint256) {
    return shares * (totalAssets + 1) / (totalSupply + 1);
  }
// Lean specification: ensures \result == \old(assets * (totalSupply + 1) / (totalAssets + 1));
// Lean specification: ensures totalAssets == \old(totalAssets) + assets;
// Lean specification: ensures totalSupply == \old(totalSupply) + \result;
// Lean specification: ensures balanceOf[msg.sender] == \old(balanceOf[msg.sender]) + \result;
  function deposit(uint256 assets) public returns (uint256) {
    uint256 shares = _convertToShares(assets);
    try I(address(uint160(asset))).transferFrom(msg.sender, address(this), assets) returns (bool ok) {
      require(ok);
    } catch { revert(); }
    totalAssets += assets;
    totalSupply += shares;
    balanceOf[msg.sender] += shares;
    return shares;
  }
// Lean specification: ensures shares <= \old(balanceOf[msg.sender]);
// Lean specification: ensures \result == \old(shares * (totalAssets + 1) / (totalSupply + 1));
// Lean specification: ensures totalAssets == \old(totalAssets) - \result;
// Lean specification: ensures totalSupply == \old(totalSupply) - shares;
// Lean specification: ensures balanceOf[msg.sender] == \old(balanceOf[msg.sender]) - shares;
  function redeem(uint256 shares) public returns (uint256) {
    require(shares <= balanceOf[msg.sender], "ERC4626: redeem more than max");
    uint256 assets = _convertToAssets(shares);
    balanceOf[msg.sender] -= shares;
    totalSupply -= shares;
    try I(address(uint160(asset))).transfer (msg.sender, assets) returns (bool ok) {
      require(ok);
    } catch { revert(); }
    totalAssets -= assets;
    return assets;
  }
}

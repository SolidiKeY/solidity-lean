// Solidity sources shared by the navigation suites. Changing any byte requires
// re-recording compiler-asts.json with navigation-compiler.cjs --record.
'use strict';
const header = '// SPDX-License-Identifier: MIT\npragma solidity ^0.8.34;\n';
const token = {
  'Base.sol': header + `interface IToken { function total() external view returns (uint256); event Moved(uint256 v); }
abstract contract Base is IToken {
  uint256 internal supply;
  modifier guarded() virtual { _; }
  function bump(uint256 by) public virtual guarded { supply += by; }
}
`,
  'Main.sol': header + `import "./Base.sol";
import "math/SafeMath.sol";
import {Ownable} from "@oz/Ownable.sol";
contract Main is Base, Ownable {
  using SafeMath for uint256;
  uint256 public override total;
  modifier guarded() override { require(supply < 10); _; }
  function bump(uint256 by) public virtual override guarded { super.bump(by); total = total.add(by); emit Moved(by); }
  function bump(uint256 a, uint256 b) public onlyOwner { bump(a + b); }
}
`,
  'Leaf.sol': header + `import "./Main.sol";
contract Leaf is Main { function bump(uint256 by) public override { Main.bump(by); } }
`,
  'lib/math/SafeMath.sol': header + `library SafeMath { function add(uint256 a, uint256 b) internal pure returns (uint256) { return a + b; } }
`,
  'vendor/oz/Ownable.sol': header + `abstract contract Ownable {
  address internal owner;
  constructor() { owner = msg.sender; }
  modifier onlyOwner() { require(msg.sender == owner); _; }
}
`
};
const tokenSettings = {includePaths: ['lib'], remappings: ['@oz/=vendor/oz/']};
module.exports = {header, token, tokenSettings};

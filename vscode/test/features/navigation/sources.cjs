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
// CRLF line ends and an astral character before the declarations: every range is UTF-16.
const shapes = [header.trimEnd().split('\n').join('\r\n'),
  '// \u{1F600} astral before every declaration',
  'type Price is uint128;',
  'error Low(uint256 have);',
  'function twice(uint256 n) pure returns (uint256) { return n * 2; }',
  'struct Pair { uint256 left; uint256 right; }',
  'enum Mode { Off, On }',
  'contract Shapes {',
  '  /* \u{1F600} */ uint256 public count;',
  '  mapping(address => Pair) internal pairs;',
  '  event Changed(uint256 indexed value);',
  '  modifier positive(uint256 v) { if (v == 0) revert Low(v); _; }',
  '  constructor() { count = twice(1); }',
  '  receive() external payable {}',
  '  fallback() external {}',
  '  function set(uint256 v) external positive(v) { count = v; emit Changed(v); }',
  '  function mode() external pure returns (Mode) { return Mode.On; }',
  '  function left(address a) external view returns (uint256) { Pair storage p = pairs[a]; return p.left; }',
  '}', ''].join('\r\n');
// Lookup-migration subject: CRLF, an astral comment, an import, overloads, a struct
// receiver, a commented-out shadowing declaration and a specification comment.
const store = {
  'Dep.sol': header + 'contract Dep { uint256 internal limit; }\n',
  'Store.sol': [header.trimEnd().split('\n').join('\r\n'),
    'import "./Dep.sol";',
    '// \u{1F600} astral',
    'contract Store is Dep {',
    '  struct Slot { uint256 value; }',
    '  uint256 public x;',
    '  Slot internal slot;',
    '  /// @custom:key ensures \\result == x + limit',
    '  function get() public view returns (uint256) { return x + limit; }',
    '  function pick(bool a) internal pure returns (uint256) { return a ? 1 : 0; }',
    '  function pick(uint256 a) internal pure returns (uint256) { return a; }',
    '  function use() public view returns (uint256) {',
    '    bool small = true;',
    '    // uint256 x = 7;',
    '    if (x > 0) { return pick(small); }',
    '    return slot.value + pick(x);',
    '  }',
    '  function set(uint256 v) public { x = v; x = v + 1; }',
    '  function second() public pure returns (uint256) { return 2; }',
    '}', ''].join('\r\n')
};
// Scopes no brace delimits (for-init) and names our own keyword list would reject (from).
const scopes = header + `contract Scopes {
  uint256 i;
  uint256 from;
  uint256 y;
  struct S { uint256 f; }
  function loop() public {
    for (uint256 i = 0; ; ) {}
    y = 1;
    i = 5;
  }
  function body(uint256 n) public returns (uint256) {
    for (uint256 i = 0; i < n; i++) y += 1;
    return i;
  }
  function named() public returns (uint256) {
    // uint256 from = 7;
    from = 1;
    return from;
  }
}
`;
module.exports = {header, token, tokenSettings, shapes, store, scopes};

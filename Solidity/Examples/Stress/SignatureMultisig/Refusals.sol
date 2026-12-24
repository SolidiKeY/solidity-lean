// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

contract ChainId {
    function f() external view returns (uint256) { return block.chainid; }
}

contract CallWithData {
    function f(address to, bytes calldata data) external {
        (bool ok, ) = to.call(data);
        require(ok);
    }
}

contract CallResult {
    function f(address to) external returns (bytes memory result) {
        bool ok;
        (ok, result) = to.call{value: 1}("");
        require(ok);
    }
}

contract EncodeElement {
    function f(bytes32 h, uint8 v, bytes32 r, bytes32[] calldata s) external pure returns (address) {
        return ecrecover(h, v, r, s[0]);
    }
}

contract EncodeLocal {
    function f(bytes32 h, uint8 v, bytes32 r, bytes32[] calldata s) external pure returns (address) {
        bytes32 s0 = s[0];
        return ecrecover(h, v, r, s0);
    }
}

contract OwnersConstructor {
    address public first;
    constructor(address[] memory owners) { first = owners[0]; }
}

contract OwnersConstructorWide {
    uint256 public first;
    constructor(uint256[] memory owners) { first = owners[0]; }
}

contract OwnersFunction {
    address public first;
    function f(address[] memory owners) external { first = owners[0]; }
}

// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

/// One construct of ERC1967Proxy.sol per function, each the smallest text the importer refuses.
contract Refusals {
    uint256 private count;
    bytes32 private constant SLOT = 0x0000000000000000000000000000000000000000000000000000000000000007;

    constructor(bytes memory data) {
        count = data.length;
    }

    function readSlot() external view returns (address a) {
        assembly { a := sload(SLOT) }
    }

    function writeSlot(address a) external {
        assembly { sstore(SLOT, a) }
    }

    function hasCode(address a) external view returns (bool) {
        return a.code.length != 0;
    }

    function setup(address a, bytes calldata data) external {
        (bool ok, ) = a.delegatecall(data);
        if (!ok) revert();
    }

    fallback() external payable {
        assembly { calldatacopy(0, 0, calldatasize()) }
    }

    /// @custom:key requires count < type(uint256).max
    /// @custom:key ensures count == \old(count) + 1
    function clauseTypeMax() external { count++; }

    /// @custom:key ensures data.length == 0
    function clauseData(bytes calldata data) external { if (data.length != 0) revert(); }
}

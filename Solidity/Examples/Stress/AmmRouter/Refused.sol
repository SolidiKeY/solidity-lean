// SPDX-License-Identifier: MIT
pragma solidity ^0.8.26;

interface IERC20 {
    function balanceOf(address account) external view returns (uint256);
    function transfer(address to, uint256 amount) external returns (bool);
}

interface IPair {
    function token0() external view returns (address);
    function getReserves() external view returns (uint112 reserve0, uint112 reserve1, uint32 updatedAt);
    function swap(uint256 amount0Out, uint256 amount1Out, address to, bytes calldata data) external;
}

/// One function for each construct of AmmRouter.sol that the frontend refuses, and nothing else.
contract Refused {
    error Failed();

    function callInAssignment(IPair pair) external view returns (address token) {
        token = pair.token0();
    }

    function callInDeclaration(IERC20 token) external view returns (uint256) {
        uint256 held = token.balanceOf(address(this));
        return held;
    }

    function callInCondition(IERC20 token, address to) external {
        if (!token.transfer(to, 1)) revert Failed();
    }

    function tupleFromCall(IPair pair) external view returns (uint256 sum) {
        (uint112 reserve0, uint112 reserve1,) = pair.getReserves();
        sum = uint256(reserve0) + reserve1;
    }

    function bytesArgument(IPair pair, address to) external {
        pair.swap(0, 1, to, "");
    }

    function narrowReturn(IPair pair) external view returns (uint256 sum) {
        try pair.getReserves() returns (uint112 reserve0, uint112 reserve1, uint32) {
            sum = uint256(reserve0) + reserve1;
        } catch { revert(); }
    }

    /// @custom:key ensures token.balanceOf(to) >= amount
    function specOnForeignBalance(IERC20 token, address to, uint256 amount) external {
        try token.transfer(to, amount) returns (bool ok) { if (!ok) revert Failed(); } catch { revert(); }
    }
}

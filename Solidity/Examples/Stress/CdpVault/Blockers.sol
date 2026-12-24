// SPDX-License-Identifier: MIT
pragma solidity ^0.8.26;

interface IPriceOracle {
    function latestPrice() external view returns (uint256 price, uint256 updatedAt);
}

/// One function for each thing that stopped the import or a proof of CdpVault.
contract Blockers {
    struct Position {
        uint256 collateral;
        uint256 debt;
    }

    IPriceOracle public oracle;
    uint256 public lastPrice;
    mapping(address => Position) public positions;

    /// The two results of an external call, assigned.
    function assigned() external returns (uint256 price) {
        uint256 updatedAt;
        (price, updatedAt) = oracle.latestPrice();
    }

    /// The same, declared.
    function declared() external returns (uint256) {
        (uint256 price, ) = oracle.latestPrice();
        return price;
    }

    /// The same call as a `try`.
    function tried() external {
        try oracle.latestPrice() returns (uint256 price, uint256) {
            lastPrice = price;
        } catch {
            revert();
        }
    }

    /// The debit of `withdraw`, through its storage pointer.
    /// @custom:key ensures positions[msg.sender].collateral == \old(positions[msg.sender].collateral) - amount
    /// @custom:key assignable positions[msg.sender].collateral
    function debit(uint256 amount) external {
        Position storage position = positions[msg.sender];
        uint256 had = position.collateral;
        if (had < amount) revert();
        unchecked {
            position.collateral = had - amount;
        }
    }

    /// The same debit, checked.
    /// @custom:key ensures positions[msg.sender].collateral == \old(positions[msg.sender].collateral) - amount
    /// @custom:key assignable positions[msg.sender].collateral
    function checkedDebit(uint256 amount) external {
        Position storage position = positions[msg.sender];
        uint256 had = position.collateral;
        if (had < amount) revert();
        position.collateral = had - amount;
    }

    /// The ratio test of `liquidate`.
    function ratioTest(address account, uint256 price) external {
        Position storage position = positions[account];
        uint256 debt = position.debt;
        if (debt == 0 || position.collateral * price >= debt * lastPrice) revert();
        position.debt = 0;
    }

    /// What `liquidate` takes, capped by what is there.
    function seize(uint256 amount) external returns (uint256 seized) {
        Position storage position = positions[msg.sender];
        uint256 had = position.collateral;
        seized = amount;
        if (seized > had) seized = had;
        unchecked {
            position.collateral = had - seized;
        }
    }
}

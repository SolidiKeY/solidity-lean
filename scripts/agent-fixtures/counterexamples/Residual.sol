// SPDX-License-Identifier: MIT
pragma solidity ^0.8.34;

/// A bug only the specification's own literals reach: the certified search
/// tries pool values without them, so this row stays pending. Falsifying such
/// stuck goals is parked as an open gap (decision H10285).
contract Gate {
    uint opened;

    /// @custom:key requires amount > 1000
    /// @custom:key ensures \result == 0
    function check(uint amount) public pure returns (uint) {
        if (amount == 1001) return 1;
        return 0;
    }
}

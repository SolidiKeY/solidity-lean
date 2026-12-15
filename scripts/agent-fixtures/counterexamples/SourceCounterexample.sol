// SPDX-License-Identifier: MIT
pragma solidity ^0.8.34;

/// The contracts of Solidity/Examples/SourceCounterexample.lean as source:
/// `bad` and `wide` are refuted, `good` is proved, `vacuous` has an unsatisfiable premise.
contract Model {
    uint count;

    /// @custom:key ensures \result == flag
    function bad(bool flag) public pure returns (bool) { return true; }

    /// @custom:key ensures \result == flag
    function good(bool flag) public pure returns (bool) { return flag; }

    /// @custom:key requires amount < 0
    /// @custom:key ensures false
    function vacuous(uint amount) public pure {}

    /// @custom:key requires amount > 9007199254740991
    /// @custom:key ensures \result == amount
    function wide(uint amount) public pure returns (uint) { return 0; }
}

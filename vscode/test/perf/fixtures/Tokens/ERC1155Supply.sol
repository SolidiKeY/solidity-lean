// SPDX-License-Identifier: UNLICENSED
// Reconstructed local Lean DSL fixture; not historical original Solidity.
// Source: Solidity/Examples/Benchmark/Tokens/ERC1155Supply.lean
pragma solidity 0.8.34;

// Local Contract definition ERC1155Supply at source line 32
contract ERC1155Supply {

  mapping(uint => uint) _totalSupply;

// Lean specification: ensures \result == _totalSupply[id];
// Lean specification: assignable \nothing;
  function totalSupply(uint id) internal returns (uint) { return _totalSupply[id]; }

// Lean specification: ensures \result == (_totalSupply[id] > 0);
// Lean specification: assignable \nothing;
  function exists(uint id) internal returns (bool) { return totalSupply(id) > 0; }

// Lean specification: requires ids.length == amounts.length;
// Lean specification: ensures holder != address(0) && to != address(0) -> \forall uint t; _totalSupply[t] == \old(_totalSupply[t]);
// Lean specification: ensures \forall uint t; (\forall uint j; j < ids.length -> ids[j] != t) -> _totalSupply[t] == \old(_totalSupply[t]);
// Lean specification: assignable _totalSupply[*];
  function _beforeTokenTransfer(address holder, address to, uint[] memory ids, uint[] memory amounts) internal {
    if (holder == address(0)) {
      /// @custom:key invariant i <= ids.length
      /// @custom:key decreases ids.length - i
      for (uint i = 0; i < ids.length; ++i) {
        _totalSupply[ids[i]] += amounts[i];
      }
    }
    if (to == address(0)) {
      /// @custom:key invariant i <= ids.length
      /// @custom:key decreases ids.length - i
      for (uint i = 0; i < ids.length; ++i) {
        uint id = ids[i];
        uint amount = amounts[i];
        uint supply = _totalSupply[id];
        require(supply >= amount);
        unchecked { _totalSupply[id] = supply - amount; }
      }
    }
  }
}

// Preparatory literal-call scenario; not a verifier result or historical source.
contract ERC1155SupplyEditorLiterals is ERC1155Supply {
  function supplyOfTokenOneForEditor() external returns (uint) { return totalSupply(1); }
}

import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.DecideComplete
import Solidity.Calculus.SurfaceSpec
import Solidity.Calculus.Surface
import Solidity.Calculus.Closers

/-!
# OpenZeppelin ERC1155Supply

Source (OpenZeppelin 4.9.6):
<https://raw.githubusercontent.com/OpenZeppelin/openzeppelin-contracts/dc44c9f1a4c3b10af99492eed84f83ed244203f6/contracts/token/ERC1155/extensions/ERC1155Supply.sol>.
The per-id supply mapping, both getters and the supply-tracking body of the
_beforeTokenTransfer override are kept, with both loops. The base balances
(see ERC1155), the empty super hook and the hook's unused operator/data
parameters are omitted; `from` is spelled `holder`. Every base caller
checks ids.length == amounts.length before the hook, which is the hook's
precondition here.

Natural specification of the hook: a plain transfer (both addresses nonzero)
leaves every supply unchanged; an id that does not occur in ids keeps its
supply; a mint adds, and a burn removes, for each id the sum of the amounts at
the indices holding that id (ids may repeat). The last part needs a filtered
finite sum over a memory array, which the specification language lacks: it is
UNKNOWN and not replaced by a per-index clause, which is false for repeated ids.
The loop annotations carry only the index bound: the absent-id frame needs a
quantifier nested under an implication, which loop invariants do not parse.
`exists` is a Lean keyword and is written `«exists»`.
Verdicts are on the declarations below.
-/
namespace Solidity.Examples.Benchmark.Tokens.ERC1155Supply

def ERC1155Supply : Contract := contract!{
  mapping(uint => uint) _totalSupply;

  ensures \result == _totalSupply[id];
  assignable \nothing;
  function totalSupply(uint id) returns (uint) { return _totalSupply[id]; }

  ensures \result == (_totalSupply[id] > 0);
  assignable \nothing;
  function «exists»(uint id) returns (bool) { return totalSupply(id) > 0; }

  requires ids.length == amounts.length;
  ensures holder != address(0) && to != address(0) -> \forall uint t; _totalSupply[t] == \old(_totalSupply[t]);
  ensures \forall uint t; (\forall uint j; j < ids.length -> ids[j] != t) -> _totalSupply[t] == \old(_totalSupply[t]);
  assignable _totalSupply[*];
  function _beforeTokenTransfer(address holder, address to, uint[] memory ids, uint[] memory amounts) {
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
local instance : InContract := ⟨ERC1155Supply⟩
open scoped Scoped

/-- PROVED: supply getter and frame. -/
theorem totalSupply_obligation : ⊢ spec!{ totalSupply } := by
  sol_prove
/-- PROVED: existence is positive supply; frame. -/
theorem exists_obligation : ⊢ spec!{ «exists» } := by
  sol_prove
/-- UNKNOWN: plain-transfer identity and absent-id frame; the filtered-sum effect is
not even expressible. Stuck at loop entry on `0 <= ids.length` for a memory array. -/
def hook_obligation := spec!{ _beforeTokenTransfer }

end Solidity.Examples.Benchmark.Tokens.ERC1155Supply

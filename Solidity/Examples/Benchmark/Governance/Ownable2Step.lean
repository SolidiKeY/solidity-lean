import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.DecideComplete
import Solidity.Calculus.SurfaceSpec
import Solidity.Calculus.Surface
import Solidity.Calculus.Closers
/-!
# Governance benchmark: Ownable2Step
Source: OpenZeppelin Contracts v4.9.6, access/Ownable2Step.sol over access/Ownable.sol:
<https://github.com/OpenZeppelin/openzeppelin-contracts/blob/v4.9.6/contracts/access/Ownable2Step.sol>.
The two contracts are flattened into one: Context._msgSender is msg.sender,
the onlyOwner modifier and the overriding internal _transferOwnership (delete
the pending owner, then set the owner) are kept, events are omitted.
Address zero is spelled 0 (addresses use the model's uint representation).
Natural @custom:key clauses state the two-step hand-over: nominating does not
move ownership, only the nominee accepts, and every transfer clears the nominee.
The verdicts below concern this model only. Complete-original executable
modeling remains an obligation; no full-source verification credit is claimed.
Model verdicts: _transferOwnership, constructor, owner, pendingOwner, transferOwnership,
acceptOwnership, renounceOwnership: proved.
-/
namespace Solidity.Examples.Benchmark.Governance.Ownable2Step
def Ownable2Step : Contract := contract!{
  address private currentOwner;
  address private pending;
  modifier onlyOwner() {
    require(currentOwner == msg.sender);
    _;
  }
  ensures currentOwner == newOwner && pending == 0;
  function _transferOwnership(address newOwner) internal {
    delete pending;
    currentOwner = newOwner;
  }
  ensures currentOwner == msg.sender && pending == 0;
  constructor() { _transferOwnership(msg.sender); }
  ensures \result == currentOwner;
  function owner() public view returns (address) { return currentOwner; }
  ensures \result == pending;
  function pendingOwner() public view returns (address) { return pending; }
  ensures msg.sender == currentOwner && currentOwner == \old(currentOwner) && pending == newOwner;
  function transferOwnership(address newOwner) public onlyOwner {
    pending = newOwner;
  }
  ensures msg.sender == \old(pending) && currentOwner == msg.sender && pending == 0;
  function acceptOwnership() public {
    address sender = msg.sender;
    require(pending == sender);
    _transferOwnership(sender);
  }
  ensures msg.sender == \old(currentOwner) && currentOwner == 0 && pending == 0;
  function renounceOwnership() public onlyOwner {
    _transferOwnership(0);
  }
}
local instance : InContract := ⟨Ownable2Step⟩
open scoped Scoped
/-- `@custom:key` obligation for `_transferOwnership`. -/
theorem spec__transferOwnership : ⊢ spec!{ _transferOwnership } := by
  sol_auto
/-- `@custom:key` obligation for `constructor`. -/
theorem spec_constructor : ⊢ spec!{ constructor } := by
  sol_auto
/-- `@custom:key` obligation for `owner`. -/
theorem spec_owner : ⊢ spec!{ owner } := by
  sol_auto
/-- `@custom:key` obligation for `pendingOwner`. -/
theorem spec_pendingOwner : ⊢ spec!{ pendingOwner } := by
  sol_auto
/-- `@custom:key` obligation for `transferOwnership`. -/
theorem spec_transferOwnership : ⊢ spec!{ transferOwnership } := by
  sol_auto
/-- `@custom:key` obligation for `acceptOwnership`. -/
theorem spec_acceptOwnership : ⊢ spec!{ acceptOwnership } := by
  sol_auto
/-- `@custom:key` obligation for `renounceOwnership`. -/
theorem spec_renounceOwnership : ⊢ spec!{ renounceOwnership } := by
  sol_auto
end Solidity.Examples.Benchmark.Governance.Ownable2Step

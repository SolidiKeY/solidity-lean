import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.DecideComplete
import Solidity.Calculus.SurfaceSpec
import Solidity.Calculus.Surface
import Solidity.Calculus.Closers

/-!
# Stress test: an enumerable map from address to uint256

An owner-managed map with a key array, a one-based index and swap-and-pop removal, written
for this test from the well-known design; no published source was copied. `contract!{ … }`
reads it, rather than the solc JSON import, because the clauses then stand on the functions
and no generated file is needed. solc 0.8.34 accepts the Solidity text without a warning.
The members and bodies are that text, except that comments are left out (`comments_refused`)
and the function `at` is written `«at»` (`at_refused`); the pragma and the `contract` line give way
to `contract!{`. Of the 112 Solidity member and body lines in the 118-line standalone reconstruction,
111 keep their spelling. Event syntax and custom-error syntax are accepted, with the
observation limits shown by `event_dropped` and `error_dropped`. The public `owner`
field has no generated getter in this input path (`owner_getter_refused`). The clauses and
the loop's `@custom:key` line are the specification.

The related `IterableMapping` benchmark uses a zero-based index and an `inserted` mapping.
Its total-specification port discharges the getter and setter obligations and leaves the
combined removal obligation open.

The boxed specifications close for the constructor, `transferOwnership`, `set`, `increase`,
`remove`, `get`, `tryGet`, `getOr`, `contains`, `length`, and `at`. `clear_owner` and
`keys_length` give partial coverage for `clear()` and `keys()`. `owner_getter_refused`
accounts for the thirteenth ABI entry. The separate `Calls` module proves additional
successful-call diamonds for owner transfer, absent removal, and the four scalar and tuple
queries `contains`, `getOr`, `length`, and `tryGet`. `Steps` establishes initialized storage
and individual storage operations against the mathematical map.

The limits below are ordered by the number of affected calls. Documentation status refers
to `docs/semantic-gaps.md`.

| Limit and checked control | Candidate support | Documented |
| --- | --- | --- |
| 10 calls and the invariant: quantified storage-array frames and inverse (`element_frame`, `quantified_link`) | `Calculus/CloseAll.lean`, `addInstances` | Related memory and array-length cases |
| 7 calls and the constructor: logs and custom-error results (`event_dropped`, `error_dropped`) | `Syntax/Grammar.lean`, `expandStmt`; `Syntax/Elab/Arms.lean`, `elabStmt1With` | Logs and revert data |
| 1 call: `clear` loop and array delete (`loop_length`, `loop_delete`) | `Calculus/CloseScoped/Leaf.lean`, `holds_bind_anonSt` | Related loop closer costs |
| 1 call: `keys` reference result and copy (`reference_result`, `copy_element`) | `Calculus/SurfaceSpec.lean`, `specPiecesWithContextV1`; `Calculus/MemRead/Laws.lean`, `copyFieldRd?` | Related storage-copy observation |
| 1 ABI entry: synthesized `owner` getter (`owner_getter_refused`) | `Syntax/Contract.lean`, `contract!` | Unlisted for this input path |
| 1 call each: reduced in-bounds `at` diamond (`Calls`) and `increase` overflow (`overflow_reverts`) | `Calculus/ProvesDerive.lean`, `runK`; `Calculus/Close.lean`, `sol_close_finish` | Related panic payload boundary |
| 1 call: disjunctive premise (`disjunctive_premise`) | `Calculus/ProvesDerive.lean`, `runK` | Unlisted |
| 1 header affected by quoting: comments and bare `at` (`comments_refused`, `at_refused`) | `Syntax/Contract.lean`, `sol_member` | Related keyword collision |
-/
namespace Solidity.Examples.Stress.EnumerableMap

def EnumerableMap : Contract := contract!{
  address public owner;
  address[] private _keys;
  mapping(address => uint256) private _index;
  mapping(address => uint256) private _values;
  event OwnershipTransferred(address indexed previousOwner, address indexed newOwner);
  event EntrySet(address indexed key, uint256 value, bool added);
  event EntryRemoved(address indexed key, uint256 value);
  event Cleared(uint256 count);
  error NotOwner(address caller);
  error ZeroOwner();
  error KeyNotFound(address key);
  error IndexOutOfBounds(uint256 index, uint256 length);
  modifier onlyOwner() {
    if (msg.sender != owner) {
      revert NotOwner(msg.sender);
    }
    _;
  }
  ensures owner == initialOwner && initialOwner != 0 && _keys.length == 0;
  ensures \forall address a; _index[a] == 0 && _values[a] == 0;
  constructor(address initialOwner) {
    if (initialOwner == address(0)) {
      revert ZeroOwner();
    }
    owner = initialOwner;
    emit OwnershipTransferred(address(0), initialOwner);
  }
  ensures msg.sender == \old(owner) && newOwner != 0 && owner == newOwner;
  ensures _keys.length == \old(_keys.length);
  ensures \forall address a; _index[a] == \old(_index[a]);
  ensures \forall address a; _values[a] == \old(_values[a]);
  function transferOwnership(address newOwner) external onlyOwner {
    if (newOwner == address(0)) {
      revert ZeroOwner();
    }
    address previousOwner = owner;
    owner = newOwner;
    emit OwnershipTransferred(previousOwner, newOwner);
  }
  ensures msg.sender == owner && owner == \old(owner);
  ensures added == (\old(_index[key]) == 0);
  ensures _index[key] != 0 && _values[key] == value;
  ensures added -> _keys.length == \old(_keys.length) + 1 && _index[key] == _keys.length && _keys[_index[key] - 1] == key;
  ensures !added -> _keys.length == \old(_keys.length) && _index[key] == \old(_index[key]);
  ensures \forall address a; a != key -> _index[a] == \old(_index[a]);
  ensures \forall address a; a != key -> _values[a] == \old(_values[a]);
  function set(address key, uint256 value) external onlyOwner returns (bool added) {
    added = _index[key] == 0;
    if (added) {
      _keys.push(key);
      _index[key] = _keys.length;
    }
    _values[key] = value;
    emit EntrySet(key, value, added);
  }
  ensures msg.sender == owner && _index[key] != 0 && owner == \old(owner);
  ensures value == \old(_values[key]) + amount && _values[key] == value;
  ensures _keys.length == \old(_keys.length);
  ensures \forall address a; _index[a] == \old(_index[a]);
  ensures \forall address a; a != key -> _values[a] == \old(_values[a]);
  function increase(address key, uint256 amount) external onlyOwner returns (uint256 value) {
    if (_index[key] == 0) {
      revert KeyNotFound(key);
    }
    _values[key] += amount;
    value = _values[key];
    emit EntrySet(key, value, false);
  }
  ensures msg.sender == owner && owner == \old(owner);
  ensures removed == (\old(_index[key]) != 0);
  ensures _index[key] == 0;
  ensures removed -> _values[key] == 0 && _keys.length == \old(_keys.length) - 1;
  ensures !removed -> _keys.length == \old(_keys.length) && _values[key] == \old(_values[key]);
  ensures \forall address a; a != key -> _values[a] == \old(_values[a]);
  function remove(address key) external onlyOwner returns (bool removed) {
    uint256 position = _index[key];
    if (position == 0) {
      return false;
    }
    uint256 value = _values[key];
    uint256 last = _keys.length;
    if (position != last) {
      unchecked {
        address moved = _keys[last - 1];
        _keys[position - 1] = moved;
        _index[moved] = position;
      }
    }
    _keys.pop();
    delete _index[key];
    delete _values[key];
    emit EntryRemoved(key, value);
    return true;
  }
  ensures msg.sender == owner && owner == \old(owner) && _keys.length == 0;
  function clear() external onlyOwner {
    uint256 count = _keys.length;
    /// @custom:key invariant owner == msg.sender
    for (uint256 i = 0; i < count; ) {
      address key = _keys[i];
      delete _index[key];
      delete _values[key];
      unchecked {
        ++i;
      }
    }
    delete _keys;
    emit Cleared(count);
  }
  ensures _index[key] != 0 && \result == _values[key];
  ensures owner == \old(owner) && _keys.length == \old(_keys.length);
  ensures \forall address a; _index[a] == \old(_index[a]);
  ensures \forall address a; _values[a] == \old(_values[a]);
  function get(address key) external view returns (uint256) {
    if (_index[key] == 0) {
      revert KeyNotFound(key);
    }
    return _values[key];
  }
  ensures present == (_index[key] != 0) && value == _values[key];
  ensures owner == \old(owner) && _keys.length == \old(_keys.length);
  ensures \forall address a; _index[a] == \old(_index[a]);
  ensures \forall address a; _values[a] == \old(_values[a]);
  function tryGet(address key) external view returns (bool present, uint256 value) {
    present = _index[key] != 0;
    value = _values[key];
  }
  ensures _index[key] != 0 -> \result == _values[key];
  ensures _index[key] == 0 -> \result == fallbackValue;
  ensures owner == \old(owner) && _keys.length == \old(_keys.length);
  ensures \forall address a; _index[a] == \old(_index[a]);
  ensures \forall address a; _values[a] == \old(_values[a]);
  function getOr(address key, uint256 fallbackValue) external view returns (uint256) {
    return _index[key] != 0 ? _values[key] : fallbackValue;
  }
  ensures \result == (_index[key] != 0);
  ensures owner == \old(owner) && _keys.length == \old(_keys.length);
  ensures \forall address a; _index[a] == \old(_index[a]);
  ensures \forall address a; _values[a] == \old(_values[a]);
  function contains(address key) external view returns (bool) {
    return _index[key] != 0;
  }
  ensures \result == _keys.length;
  ensures owner == \old(owner) && _keys.length == \old(_keys.length);
  ensures \forall address a; _index[a] == \old(_index[a]);
  ensures \forall address a; _values[a] == \old(_values[a]);
  function length() external view returns (uint256) {
    return _keys.length;
  }
  ensures index < _keys.length && key == _keys[index] && value == _values[key];
  ensures owner == \old(owner) && _keys.length == \old(_keys.length);
  ensures \forall address a; _index[a] == \old(_index[a]);
  ensures \forall address a; _values[a] == \old(_values[a]);
  function «at»(uint256 index) external view returns (address key, uint256 value) {
    if (index >= _keys.length) {
      revert IndexOutOfBounds(index, _keys.length);
    }
    key = _keys[index];
    value = _values[key];
  }
  function keys() external view returns (address[] memory) {
    return _keys;
  }
}
local instance : InContract := ⟨EnumerableMap⟩
open scoped Scoped

/-- `contract!` retains `owner` as storage and refuses its generated getter obligation. -/
theorem owner_getter_refused : specPieces EnumerableMap "owner" = .error "owner is not a function of the contract" := rfl

/-! ## The clauses -/
/-- `constructor`: every clause. -/
theorem spec_constructor : ⊢ spec!{ constructor } := by
  sol_prove
/-- `transferOwnership`: every clause. -/
theorem spec_transferOwnership : ⊢ spec!{ transferOwnership } := by
  sol_prove
/-- `set`: every clause. -/
theorem spec_set : ⊢ spec!{ set } := by
  sol_prove
/-- `increase`: every clause. -/
theorem spec_increase : ⊢ spec!{ increase } := by
  sol_prove
/-- `remove`: every clause. None speaks of the key array or of another key's index, since the
last key may move. -/
theorem spec_remove : ⊢ spec!{ remove } := by
  sol_prove
/-- `get`: every clause. -/
theorem spec_get : ⊢ spec!{ get } := by
  sol_prove
/-- `tryGet`: every clause. -/
theorem spec_tryGet : ⊢ spec!{ tryGet } := by
  sol_prove
/-- `getOr`: every clause. -/
theorem spec_getOr : ⊢ spec!{ getOr } := by
  sol_prove
/-- `contains`: every clause. -/
theorem spec_contains : ⊢ spec!{ contains } := by
  sol_prove
/-- `length`: every clause. -/
theorem spec_length : ⊢ spec!{ length } := by
  sol_prove
/-- `at`: every clause. -/
theorem spec_at : ⊢ spec!{ «at» } := by
  sol_prove
/-- `clear`: only the owner's call commits. `sol_prove` leaves its clauses open;
`loop_delete` in `EnumerableMap/Blockers.lean` shows the failure on a smaller function. -/
theorem clear_owner : ⊢ dl!{ msg.sender != owner → [ clear(); ] false } := by
  sol_prove
/-- `keys`: the copy has the array's length. Its elements are open: `copy_element` in
`EnumerableMap/Blockers.lean`. -/
theorem keys_length : ⊢ dl!{ [ address[] memory r = keys(); ] r.length == _keys.length } := by
  sol_prove

/-! ## When a call reverts, when it commits -/
theorem transferOwnership_reverts : ⊢ dl!{ msg.sender != owner → [ transferOwnership(to); ] false } := by
  sol_prove
theorem transferOwnership_zero_reverts : ⊢ dl!{ to == 0 → [ transferOwnership(to); ] false } := by
  sol_prove
theorem set_reverts : ⊢ dl!{ msg.sender != owner → [ bool b = set(k, v); ] false } := by
  sol_prove
theorem increase_reverts : ⊢ dl!{ msg.sender != owner → [ uint256 r = increase(k, v); ] false } := by
  sol_prove
theorem increase_absent_reverts : ⊢ dl!{ _index[k] == 0 → [ uint256 r = increase(k, v); ] false } := by
  sol_prove
theorem remove_reverts : ⊢ dl!{ msg.sender != owner → [ bool b = remove(k); ] false } := by
  sol_prove
theorem get_reverts : ⊢ dl!{ _index[k] == 0 → [ uint256 r = get(k); ] false } := by
  sol_prove
theorem at_reverts : ⊢ dl!{ i >= _keys.length → [ (address a, uint256 b) = «at»(i); ] false } := by
  sol_prove
theorem get_commits : ⊢ dl!{ _index[k] != 0 → ⟨ uint256 r = get(k); ⟩ r == _values[k] } := by
  sol_prove
/-- Overwriting a present key. On a full array the insertion path gives `.exhausted`. -/
theorem set_commits :
    ⊢ dl!{ msg.sender == owner → _index[k] != 0 → ⟨ bool b = set(k, v); ⟩ _values[k] == v } := by
  sol_prove
/-- `get` returns the value just set. -/
theorem get_after_set : ⊢ dl!{ [ bool b = set(k, v); uint256 r = get(k); ] r == v } := by
  sol_prove

/-- info: 'Solidity.Examples.Stress.EnumerableMap.spec_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms spec_set
/-- info: 'Solidity.Examples.Stress.EnumerableMap.spec_remove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms spec_remove
end Solidity.Examples.Stress.EnumerableMap

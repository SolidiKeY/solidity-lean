import Solidity.Examples.Stress.ClonesFactory.Source

/-!
# Stress test, ClonesFactory: what blocks the rest, minimally

Each block pins one refusal or open leaf, then a weaker statement that holds, if any does. The refused
functions of the import itself are pinned in `Source.lean`.
-/

namespace Solidity.Examples.Stress.ClonesFactory.Blockers
open Lean Parser
open scoped Scoped

/-! ## 1 · A `payable` specification: the booking of `msg.value`

`spec!{ … }` of a payable function books `msg.value` in `net` and `selfBalance`, and `sol_prove` then
leaves the leaf open, even where no clause reads the ledger. This keeps the combined specifications of
`clone`, `cloneDeterministic` and `cloneAndInitialize` open. -/

def Pay : Contract := contract!{
  uint256 public n;
  ensures n == a;
  function set(uint a) external payable { n = a; }
}

/--
error: unsolved goals
case leaf1
⊢ dl{
    (0 <= a ∧ a <= 115792089237316195423570985008687907853269984665640564039457584007913129639935) ∧
        (0 <= find(storage, n) ∧
              find(storage, n) <= 115792089237316195423570985008687907853269984665640564039457584007913129639935) ∧
          msg.value >= 0,
    { net := store(net, at(msg.sender), net(msg.sender) + msg.value) ‖ selfBalance := selfBalance + msg.value },
    { se1 := a }, { storage := save(storage, n, se1) } ⟹ find(storage, n) = a }
-/
#guard_msgs in example : ⊢ spec[Pay]{ set } := by sol_prove

/-- `sol_auto` closes it at this size, not at the size of the contract's functions. -/
theorem pay_set : ⊢ spec[Pay]{ set } := by sol_auto

/-! ## 2 · `x * 1` is not `x` to `sol_prove`

`_checkRequest(implementation, 1)` compares `msg.value` with `creationFee * 1`. -/

def Mul : Contract := contract!{ uint256 public fee; }

/--
error: unsolved goals
case leaf1
⊢ dl{ { se1 := find(storage, fee) }, { e := se1 * 1 } ⟹ e = find(storage, fee) }
-/
#guard_msgs in example : ⊢ (dl[Mul]{ [ uint e = fee * 1; ] e == fee } : Fml Mul []) := by sol_prove

theorem mul_one : ⊢ (dl[Mul]{ [ uint e = fee * 1; ] e == fee } : Fml Mul []) := by sol_auto

/-! ## 3 · A payment's effect on the balance

"`withdrawFees(to)` leaves no balance" needs `to != address(this)` (a payment to itself moves nothing in
the model, `State.pay`), and is open with it. -/

def Withdraw : Contract := contract!{
  function all(address payable x) {
    uint a = address(this).balance;
    (bool ok, ) = x.call{value: a}("");
    if (!ok) { revert(); }
  }
}

/--
error: unsolved goals
case leaf1
⊢ dl{ ∀ uint x, { t := this }, { se1 := x }, { se2 := selfBalance }, { se3 := false }, { pay(se1,se2) ‖ se3 := true },
    { se4 := !se3 }, se4 = false, { b := selfBalance }, ¬x = t ⟹ b = 0 }
-/
#guard_msgs in example : ⊢ (dl[Withdraw]{
    [ address t = address(this); all(x); uint b = address(this).balance; ] (x != t → b == 0) } :
    Fml Withdraw []) := by sol_prove

/-! ## 4 · A loop over an array of keys

`cloneBatch` writes `cloneOf[salts[i]]`. `sol_prove` leaves both loops below open. `sol_auto` proves the
scalar one, and after 80 s (too slow to pin) still leaves the one that reads its key from memory open. -/

def Loop : Contract := contract!{
  address public owner;
  mapping(uint => address) public cloneOf;
  function scalar(uint n, address c) {
    /// @custom:key invariant i <= n
    for (uint i = 0; i < n; ) { cloneOf[i] = c; unchecked { ++i; } }
  }
  function batch(uint[] memory s, address c) {
    /// @custom:key invariant i <= s.length
    for (uint i = 0; i < s.length; ) { cloneOf[s[i]] = c; unchecked { ++i; } }
  }
}

def batchFrame : Fml Loop [] := dl[Loop]{
  owner == o → [ uint[] memory s = new uint[](n); batch(s, c); ] owner == o }
example : True := by
  fail_if_success have : ⊢ batchFrame := by unfold batchFrame; sol_prove
  trivial

theorem scalar_frame : ⊢ (dl[Loop]{ owner == o → [ scalar(n, c); ] owner == o } : Fml Loop []) := by
  sol_auto

/-! ## 5 · A hash encoded again

`predictDeterministicAddress` hashes 85 bytes, 32 of them a hash. `abi.encodePacked` is a memory write
per byte, and `sol_prove` loses a storage frame behind 32 of them. On the contract,
`spec!{ predictDeterministicAddress }` is left open after 145 s, too slow to pin. -/

def Hash : Contract := contract!{
  uint256 public n;
  function whole() { bytes32 h = keccak256(abi.encodePacked(uint8(1))); bytes memory b = abi.encodePacked(h); }
  function part() { bytes32 h = keccak256(abi.encodePacked(uint8(1))); bytes memory b = abi.encodePacked(bytes1(h)); }
}

def wholeFrame : Fml Hash [] := dl[Hash]{ n == v → [ whole(); ] n == v }
example : True := by
  fail_if_success have : ⊢ wholeFrame := by unfold wholeFrame; sol_prove
  trivial

theorem part_frame : ⊢ (dl[Hash]{ n == v → [ part(); ] n == v } : Fml Hash []) := by sol_prove

/-! ## 6 · Clauses that cannot be written -/

-- A quantifier over salts. `uint` stands for it (the constructor's last clause).
/-- error: a quantifier ranges over uint, int, bool or address, not bytes32 -/
#guard_msgs in example : Contract := contract!{
  mapping(bytes32 => address) public m;
  ensures \forall bytes32 s; m[s] == address(0);
  function f() external { }
}

-- A `bytes32[]` parameter in a clause, so `cloneBatch` has no `spec!{ … }`; a `uint[]` is read.
def Keys : Contract := contract!{
  ensures xs.length == xs.length;
  function f(bytes32[] calldata xs) { }
  ensures xs.length == xs.length;
  function g(uint[] calldata xs) { }
}

/-- error: Solidity elaboration failed: unknown name xs -/
#guard_msgs in example : Fml Keys [] := spec[Keys]{ f }
/-- error: Solidity elaboration failed: unknown name salts -/
#guard_msgs in example : Fml ClonesFactoryCreated [] := spec[ClonesFactoryCreated]{ cloneBatch }
example : Fml Keys [] := spec[Keys]{ g }

/-- Which of `texts` parse in the syntax category `cat`. -/
def parses (cat : Lean.Name) (texts : List String) : CoreM (List Bool) :=
  texts.mapM fun text => return (runParserCategory (← getEnv) cat text).isOk

-- The hash that `predictDeterministicAddress` returns, and a cast of a bound salt; `\old` is a clause's.
/-- info: [false, false, true] -/
#guard_msgs in #eval parses `spec_expr
  ["\\result == keccak256(b)", "cloneOf[bytes32(s)] == 0", "cloneOf[s] == \\old(cloneOf[s])"]
-- `\old` in a loop invariant, which "the batch keeps every used salt" needs.
/-- info: [false] -/
#guard_msgs in #eval parses `sol_expr ["cloneOf[s] == \\old(cloneOf[s])"]
end Solidity.Examples.Stress.ClonesFactory.Blockers

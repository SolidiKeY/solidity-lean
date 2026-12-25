import Solidity.Semantics.Run
import Solidity.Syntax.Splice

/-!
# Mutation kills: hoisting and evaluation order in the elaborator

Each example runs an elaborated program, or pins a refusal, that changes under a
one-change mutant of a definition of `Syntax/Elab/Stmt.lean` or `Syntax/Elab/Arms.lean`
which the elaborator's example modules did not notice (mutation run of the protocol in
`docs/audits/direction-tools/mutation-run/`).  A run that depends on evaluation order
states the order of the pinned solc 0.8.38, legacy (`Order`) or IR (`OrderIR`).
-/

namespace Solidity.Examples.MutationKills.ElabHoisting

open Semantics

/-- Functions whose effects record the order they ran in, mostly in the digits of `c`. -/
def Order : Contract := contract!{
  struct Pt { uint a; uint b; }
  error Bad(uint a, uint b);
  mapping(uint => uint) mp; mapping(uint => uint) mq;
  uint[] xs; uint[][] grid; uint8 small; uint8[] bs; uint c; uint[2][] rows; bytes4 b4; uint ini = 4; address who;
  function (uint) returns (uint) sf;
  constructor(uint v) { c = v + ini; }
  function dbl(uint v) returns (uint) { return 2 * v; }
  function trp(uint v) returns (uint) { return 3 * v; }
  function next() returns (uint) { c = c * 10 + 1; return c; }
  function flag(bool b) returns (bool) { c = c * 10 + 2; return b; }
  function two() returns (uint, uint) { c = c * 10 + 2; return (c, c + 1); }
  function mem() returns (uint[] memory) { c = c + 1; uint[] memory a = new uint[](3); return a; }
  function setF() returns (uint) { sf = trp; return 5; }
  function pick() returns (function (uint) returns (uint)) { c = c + 1; return dbl; }
  function panics() returns (uint) { assert(false); return 0; }
  function reverts() returns (uint) { require(false); return 0; }
  function arr() returns (uint[] storage) { c = c * 10 + 3; return xs; }
  function over(uint8 v) returns (uint8) { return v + 1; }
  function unset1() returns (uint) { function (uint) returns (uint) h; return h(1); }
  function unset2() returns (uint) { function (uint) returns (uint[] memory) h; uint[] memory a = h(1); return a.length; }
  function unset3() returns (uint) { function (uint) returns (uint, uint) h; uint a; uint b; (a, b) = h(1); return a; }
  function incOver() returns (uint) { uint8 v = 255; uint y = v++; return y; }
  function why() returns (string memory) { c = 9; return "x"; }
  function mod0(uint k) returns (uint) { return addmod(1, 2, k); }
  function pow(uint a, uint b) returns (uint) { return a ** b; }
  function divs(uint z) returns (uint) { return 1 / z; }
  function powOrder() returns (uint) { return divs(0) ** panics(); }
  function byteAt(uint i) returns (bytes1) { bytes4 b = 0x01020304; return b[i]; }
  function sender() returns (address) { return msg.sender; }
  function outer() returns (address) { return sender(); }
  function inTwice() returns (uint) { address a = sender(); address y; try this.sender() returns (address r) { y = r; } catch { }; address d = sender(); return (a == d && y == address(this)) ? 1 : 0; }
  function decode(uint n) returns (uint) { bytes memory e = abi.encode(n); bytes memory b = abi.decode(e, (bytes)); return b.length; }
  function decode2(uint n) returns (uint) { bytes memory e = abi.encode(uint(32), n); bytes memory b = abi.decode(e, (bytes)); return b.length; }
  function item(uint[] calldata v, uint i) returns (uint) { return v[1:3][i]; }
  function mid(uint[] calldata v) returns (uint) { uint[] memory a = v[1:3]; return a[0] * 10 + a[1]; }
  function sliceMid() returns (uint) { uint[] memory a = new uint[](4); a[1] = 5; a[2] = 7; return mid(a); }
  function wide() returns (uint8) { return 7; }
  string st = "ab";
  function (uint[] memory, uint) returns (uint) hs;
  function fst(uint[] memory a, uint v) returns (uint) { return a[0]; }
  function touch() returns (uint) { xs[0] = 9; return 1; }
  function setH() { hs = fst; }
  function deep(uint k) returns (uint) { return grid[5][2 ** k]; }
  function deepIR(uint k) returns (uint) { return grid[5][2 ** k]; }
  function item1(uint[] memory a, uint i) returns (uint) { return item(a, i); }
  function item2() returns (uint) { uint[] memory a = new uint[](4); return item(a, 2); }
  function wr() returns (uint) { b4 = 0x0a0b0c0d; return 0; }
}
/-- Its `receive` always reverts, with a reason. -/
def Refuser : Contract := contract!{ uint c; function receive() { c = 1; require(false, "no"); } }
/-- `Order` under solc's IR pipeline. -/
def OrderIR : Contract := { Order with evalOrder := .viaIR }

/-- The run ends normally: every `assert` in the block holds. -/
abbrev ends {C : Contract} {Γ : Ctx} (P : Prog C [] Γ) : Bool :=
  (Prog.run { State.init C with tx := { (State.init C).tx with selfAddress := ⟨7, by decide⟩, msgSender := ⟨9, by decide⟩ } } P).isOk
/-- How the run halts, if it does. -/
abbrev halts {C : Contract} {Γ : Ctx} (P : Prog C [] Γ) := (Prog.run (State.init C) P).halt?

/-! ## Calls through function values -/

/-- `dispatchCaptures` captures the callee even when it is pure: the IR pipeline reads `sf`
before the argument reassigns it. -/
theorem callee_before_argument_IR : ends (sol[OrderIR]{
    sf = dbl; uint y = sf(setF()); assert(y == 10); }) = true := by
  decide +kernel

-- `extDispatchWith` captures an effectful argument at its parameter's type, which refuses a
-- `uint` where a `uint8` is taken.
/-- error: Solidity elaboration failed: next returns a uint, where a uint8 is expected -/
#guard_msgs in example := sol[Order]{ function (uint8) external returns (uint) h; uint y = h(next()); }

/-- `callValueWith` evaluates the callee `pick()` once. -/
theorem callee_once : ends (sol[Order]{
    uint y = pick()(4); assert(y == 8); assert(c == 1); }) = true := by
  decide +kernel

/-- `fnMemoryDispatchWith`: an unset function value panics with `0x51`. -/
theorem unset_memory_pointer : ends (sol[Order]{
    try this.unset2() returns (uint r) { assert(false); }
    catch Panic(uint p) { assert(p == 81); } catch { assert(false); } }) = true := by
  decide +kernel

/-- `fnTupleDispatchWith`: an unset function value panics with `0x51`. -/
theorem unset_tuple_pointer : ends (sol[Order]{
    try this.unset3() returns (uint r) { assert(false); }
    catch Panic(uint p) { assert(p == 81); } catch { assert(false); } }) = true := by
  decide +kernel

-- `elabStorageCallWith` names the refusal of a memory return bound to a storage alias.
/-- error: Solidity elaboration failed: mem returns a memory reference, not a storage reference -/
#guard_msgs in example := sol[Order]{ uint[] storage a = mem(); }

/-! ## Prefixes and guards -/

/-- `hoistTopWith` keeps the operand's effect before a negation. -/
theorem negation_keeps_prefix : ends (sol[Order]{
    uint i = 0; bool b = !(i++ == 0); assert(!b); assert(i == 1); }) = true := by
  decide +kernel

/-- `abiMemBytesWith` keeps the copy of storage bytes into memory. -/
theorem storage_bytes_copied : ends (sol[Order]{
    st = "ab"; bytes4 h = bytes4(bytes(st)); assert(h == 0x61620000); }) = true := by
  decide +kernel

/-- `abiDecodeBytesWith`: an offset past the data reverts without a panic. -/
theorem decode_offset_bound : ends (sol[Order]{
    try this.decode(64) returns (uint r) { assert(false); }
    catch Panic(uint p) { assert(false); } catch { } }) = true := by
  decide +kernel

/-- `abiDecodeBytesWith`: a length past the data reverts without a panic. -/
theorem decode_length_bound : ends (sol[Order]{
    try this.decode2(1) returns (uint r) { assert(false); }
    catch Panic(uint p) { assert(false); } catch { } }) = true := by
  decide +kernel

-- `loopExprWith` refuses an invariant whose narrow sum needs an overflow check before it.
/-- error: Solidity elaboration failed: (small + 1) <= 10: a loop's invariant needs a statement before it (an effect, a call, a cast, a narrow operation or a constructor), and is evaluated again each iteration -/
#guard_msgs in example := sol[Order]{
  uint i = 0;
  /// @custom:key invariant small + 1 <= 10
  while (i < 3) { i = i + 1; }
 }

/-- `elabCallReceiverPushWith` evaluates the pushed operand once, after the getter. -/
theorem push_operand_once : ends (sol[Order]{
    arr().push(next()); assert(c == 31); assert(xs[0] == 31); }) = true := by
  decide +kernel

/-- `elabValueCallWith`: a `receive` that reverts with a reason makes `ok` false. -/
theorem failed_receive : ends (sol[Refuser]{
    (bool ok, ) = payable(this).call{value: 0}(""); assert(!ok); }) = true := by
  decide +kernel

-- `elabCtorWith` refuses a deployment inside a branch.
/-- error: Solidity elaboration failed: constructor(…) in a function's body or a block: only a program's own statements deploy -/
#guard_msgs in example := sol[Order]{ if (true) { constructor(1); } }

/-! ## Axioms -/

/-- info: 'Solidity.Examples.MutationKills.ElabHoisting.callee_before_argument_IR' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms callee_before_argument_IR
/-- info: 'Solidity.Examples.MutationKills.ElabHoisting.callee_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms callee_once
/-- info: 'Solidity.Examples.MutationKills.ElabHoisting.unset_memory_pointer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms unset_memory_pointer
/-- info: 'Solidity.Examples.MutationKills.ElabHoisting.unset_tuple_pointer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms unset_tuple_pointer
/-- info: 'Solidity.Examples.MutationKills.ElabHoisting.negation_keeps_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms negation_keeps_prefix
/-- info: 'Solidity.Examples.MutationKills.ElabHoisting.storage_bytes_copied' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms storage_bytes_copied
/-- info: 'Solidity.Examples.MutationKills.ElabHoisting.decode_offset_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms decode_offset_bound
/-- info: 'Solidity.Examples.MutationKills.ElabHoisting.decode_length_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms decode_length_bound
/-- info: 'Solidity.Examples.MutationKills.ElabHoisting.push_operand_once' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms push_operand_once
/-- info: 'Solidity.Examples.MutationKills.ElabHoisting.failed_receive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms failed_receive

end Solidity.Examples.MutationKills.ElabHoisting

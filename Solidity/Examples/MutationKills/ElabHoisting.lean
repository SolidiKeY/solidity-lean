import Solidity.Semantics.Run
import Solidity.Syntax.Splice

/-!
# Mutation kills: hoisting and evaluation order in the elaborator

Each check below fails under a one-change mutant of a definition of `Syntax/Elab/Stmt.lean`
or `Syntax/Elab/Arms.lean` that no existing example was found to notice (mutation run of the
protocol in `docs/audits/direction-tools/mutation-run/`).  Most run an elaborated program;
the others pin a refusal, call an entry point that no source program reaches that way, or
state an equation of a definition.  A run that depends on evaluation order states the order
of the pinned solc 0.8.38, legacy (`Order`) or IR (`OrderIR`).
-/

namespace Solidity.Examples.MutationKills.ElabHoisting

open Semantics

/-- Functions whose effects record the order they ran in, mostly in the digits of `c`. -/
def Order : Contract := contract!{
  struct Pt { uint a; uint b; }
  error Bad(uint a, uint b);
  mapping(uint => uint) mp; mapping(uint => uint) mq;
  uint[] xs; uint[][] grid; bytes4[] b4s; string st; uint8 small; uint c;
  function (uint) returns (uint) sf;
  constructor(uint v) { c = v; }
  function dbl(uint v) returns (uint) { return 2 * v; }
  function trp(uint v) returns (uint) { return 3 * v; }
  function next() returns (uint) { c = c * 10 + 1; return c; }
  function flag(bool b) returns (bool) { c = c * 10 + 2; return b; }
  function arr() returns (uint[] storage) { c = c * 10 + 3; return xs; }
  function mem() returns (uint[] memory) { c = c + 1; uint[] memory a = new uint[](3); return a; }
  function setF() returns (uint) { sf = trp; return 5; }
  function pick() returns (function (uint) returns (uint)) { c = c + 1; return dbl; }
  function unset2() returns (uint) {
    function (uint) returns (uint[] memory) h; uint[] memory a = h(1); return a.length;
  }
  function unset3() returns (uint) {
    function (uint) returns (uint, uint) h; uint a; uint b; (a, b) = h(1); return a;
  }
  function mod0(uint k) returns (uint) { return addmod(1, 2, k); }
  function pow(uint a, uint b) returns (uint) { return a ** b; }
  function uncheckedPow(uint n) returns (uint) { unchecked { return pow(2, n); } }
  function byteAt(uint i) returns (bytes1) { bytes4 b = 0x01020304; return b[i]; }
  function deepByte(uint k) returns (bytes1) { return b4s[5][2 ** k]; }
  function sender() returns (address) { return msg.sender; }
  function last(uint a, uint b, uint d, uint e, uint x) returns (uint) { return x; }
  function mid(uint n) returns (uint) { return last(0, 0, 0, 0, 2 ** n + 1); }
  function outer(uint n) returns (uint) { return mid(n); }
  function readBad() returns (uint) { require(true, Bad(xs[3], 1)); return 1; }
  function decode(uint n) returns (uint) {
    bytes memory e = abi.encode(n); bytes memory b = abi.decode(e, (bytes)); return b.length;
  }
  function decode2(uint n) returns (uint) {
    bytes memory e = abi.encode(uint(32), n); bytes memory b = abi.decode(e, (bytes));
    return b.length;
  }
}
/-- Its `receive` always reverts, with a reason. -/
def Refuser : Contract := contract!{ uint c; function receive() { c = 1; require(false, "no"); } }
/-- `Order` under solc's IR pipeline. -/
def OrderIR : Contract := { Order with evalOrder := .viaIR }

/-- A contract at `7`, called by `9`. -/
abbrev start (C : Contract) : State C [] :=
  { State.init C with
    tx := { (State.init C).tx with selfAddress := ⟨7, by decide⟩, msgSender := ⟨9, by decide⟩ } }

/-- The run ends normally: every `assert` in the program holds. -/
abbrev ends {C : Contract} {Γ : Ctx} (P : Prog C [] Γ) : Bool := (Prog.run (start C) P).isOk

/-- How the run halts, if it does. -/
abbrev halts {C : Contract} {Γ : Ctx} (P : Prog C [] Γ) : Option THalt :=
  (Prog.run (start C) P).halt?

/-! ## Calls through function values -/

/-- `dispatchCaptures` captures even a pure callee in the IR pipeline, which reads `sf` before
the argument reassigns it. -/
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

-- `elabTupleWith` names the refusal of a tuple target with an effect.
/-- error: Solidity elaboration failed: xs[i++]: a tuple's target with an effect -/
#guard_msgs in example := sol[Order]{ xs.push(5); uint i = 0; uint x; (xs[i++], x) = (1, 2); }

/-- `hoistWith`: a zero modulus panics with `0x12`. -/
theorem modulus_panic : ends (sol[Order]{
    try this.mod0(0) returns (uint r) { assert(false); }
    catch Panic(uint p) { assert(p == 18); } catch { assert(false); } }) = true := by
  decide +kernel

/-- `hoistWith`: an index past a `bytes4` panics with `0x32`. -/
theorem bytes_index_panic : ends (sol[Order]{
    try this.byteAt(4) returns (bytes1 r) { assert(false); }
    catch Panic(uint p) { assert(p == 50); } catch { assert(false); } }) = true := by
  decide +kernel

/-! ## Operand order -/

/-- `hoistWith` forces a mapping alias before the index rebinds it: `p` is still `mp` when it is
read. -/
theorem rebound_alias_base : ends (sol[Order]{
    mapping(uint => uint) storage p = mp; mp[1] = 5; mq[1] = 6;
    uint y = p[(p = mq)[1] - 5]; assert(y == 5); }) = true := by
  decide +kernel

/-- `hoistWith` evaluates only the taken branch of a conditional string: `flag` never runs. -/
theorem string_branch_not_taken : ends (sol[Order]{
    bool b = true; string memory s = b ? "ab" : (flag(true) ? "c" : "d");
    assert(c == 0); assert(bytes(s).length == 2); }) = true := by
  decide +kernel

/-- `hoistWith` evaluates only the taken branch of a conditional array: `mem` never runs. -/
theorem array_branch_not_taken : ends (sol[Order]{
    bool b = true; uint[] memory q = new uint[](1);
    uint[] memory a = b ? q : mem(); assert(c == 0); assert(a.length == 1); }) = true := by
  decide +kernel

/-- `hoistWith`: legacy solc evaluates the operands of `addmod` right to left. -/
theorem modular_right_operand_first : ends (sol[Order]{
    uint i = 1; uint y = addmod(i++, i, 10); assert(y == 2); }) = true := by
  decide +kernel

/-- `hoistWith` reads the indexed `bytes4` before the index: the missing element panics with
`0x32`, not the power with `0x11`. -/
theorem bytes_base_first : ends (sol[Order]{
    try this.deepByte(300) returns (bytes1 r) { assert(false); }
    catch Panic(uint p) { assert(p == 50); } catch { assert(false); } }) = true := by
  decide +kernel

/-- `hoistWith` captures an assignment's value once: `x = x + 1` used as a value is not
evaluated again. -/
theorem assignment_value : ends (sol[Order]{
    uint x = 1; uint y = (x = x + 1); assert(x == 2); assert(y == 2); }) = true := by
  decide +kernel

-- `hoistWith` refuses named struct arguments with an effect out of the members' order.
/-- error: Solidity elaboration failed: Pt({…}): an argument with an effect, out of the members' order -/
#guard_msgs in example := sol[Order]{ uint i = 0; Pt memory p = Pt({b: i++, a: i}); }

/-- `hoistStmtWith` captures the added value before the target's index changes it: `xs[0] += 0`.
-/
theorem compound_value_before_target : ends (sol[Order]{
    xs.push(5); xs.push(6); uint i = 0; xs[i++] += i; assert(xs[0] == 5);
    assert(xs[1] == 6); }) = true := by
  decide +kernel

/-- `hoistStmtWith` captures the added value before the pushed row's index changes it. -/
theorem push_compound_value_first : ends (sol[Order]{
    grid.push(); grid.push(); uint i = 0; grid[i++].push() += i;
    assert(grid[0][0] == 0); }) = true := by
  decide +kernel

/-- `hoistStmtWith` still reads a discarded `addmod` in the IR pipeline: a zero modulus fails
(the model reports a top-level failure as `.revert`; solc panics with `0x12`). -/
theorem discarded_modulus_IR : halts (sol[OrderIR]{
    uint k = 0; addmod(1, 2, k); }) = some .revert := by
  decide +kernel

/-- `hoistStmtWith` hoists the pushed base before the target. solc refuses this target, which is
no lvalue; on the targets it accepts the two orders agree. -/
theorem push_target_after_base : ends (sol[Order]{
    uint x; uint i = 0; grid.push(); (x = i) = grid[i++].push(); assert(x == 1); }) = true := by
  decide +kernel

/-- `hoistStmtWith` captures a `send` receiver before the amount changes its index: `q[1]` does
not exist. -/
theorem receiver_before_amount : ends (sol[Order]{
    address payable[1] memory q; uint i = 0; bool ok = q[i].send(i++);
    assert(i == 1); }) = true := by
  decide +kernel

/-! ## Callee frames -/

/-- `calleeBody` gives a self-call's body its own frame: `msg.sender` is the contract. -/
theorem self_call_sender : ends (sol[Order]{
    address s = msg.sender; address y;
    try this.sender() returns (address r) { y = r; } catch { };
    assert(y == address(this)); assert(y != s); }) = true := by
  decide +kernel

/-- `inlinedBody` checks a callee called from an `unchecked` block. -/
theorem callee_checked : ends (sol[Order]{
    try this.uncheckedPow(256) returns (uint r) { assert(false); }
    catch Panic(uint p) { assert(p == 17); } catch { assert(false); } }) = true := by
  decide +kernel

/-! ## Statements -/

/-- `elabStmtPWith`: in a self-call a `require` that holds still reads its error's arguments,
and panics with `0x32`. -/
theorem self_require_reads_arguments : ends (sol[Order]{
    try this.readBad() returns (uint r) { assert(false); }
    catch Panic(uint p) { assert(p == 50); } catch { assert(false); } }) = true := by
  decide +kernel

/-- `elabStmt1With` checks the width of `v` in `y = v++` (solc panics with `0x11`). -/
theorem narrow_increment_value : halts (sol[Order]{
    uint8 v = 255; uint y; y = v++; }) = some .revert := by
  decide +kernel

/-! ## Shared callees -/

-- `elabCallRetWith` numbers `mid` apart in a self-call's frame, where the power has more
-- captures: sharing the plain call's numbering makes `outer` an unknown call.
#guard ends (sol[Order]{
  uint u = mid(3); try this.outer(3) returns (uint r) { assert(r == 9); }
  catch { assert(false); } })

/-! ## The public entry points -/

/-- An entry point's refusal on `Order`, from the locals `Γ` and the index `k`. -/
def refusal {α : Type} (m : ElabM α) (Γ : ECtx := []) (k : Nat := 0) : Option String :=
  match m.runFrom' { funs := Order.funs } (Γ, k) with
  | .error e => some e
  | .ok _ => none

/-- An entry point's output on `Order`, from no locals. -/
def output {α : Type} (m : ElabM (SProg Order × α)) : Option α :=
  (m.runFrom' { funs := Order.funs } ([], 0)).toOption.map (·.2)

-- `hoistPair` returns its operands in the order they are given.
#guard output (hoistPair Order (.num 1) (.num 2)) matches some (.num 1, .num 2)

-- `hoistBinop` keeps the left operand on the left.
#guard output (hoistBinop Order .sub (.num 2) (.num 1)) matches some (.binop .sub (.num 2) (.num 1))

-- `hoistAssign` keeps the target on the left.
#guard output (hoistAssign Order (.name "c") (.num 1)) matches some (.assign (.name "c") (.num 1))

/-- The first check of a decoded byte string: `n` head words must be present. -/
def decodeCheck (n : Nat) : ElabM (SProg Order × List String) := do
  let _ ← elabStmtsP Order [.declMemory (.named "bytes") "e" none]
  let (P, _) ← abiDecodeBytes Order "bytes" "e" 0 n
  pure ([], (P.take 1).map fun s => s.s.toStr s.Γ.names)

-- `abiDecodeBytes` takes the head's offset before its number of words.
#guard output (decodeCheck 2) == some ["require(e.length >= 64);"]

-- `abiEncodeWith` itself refuses to concatenate a word as a string (a source program is
-- refused before it gets there).
#guard refusal (abiEncode Order false true [.num 1] [none]) == some "string.concat takes `string`s"

-- `elabCallRetCore` refuses an argument that reads the name its first parameter gets
-- (`se1`, from the index 1); fresh numbering keeps source programs away from it.
#guard refusal (k := 1) (Γ := [("se1", .val .uint)]) (elabCallRet Order "pow"
  [.num 1, .binop .add (.name "se1") (.num 1)] none) ==
  some "pow: an argument reads a parameter"

/-- A function with a memory return does not end with its call, whatever its return types say. -/
theorem retMem_not_endsWithCall {d : FunDecl} (h : d.retMem = true) : d.endsWithCall = false := by
  simp [FunDecl.endsWithCall, h]

attribute [local irreducible] fnDispatchWith fnMemoryDispatchWith in
/-- `elabRecWithProducers` takes the function-value dispatch from the producer record. -/
theorem producers_fnDispatch (C : Contract) (rc : ElabRec C) (pr : PanicProducerRec C)
    (h ty : String) (args : List RawExpr) (res : Option (Var × PrimTy)) (w : Nat) (new : Bool) :
    (elabRecWithProducers C rc pr).fnDispatch h ty args res w new =
      fnDispatchWith C pr h ty args res w new := rfl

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
/-- info: 'Solidity.Examples.MutationKills.ElabHoisting.modulus_panic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms modulus_panic
/-- info: 'Solidity.Examples.MutationKills.ElabHoisting.bytes_index_panic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms bytes_index_panic
/-- info: 'Solidity.Examples.MutationKills.ElabHoisting.rebound_alias_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms rebound_alias_base
/-- info: 'Solidity.Examples.MutationKills.ElabHoisting.string_branch_not_taken' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms string_branch_not_taken
/-- info: 'Solidity.Examples.MutationKills.ElabHoisting.array_branch_not_taken' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms array_branch_not_taken
/-- info: 'Solidity.Examples.MutationKills.ElabHoisting.modular_right_operand_first' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms modular_right_operand_first
/-- info: 'Solidity.Examples.MutationKills.ElabHoisting.bytes_base_first' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms bytes_base_first
/-- info: 'Solidity.Examples.MutationKills.ElabHoisting.assignment_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms assignment_value
/-- info: 'Solidity.Examples.MutationKills.ElabHoisting.compound_value_before_target' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms compound_value_before_target
/-- info: 'Solidity.Examples.MutationKills.ElabHoisting.push_compound_value_first' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms push_compound_value_first
/-- info: 'Solidity.Examples.MutationKills.ElabHoisting.discarded_modulus_IR' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms discarded_modulus_IR
/-- info: 'Solidity.Examples.MutationKills.ElabHoisting.push_target_after_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms push_target_after_base
/-- info: 'Solidity.Examples.MutationKills.ElabHoisting.receiver_before_amount' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms receiver_before_amount
/-- info: 'Solidity.Examples.MutationKills.ElabHoisting.self_call_sender' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms self_call_sender
/-- info: 'Solidity.Examples.MutationKills.ElabHoisting.callee_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms callee_checked
/-- info: 'Solidity.Examples.MutationKills.ElabHoisting.self_require_reads_arguments' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms self_require_reads_arguments
/-- info: 'Solidity.Examples.MutationKills.ElabHoisting.narrow_increment_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms narrow_increment_value
/-- info: 'Solidity.Examples.MutationKills.ElabHoisting.retMem_not_endsWithCall' depends on axioms: [propext] -/
#guard_msgs in #print axioms retMem_not_endsWithCall
/-- info: 'Solidity.Examples.MutationKills.ElabHoisting.producers_fnDispatch' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms producers_fnDispatch

end Solidity.Examples.MutationKills.ElabHoisting

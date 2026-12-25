import Solidity.Tools.Run
import Solidity.Semantics.RunFuel

/-!
# Mutation kills: modifiers, returns and `unchecked` in the elaborator

Each check below states a rule of Solidity, or a refusal of this elaborator, that one small
change (a mutant) of a pass of `Syntax/Elab/Lower.lean` breaks, where no library module run
against the mutant failed (mutation run of the protocol in
`docs/audits/direction-tools/mutation-run/`).  The docstrings name the change; those that
name none are controls.  Ten of the changes to modifier slots also fail
`tests/upstream/ModifierFrames.lean`, which no build or CI job runs.

Most are kernel-checked runs: `sol[C]{ … }` is elaborated, so its calls are inlined by the
passes, and the typed program runs from `entry C` to its end, where every `assert` in it has
held (`argument_narrow` shows a run that does not).  They say nothing of other entry states.
The checks marked `#guard` are evaluated, not proved: they go through a `partial` definition
or a type's spelling, which the kernel does not unfold.
-/

namespace Solidity.Examples.MutationKills.ElabModifiersReturns

open Solidity Semantics

/-- The initial state of `C` at address 1, called by address 2 with value 7. -/
def entry (C : Contract) : State C [] :=
  { State.init C with
    tx := { selfAddress := ⟨1, rfl⟩, msgSender := ⟨2, rfl⟩, msgValue := ⟨7, rfl⟩ } }

/-- From `entry C`, `P` ends normally, no loop taking more than 64 turns: no `assert` in it
fails and nothing reverts uncaught. -/
abbrev Holds {C : Contract} {Γ : Ctx} (P : Prog C [] Γ) : Prop :=
  (P.runF 64 (entry C)).isOk = true

/-- Why the elaborator refuses `code` in `C`, if it does. -/
def refusal (C : Contract) (code : List RawStmt) : Option String :=
  match elabProgS C code with
  | .ok _ => none
  | .error e => some e

/-! ## The placeholder `_;` at each depth (`RawStmt.fillHole`) -/

def Holes : Contract := contract!{
  uint total;
  modifier elseHole(bool b) { if (b) { total = 1; } else { _; } }
  modifier blockHole() { { _; } }
  modifier stopAt(uint n, uint m) {
    for (uint i = 0; i < m; i++) { if (i == n) { return; } _; }
    total += 100;
  }
  function inElse(bool b) elseHole(b) { total += 7; }
  function inBlock() blockHole { total += 7; }
  function inLoop(uint n) stopAt(n, 5) { total += 7; }
  function g(uint a) returns (uint r) { require(a < 5); r = a + 1; }
  function why() returns (uint r) { revert("no"); }
  modifier okHole(uint a) {
    try this.g(a) returns (uint v) { total = v; _; } catch { total = 100; }
  }
  modifier otherHole(uint a) {
    try this.g(a) returns (uint v) { total = v; } catch { _; }
  }
  modifier errorHole() {
    try this.why() returns (uint v) { total = v; }
    catch Error(string memory s) { _; } catch { total = 3; }
  }
  function inOk(uint a) okHole(a) { total += 50; }
  function inOther(uint a) otherHole(a) { total += 50; }
  function inError() errorHole { total += 50; }
}

/-- The body runs in the `else` branch.  Mutant: that hole left. -/
theorem hole_else : Holds sol[Holes]{
    inElse(false); assert(total == 7); inElse(true); assert(total == 1); } := by
  decide +kernel

/-- The body runs in a nested block.  Mutant: that hole left. -/
theorem hole_block : Holds sol[Holes]{ inBlock(); assert(total == 7); } := by decide +kernel

/-- A `return` in a modifier's loop ends the modifier: neither a later turn nor the code
after the loop runs.  Mutants: the hole left in a loop already lowered; the loop's `return`
not lowered to a flag. -/
theorem hole_loop : Holds sol[Holes]{
    inLoop(2); assert(total == 14); inLoop(9); assert(total == 149); } := by
  decide +kernel

/-- The body runs in a `try`'s success clause.  Mutant: that hole left. -/
theorem hole_ok : Holds sol[Holes]{
    inOk(1); assert(total == 52); inOk(9); assert(total == 100); } := by
  decide +kernel

/-- The body runs in the last `catch`.  Mutant: that hole left. -/
theorem hole_other : Holds sol[Holes]{
    inOther(1); assert(total == 2); inOther(9); assert(total == 52); } := by
  decide +kernel

/-- The body runs in `catch Error`.  Mutant: that hole left. -/
theorem hole_error : Holds sol[Holes]{ inError(); assert(total == 50); } := by decide +kernel

/-- The body runs in a block with its overflow mode set.  Mutant: that hole left. -/
theorem hole_checked (inner : List RawStmt) (o : OFMode) :
    RawStmt.fillHole inner (.checked o [.hole]) = .ok (.checked o [.block inner]) := by
  simp [RawStmt.fillHole]
  rfl

-- A `_;` at any depth inside `unchecked` is refused.  Mutant: looked for at the top only.
#guard ((RawStmt.unchecked [.block [.hole]]).fillHole []).isOk == false
#guard ((RawStmt.unchecked [.block [.brk]]).fillHole []).isOk

/-! ## Names a block with a `return` declares (`RawStmt.declaredAll`) -/

-- `{ (bool x, ) = …; return; } …` spliced into the statements after it would capture their
-- `x`: refused, a limit of the model.  Mutant: the names of a tuple declaration forgotten.
#guard (lowerReturns [] [.block [.tupleDecl [some (.named "bool", "x"), none] (.name "e"), .ret none],
  .assert (.name "x")]).isOk == false
#guard (lowerReturns [] [.block [.tupleDecl [some (.named "bool", "x"), none] (.name "e"), .ret none],
  .assert (.name "y")]).isOk

/-! ## Modifier parameters (`wrapMod`) -/

def Args : Contract := contract!{
  uint total; uint8[] small;
  function bump() returns (uint r) { total += 1; r = total; }
  modifier one(uint a) { total += a; _; }
  modifier two(uint a, uint b) { total = a * 10 + b; _; }
  modifier inStorage(uint8[] storage m) { m[0] += 1; _; }
  function surplus() one(1, 2) { }
  function pair() two(bump(), bump()) { }
  function viaStorage() inStorage(small) { }
}

/-- A modifier's arguments are evaluated left to right, as by solc.  Mutant: right to left. -/
theorem argument_order : Holds sol[Args]{ pair(); assert(total == 12); } := by decide +kernel

/-- An element of a `uint8[]` parameter overflows at 256.  Mutant: its width forgotten. -/
theorem argument_narrow : ¬ Holds sol[Args]{ small.push(255); viaStorage(); } := by
  decide +kernel

/-- Below 255 the same call succeeds. -/
theorem argument_narrow_fits : Holds sol[Args]{ small.push(254); viaStorage(); } := by
  decide +kernel

-- A surplus argument is refused.  Mutant: only a missing one is.
#guard refusal Args (sol_raw!{ surplus(); }) == some "modifier one takes 1 arguments, not 2"

/-! ## Slots of a placeholder call in the viaIR pipeline (`modifierFrame`) -/

def Slots : Contract := contract!{
  enum E { A, B }
  uint total; uint[] data; uint[] other;
  mapping(string => uint) names;
  modifier twice() { _; _; }
  modifier skip(bool b) { if (!b) { _; } }
  modifier zero(uint a) { if (a == 0) { _; } }
  modifier plain(uint a) { _; }
  function result() twice returns (uint r) { r += 1; }
  function parameter(uint a) twice returns (uint r) { r = a; a += 1; }
  function inMemory(uint[] memory a) twice { a[0] += 1; a = new uint[](1); }
  function inStorage(uint[] storage a) twice { a[0] += 1; a = other; }
  function useStorage() { inStorage(data); }
  function keyed(mapping(string => uint) storage m) twice { total += 1; }
  function useKeyed() { keyed(names); }
  function packed(E e) twice returns (uint r) { r = abi.encodePacked(e).length; }
  function text(string memory s) twice returns (uint r) { r = bytes(s).length; }
  function increase(uint a) returns (uint r) { r = a + 1; }
  function invoke(function (uint) returns (uint) h) twice returns (uint r) { r = h(7); }
  function useApply() returns (uint r) { r = invoke(increase); }
  function skipped() zero(++r) returns (uint r) { }
  function passed() plain(++r) skip(true) returns (uint r) { }
}

/-- `Slots` in the viaIR pipeline, where each `_;` is a call with slots of its own. -/
def SlotsIR : Contract := { Slots with evalOrder := .viaIR }

/-- Each `_;` starts from the return value the modifier was entered with.  Mutant: started
from the current one. -/
theorem slot_result : Holds sol[SlotsIR]{ uint r = result(); assert(r == 1); } := by
  decide +kernel

/-- Each `_;` has its own copy of a parameter.  Mutants: one copy shared by all; the copy
read from the parameter's source name. -/
theorem slot_parameter : Holds sol[SlotsIR]{ uint r = parameter(3); assert(r == 3); } := by
  decide +kernel

/-- The legacy pipeline runs the body again with the same parameters and return variables. -/
theorem legacy_parameter : Holds sol[Slots]{ uint r = parameter(3); assert(r == 4); } := by
  decide +kernel

/-- The copy of a `memory` parameter names the same array.  Mutant: the locations of the
copies swapped. -/
theorem slot_memory : Holds sol[SlotsIR]{
    uint[] memory a = new uint[](1); inMemory(a); assert(a[0] == 2); } := by
  decide +kernel

/-- The copy of a `storage` parameter names the same array.  Mutant: copied as a `memory`
one. -/
theorem slot_storage : Holds sol[SlotsIR]{
    data.push(); other.push(); useStorage(); assert(data[0] == 2 && other[0] == 0); } := by
  decide +kernel

/-- A `string`-keyed mapping is a parameter like another.  Mutant: its key's mark lost. -/
theorem slot_mapping : Holds sol[SlotsIR]{ useKeyed(); assert(total == 2); } := by
  decide +kernel

/-- An enum's copy still packs into one byte.  Mutant: its mark lost. -/
theorem slot_enum : Holds sol[SlotsIR]{ uint r = packed(E.B); assert(r == 1); } := by
  decide +kernel

/-- A `string`'s copy is a `string`.  Mutant: its mark lost. -/
theorem slot_string : Holds sol[SlotsIR]{ uint r = text("abc"); assert(r == 3); } := by
  decide +kernel

/-- The copy of a function value can be called.  Mutant: its type lost. -/
theorem slot_function : Holds sol[SlotsIR]{ uint r = useApply(); assert(r == 8); } := by
  decide +kernel

/-- In viaIR, what a modifier's argument assigns to the return variable reaches the caller only
through that modifier's `_;`: if none runs, the entry value is returned (`skipped`); if one
does, the assigned value is, even where an inner modifier skips the body (`passed`).
Mutants: the entry value not restored; the slots filled before the arguments are evaluated,
or from the saved value. -/
theorem slot_argument : Holds sol[SlotsIR]{
    uint r = skipped(); assert(r == 0); uint s = passed(); assert(s == 1); } := by
  decide +kernel

private def slotOk (ws : List (String × Nat)) (T : Ty) : Bool :=
  (modifierSlotTy Slots ws T "x").isOk

-- A slot whose marks no type spells is refused, whether a mark is lost or one is added.
-- Mutants: no comparison of the two shapes; a comparison in one direction only.
#guard slotOk [("x[]#bytes", 4), ("x[]", 32)] (.ref (.array .uint))
#guard slotOk [("x#unknown", 1)] .uint == false
#guard slotOk [("x[]#bytes", 4)] (.ref (.array .uint)) == false

/-- A frame with a `storage` return is refused, a limit of the model.  Mutant: `modifierFrame` accepts it (inside
`wrapMod` the same test comes first). -/
theorem slot_storage_return :
    ((modifierFrame Slots { params := [], rets := [("r", .ref (.array .uint))], body := [] }
      [] [("r", "r0")] []).runFrom { funs := [] } ([], 1)).isOk = false := by
  decide +kernel

/-! ## `unchecked { … }` (`uncheckStmts`) -/

def Wraps : Contract := contract!{
  uint[] xs;
  function ext(uint a) returns (uint r) { require(a > 5); r = a; }
  function why() returns (uint r) { revert("no"); }
}

/-- An `if`'s condition wraps.  Mutant: left checked. -/
theorem unchecked_condition : Holds sol[Wraps]{
    uint x = 0; unchecked { if (x - 1 > 5) { x = 7; } } assert(x == 7); } := by
  decide +kernel

/-- A `while`'s body wraps.  Mutant: left checked. -/
theorem unchecked_while : Holds sol[Wraps]{
    uint x = 0; uint n = 2;
    unchecked { uint i = 0; while (i < n) { x = x - 1; i++; } }
    assert(x == type(uint).max - 1); } := by
  decide +kernel

/-- A `do … while`'s body wraps.  Mutant: left checked. -/
theorem unchecked_do : Holds sol[Wraps]{
    uint x = 0; uint n = 2;
    unchecked { uint i = 0; do { x = x - 1; i++; } while (i < n); }
    assert(x == type(uint).max - 1); } := by
  decide +kernel

/-- A `while`'s condition wraps.  Mutant: left checked. -/
theorem unchecked_while_condition : Holds sol[Wraps]{
    uint x = 0; uint n = 5; unchecked { uint i = 0; while (i - 1 > n) { x = 7; i++; } }
    assert(x == 7); } := by
  decide +kernel

/-- A `for`'s update wraps.  Mutant: left checked. -/
theorem unchecked_for_update : Holds sol[Wraps]{
    uint x = 0; uint n = 6; unchecked { for (uint i = 5; i < n; i = i - 6) { x++; } }
    assert(x == 1); } := by
  decide +kernel

/-- A `for`'s condition wraps.  Mutant: left checked. -/
theorem unchecked_for_condition : Holds sol[Wraps]{
    uint x = 0; uint n = 5; unchecked { for (uint i = 0; i - 1 > n; i++) { x = 7; } }
    assert(x == 7); } := by
  decide +kernel

/-- The right side of `+=` wraps.  Mutant: left checked. -/
theorem unchecked_operand : Holds sol[Wraps]{
    uint x = 0; unchecked { x += x - 1; } assert(x == type(uint).max); } := by
  decide +kernel

/-- The index of an incremented element wraps.  Mutant: left checked. -/
theorem unchecked_index : Holds sol[Wraps]{
    xs.push(); uint z = 0; unchecked { xs[z - 1 + 1]++; } assert(xs[0] == 1); } := by
  decide +kernel

/-- The value added to a pushed element wraps.  Mutant: left checked. -/
theorem unchecked_push : Holds sol[Wraps]{
    uint z = 0; unchecked { xs.push() += z - 1; } assert(xs[0] == type(uint).max); } := by
  decide +kernel

/-- The arguments of a `try` wrap.  Mutant: left checked. -/
theorem unchecked_try : Holds sol[Wraps]{
    uint z = 0; unchecked { try this.ext(z - 1) { z = 1; } catch { z = 2; } }
    assert(z == 1); } := by
  decide +kernel

/-- `catch Error` wraps.  Mutant: left checked. -/
theorem unchecked_catch : Holds sol[Wraps]{
    uint z = 0;
    unchecked { try this.why() { z = 1; } catch Error(string memory) { z = z - 1; }
      catch { z = 2; } }
    assert(z == type(uint).max); } := by
  decide +kernel

/-- The elaborator refuses `v = x++` in `unchecked`, which Solidity accepts and wraps, rather
than leave it checked.  Mutant: accepted and left checked. -/
theorem unchecked_capture (v x : RawExpr) (op : IncDec) :
    (uncheckStmts [.assignIncDec v op x]).isOk = false := by
  simp [uncheckStmts]
  rfl

/-! ## A contract's external call to itself (`selfFrame`, `Stmt.selfCall?`) -/

def Self : Contract := contract!{
  uint total;
  function who(bool b) returns (bool r) {
    r = msg.sender == address(this);
    if (b) { r = msg.sender != address(this); }
  }
  function paid() payable returns (uint r) { r = msg.value; }
  function store(uint a) { total = a; }
  function storeAndReturn(uint a) returns (uint r) { total = a; r = a; }
  function storePair(uint a) returns (uint r, uint s) { total = a; r = a; s = a; }
}

/-- In `try this.f()`, `msg.sender` is the contract.  Mutants: the caller's kept; a statement's
own expressions left in the caller's frame; a `try` that binds the result not run. -/
theorem self_sender : Holds sol[Self]{
    bool r = false; try this.who(false) returns (bool v) { r = v; } catch { }
    assert(r); } := by
  decide +kernel

/-- So it is in a nested block.  Mutant: blocks left in the caller's frame. -/
theorem self_sender_nested : Holds sol[Self]{
    bool r = true; try this.who(true) returns (bool v) { r = v; } catch { }
    assert(!r); } := by
  decide +kernel

/-- `try this.f()` sends no value.  Mutant: the caller's `msg.value` kept. -/
theorem self_value : Holds sol[Self]{
    uint r = 9; try this.paid() returns (uint v) { r = v; } catch { }
    assert(r == 0); } := by
  decide +kernel

/-- A `try` that binds no result runs the callee, whether it returns nothing, one value or
two.  Mutants: a callee with one value, or with several, not run. -/
theorem self_unbound : Holds sol[Self]{
    try this.store(3) { } catch { } assert(total == 3);
    try this.storeAndReturn(4) { } catch { } assert(total == 4);
    try this.storePair(5) { } catch { } assert(total == 5); } := by
  decide +kernel

/-! ## Axioms -/

/-- Every theorem above with its proof, so that one pin covers the axioms of all. -/
def allChecks : List ((P : Prop) ×' P) :=
  [⟨_, hole_else⟩, ⟨_, hole_block⟩, ⟨_, hole_loop⟩, ⟨_, hole_ok⟩, ⟨_, hole_other⟩,
   ⟨_, hole_error⟩, ⟨_, hole_checked⟩, ⟨_, argument_order⟩, ⟨_, argument_narrow⟩,
   ⟨_, argument_narrow_fits⟩, ⟨_, slot_result⟩, ⟨_, slot_parameter⟩, ⟨_, legacy_parameter⟩,
   ⟨_, slot_memory⟩, ⟨_, slot_storage⟩, ⟨_, slot_mapping⟩, ⟨_, slot_enum⟩, ⟨_, slot_string⟩,
   ⟨_, slot_function⟩, ⟨_, slot_argument⟩, ⟨_, slot_storage_return⟩, ⟨_, unchecked_condition⟩,
   ⟨_, unchecked_while⟩, ⟨_, unchecked_do⟩, ⟨_, unchecked_while_condition⟩,
   ⟨_, unchecked_for_update⟩, ⟨_, unchecked_for_condition⟩, ⟨_, unchecked_operand⟩,
   ⟨_, unchecked_index⟩, ⟨_, unchecked_push⟩, ⟨_, unchecked_try⟩, ⟨_, unchecked_catch⟩,
   ⟨_, unchecked_capture⟩, ⟨_, self_sender⟩, ⟨_, self_sender_nested⟩, ⟨_, self_value⟩,
   ⟨_, self_unbound⟩]

/--
info: 'Solidity.Examples.MutationKills.ElabModifiersReturns.allChecks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms allChecks
/-- info: 'Solidity.Examples.MutationKills.ElabModifiersReturns.hole_checked' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms hole_checked
/-- info: 'Solidity.Examples.MutationKills.ElabModifiersReturns.slot_storage_return' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms slot_storage_return
/-- info: 'Solidity.Examples.MutationKills.ElabModifiersReturns.unchecked_capture' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms unchecked_capture

end Solidity.Examples.MutationKills.ElabModifiersReturns

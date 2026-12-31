import Solidity.Calculus.Closers
import Solidity.Calculus.DecideComplete
import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.Recursion
import Solidity.Calculus.Surface
import Solidity.Calculus.SurfaceSpec
import Solidity.Syntax.Splice

/-!
# Scoping hunt: shadowed names and names the elaborator generates

"solc" below is solc 0.8.30, legacy and via-IR (optimizer off), its code run on `@ethereumjs/evm`
(Cancun). It was run on the same functions outside this file; Lean does not check those runs.

## 1. Generated call binders and state names (`Capture`)

Program elaboration reserves state names that can spell generated parameters or returns.
`put_reads_state` checks a state read alongside a parameter, `set_writes_state` checks a state
write, and `get_reads_state` checks a state read alongside an unnamed return. The guards exercise direct
and source-mode program elaboration. `ordinary_declaration` and `Custom.explicit_parameter_shadowing` check a caller's local and
a source parameter that deliberately takes the state's name. The `Custom` guards check the active
naming table and that advancing the seed clears a later loop flag as well. The original witness
types (`put_leaves`, `set_leaves`, `get_leaves`) are preserved by replaying the old seed directly.

The canonical formula and specification readers have their own seeds. `put_calculus` and
`set_spec` still witness their capture of `se1`. Writing `se1` in the formula moves the seed in
`put_calculus_mentioned`.

## 2. A call ignores a local that shadows the function (`Callee`)

**Culprit.** `elabCallRetCore` calls through a function value only when no function has the name
(`funs.all (·.1 != f)`), so in a program `f(1)` is the function `f` even where a local `f` is in
scope. A callee's locals are renamed first, so there the local is called (`inner_calls_local`).

**Witness.** `pointer_calls_function`: with a local `f = h` the call answers `2` (solc: `101`);
`pointer_calculus` derives it. `uint_local_called`: a `uint f` is "called" (solc: TypeError 5704).

**Suggested fix.** Look the name up among the locals before the functions; refuse one that is not
of a function type.

## 3. A callee may declare a name twice in one block (`Redeclared`)

`renameStmts` gives each declaration a name of its own, so the duplicate is never seen: `twice` runs
(solc: DeclarationError 2333). The same block in a program is refused; the import checks only the
body of a function without a specification (`validateScopes`). This accepts an invalid program; it
misreads no valid one. **Suggested fix.** Run `validateScopes []` on the body in `calleeBody`: with
the parameters and returns in its first argument it would refuse `param` and `redecl`, which solc
accepts.

## No confusion found

Each value below is also solc's. Two refusals are restrictions, not confusions, since solc accepts
the programs: a local of a program that shadows a state variable or an outer local, and a state
variable that has the name of a generated loop flag (`Flags`).

1. Shadowing: `local_shadows_state`, `local_shadows_param`, `local_shadows_function`; refusals in
   `Refused`. A call of the shadowed function is finding 2.
2. Sibling blocks and both branches: `siblings`, `siblings_in_program`.
3. A `for` header's local after the loop, and a branch's: `Refused`; `header_shadowed`,
   `do_while_condition`.
4. Initializers: `initializer_reads_outer`, `initializer_reads_state`; `uint q = q;` in `Refused`.
5. Names of captures and flags: `user_captures`, `Flags.user_flags`, `renamed_apart`; state
   variables named as a flag are refused in `Flags`; `Capture` checks call parameters and returns.
6. Named returns: `return_shadows_state`, `return_unassigned`, `return_shadowed`. In a
   clause, `Solidity/Examples/RedTeam/Calculus/SpecReturnShadow.lean` records a confusion.
7. Recursion: `recursion`.
-/

namespace Solidity.HuntScoping

/-- `P` runs to its end from the contract's initial state: every `assert` of its own that the run
reaches holds. One that fails in a call may be caught. -/
def Passes {C : Contract} {Γ : Ctx} (P : Prog C [] Γ) : Prop :=
  (Prog.run (State.ofStorage (Storage.init C)) P).halt? = none

instance {C : Contract} {Γ : Ctx} (P : Prog C [] Γ) : Decidable (Passes P) :=
  inferInstanceAs (Decidable (_ = none))

/-- The storage `P` leaves, run from the storage `s`. -/
def after {C : Contract} {Γ : Ctx} (P : Prog C [] Γ) (s : Storage C := Storage.init C) :
    Option (Storage C) :=
  match Prog.run (State.ofStorage s) P with
  | .ok o => some o.st.storage
  | .error _ => none

/-- The value of the `uint` state variable `r` in `s`. -/
def held {C : Contract} (r : SRef C (.prim .uint)) (s : Storage C) : Option Int :=
  (s.find r).map fun v => v.view.val

/-- What `P` leaves in `r`, from the contract's initial state. -/
def leaves {C : Contract} {Γ : Ctx} (r : SRef C (.prim .uint)) (P : Prog C [] Γ) : Option Int :=
  (after P).bind (held r)

namespace Capture

def C : Contract := contract!{
  uint se1; uint out;
  function put(uint a) internal { out = se1 + a; }
  function get() internal returns (uint) { return se1; }
  ensures se1 == \old(se1);
  function set(uint a) public { se1 = a; } }

def se1 : SRef C (.prim .uint) := .ofRoot "se1" rfl
def out : SRef C (.prim .uint) := .ofRoot "out" rfl

open Lean Elab Term in
/-- Replay the original witness blocks with the old seed. These blocks have no nested
declarations for `freshenBlocks` to rename. -/
local elab "captureReplay% " raw:term:max : term => do
  let c ← `(C)
  elabAgainst c fun q =>
    `((elabProgAtS.goWt $c 0 $raw ([], 1) [] ⟨[], .nil⟩).mapError Prod.snd
      |>.map fun b => (Prog.quoteShared $q b.2).1)

/-- At the old seed, `put(4)` reads its parameter twice. -/
theorem put_leaves : leaves out (captureReplay% sol_raw!{ put(4); }) = some 8 := by decide +kernel

/-- At the old seed, `set(4)` writes its parameter. -/
theorem set_leaves : leaves se1 (captureReplay% sol_raw!{ set(4); }) = some 0 := by decide +kernel

/-- At the old seed, `get()` reads its return variable. -/
theorem get_leaves :
    ((after sol[C]{ se1 = 7; }).bind fun s =>
      after (captureReplay% sol_raw!{ uint v; v = get(); out = v; }) s).map
      (fun s => (held se1 s, held out s)) = some (some 7, some 0) := by decide +kernel

/-- `put(4)` reads `se1` from storage and `a` from the call frame. -/
theorem put_reads_state : leaves out sol[C]{ put(4); } = some 4 := by decide +kernel

/-- `set(4)` writes the state variable `se1`. -/
theorem set_writes_state : leaves se1 sol[C]{ set(4); } = some 4 := by decide +kernel

/-- `get()` returns the value an earlier program left in the state variable `se1`. -/
theorem get_reads_state :
    ((after sol[C]{ se1 = 7; }).bind fun s =>
      after sol[C]{ uint v; v = get(); out = v; } s).map
      (fun s => (held se1 s, held out s)) = some (some 7, some 7) := by decide +kernel

/-- The caller writes the name `se1`, so the parameter is `se2`: the value is right. -/
theorem put_mentioned : leaves out sol[C]{ se1 = 0; put(4); } = some 4 := by decide +kernel

/-- The caller's declaration of `v` keeps its value across the call. -/
theorem ordinary_declaration : Passes sol[C]{
    uint v = 4; put(v); assert(out == 4); assert(v == 4); } := by decide +kernel

#guard match elabProgS C (sol_raw!{ put(4); }) with
  | .ok ⟨_, P⟩ => leaves out P == some 4
  | .error _ => false

-- the numbering of the import's own statements starts past the state variables
#guard match elabProgAtS.go C 0 [.call (.name "put") [.num 4]] ([], 1) (source := true) with
  | .ok ⟨_, P⟩ => leaves out P == some 4
  | .error _ => false

local instance : InContract := ⟨C⟩
open scoped Scoped

/-- Actual: derivable from every state. Expected: `out == se1 + 4`. -/
theorem put_calculus : ⊢ dl!{ [ put(4); ] out == 8 } := by sol_prove

/-- A formula that writes the name `se1` is read right too. -/
theorem put_calculus_mentioned : ⊢ dl!{ ⟨ se1 = 0; put(4); ⟩ out == 4 } := by sol_prove

/-- Actual: "`set` keeps `se1`" is proved. Expected: refuted by `set(1)` where `se1` is `0`. -/
theorem set_spec : ⊢ spec!{ set } := by sol_prove

end Capture

namespace Custom

local instance : FreshNames := .ofPrefixes "scalar" "sp" "ie" "mv"

def C : Contract := contract!{
  uint scalar1; uint brk2; uint out;
  function put(uint a) internal { out = scalar1 + a; }
  function shadow(uint scalar1) internal returns (uint) { return scalar1 + 1; } }

def out : SRef C (.prim .uint) := .ofRoot "out" rfl

#guard leaves out sol[C]{ put(4); } == some 4

-- Moving past `scalar1` also moves the shared counter past `brk2`.
#guard leaves out sol[C]{ while (out == 0) { out = 1; break; } } == some 1

/-- A parameter explicitly named `scalar1` shadows the state variable within `shadow`. -/
theorem explicit_parameter_shadowing : Passes sol[C]{
    scalar1 = 7; out = shadow(4); assert(out == 5); assert(scalar1 == 7); } := by decide +kernel

end Custom

namespace Callee

def C : Contract := contract!{
  uint out;
  function f(uint p) internal pure returns (uint) { return p + 1; }
  function h(uint p) internal pure returns (uint) { return p + 100; }
  function inner() internal returns (uint) {
    function (uint) internal pure returns (uint) f = h; return f(1); } }

def out : SRef C (.prim .uint) := .ofRoot "out" rfl

/-- Actual: `f(1)` is the function's `1 + 1`. Expected: the local's `1 + 100`. -/
theorem pointer_calls_function : leaves out sol[C]{
    function (uint) internal pure returns (uint) f = h; out = f(1); } = some 2 := by
  decide +kernel

/-- Under a name no function has, the same local is called. -/
theorem pointer_renamed : leaves out sol[C]{
    function (uint) internal pure returns (uint) q = h; out = q(1); } = some 101 := by
  decide +kernel

/-- In a callee the local is called. -/
theorem inner_calls_local : leaves out sol[C]{ out = inner(); } = some 101 := by decide +kernel

/-- Actual: accepted. Expected: a `uint` is not callable. -/
theorem uint_local_called : leaves out sol[C]{ uint f = 2; out = f(1); } = some 2 := by
  decide +kernel

local instance : InContract := ⟨C⟩
open scoped Scoped in
/-- Actual: derivable. Expected: `out == 101`. -/
theorem pointer_calculus : ⊢ dl!{ ⟨ function (uint) internal pure returns (uint) f = h;
    out = f(1); ⟩ out == 2 } := by sol_prove

end Callee

namespace Redeclared

def C : Contract := contract!{
  uint out;
  function dup() internal returns (uint) { uint q = 1; uint q = 2; return q; } }

/-- Actual: accepted. Expected: "Identifier already declared." -/
theorem twice : Passes sol[C]{ out = dup(); assert(out == 2); } := by decide +kernel

/-- error: Solidity elaboration failed: q is already declared, or names a state variable -/
#guard_msgs in example := sol[C]{ uint q = 1; uint q = 2; }

end Redeclared

/-! ## The points where the model agrees with solc

A program without a loop or recursion is run by the kernel. The others are derived in the calculus,
and their compiled runs are guarded, since a diamond accepts a run that ends in
`.exhausted`, as recursion past its unrolling does. -/

def C : Contract := contract!{
  uint x; uint r; uint out; uint y_1;
  function shadow(uint p) internal returns (uint) { uint x = p + 1; return x; }
  function param(uint p) internal returns (uint) { uint p = p + 2; return p; }
  function func(uint p) internal returns (uint) { uint shadow = 2; return shadow + p; }
  function sib(uint c) internal returns (uint) {
    uint s = 0;
    { uint t = 1; s = s + t; }
    { uint t = 10; s = s + t; }
    if (c == 0) { uint t = 100; s = s + t; } else { uint t = 200; s = s + t; }
    return s; }
  function header() internal returns (uint) {
    uint s = 0; for (uint i = 0; i < 3; i++) { uint i = 5; s = s + i; } return s; }
  function once() internal returns (uint) {
    uint y = 0; uint n = 0; do { uint y = 5; n = n + y; } while (y > 0); return n; }
  function init(uint p) internal returns (uint) {
    uint y = p; uint z; { uint y = y + 1; z = y; } return z * 100 + y; }
  function initState() internal returns (uint) { uint x = x + 1; return x; }
  function own() internal returns (uint x) { x = 5; }
  function none() internal returns (uint x) { }
  function inner() internal returns (uint r) { r = 1; { uint r = 3; return r + 10; } }
  function redecl() internal returns (uint r) { uint r = 2; }
  function rec(uint n) internal returns (uint x) {
    if (n == 0) { return 1; }
    uint r = n; x = rec(n - 1); x = x * 10 + r; }
  function se4(uint se2, uint se1) internal returns (uint se3) {
    uint se9 = se2 * 10; se3 = se9 + se1; }
  function bad(uint p) internal returns (uint) { if (p == 0) { uint q = 1; } return q; }
  function badFor() internal returns (uint) { for (uint i = 0; i < 2; i++) { } return i; }
  function badInit() internal returns (uint) { uint q = q; return q; } }

local instance : InContract := ⟨C⟩
open scoped Scoped

def out : SRef C (.prim .uint) := .ofRoot "out" rfl

/-! ### (1) Shadowing -/

theorem local_shadows_state :
    Passes sol[C]{ x = 40; out = shadow(1); assert(out == 2); assert(x == 40); } := by
  decide +kernel

theorem local_shadows_param : Passes sol[C]{ out = param(9); assert(out == 11); } := by
  decide +kernel

theorem local_shadows_function : Passes sol[C]{ out = func(1); assert(out == 3); } := by
  decide +kernel

/-! ### (2) Sibling blocks and branches -/

theorem siblings : Passes sol[C]{
    out = sib(0); assert(out == 111); out = sib(1); assert(out == 211); } := by decide +kernel

theorem siblings_in_program : Passes sol[C]{
    { uint y = 1; out = y; }
    if (out == 1) { uint y = 2; out = y; } else { uint y = 3; out = y; }
    uint y = 7; assert(out == 2); assert(y == 7); } := by decide +kernel

/-! ### (3) Loop scopes -/

/-- The body's own `i` leaves the header's `i` to the condition and the update. -/
theorem header_shadowed : ⊢ dl!{ ⟨ out = header(); ⟩ out == 15 } := by sol_prove
#guard leaves out sol[C]{ out = header(); } == some 15

/-- The condition of `do … while` reads the outer `y`, not the body's. -/
theorem do_while_condition : ⊢ dl!{ ⟨ out = once(); ⟩ out == 5 } := by sol_prove
#guard leaves out sol[C]{ out = once(); } == some 5

/-! ### (4) Initializers -/

theorem initializer_reads_outer : Passes sol[C]{ out = init(4); assert(out == 504); } := by
  decide +kernel

theorem initializer_reads_state :
    Passes sol[C]{ x = 40; out = initState(); assert(out == 41); assert(x == 40); } := by
  decide +kernel

/-! ### (5) Generated names -/

theorem user_captures : Passes sol[C]{
    uint se2 = 3; out = se4(1, 2) + se2; assert(out == 15); assert(se2 == 3); } := by
  decide +kernel

namespace Flags

def C : Contract := contract!{ uint out; }
def out : SRef C (.prim .uint) := .ofRoot "out" rfl
local instance : InContract := ⟨C⟩

/-- The flags of the loop are fresh, not the program's own `brk1` and `cnt1`. -/
theorem user_flags : ⊢ dl!{ ⟨
    uint brk1 = 8; uint cnt1 = 6; uint i = 0;
    while (i < 9) {
      i = i + 1;
      if (i == 3) { break; }
      if (i == 1) { continue; }
      brk1 = brk1 + cnt1; };
    out = brk1 * 10 + cnt1; ⟩ out == 146 } := by sol_prove
#guard leaves out sol[C]{
    uint brk1 = 8; uint cnt1 = 6; uint i = 0;
    while (i < 9) {
      i = i + 1;
      if (i == 3) { break; }
      if (i == 1) { continue; }
      brk1 = brk1 + cnt1; }
    out = brk1 * 10 + cnt1; } == some 146

/-- State variables with the names that the loop flags of `stop` and `find` get. -/
def D : Contract := contract!{
  uint out; uint brk2; uint ret4;
  function stop() internal {
    for (uint i = 0; i < 9; i++) { if (i == 2) { break; } out = i + brk2; } }
  function find(uint n) internal returns (uint) {
    for (uint i = 0; i < 9; i++) { if (i == n) { return i + ret4; } } return 77; } }

/-- error: Solidity elaboration failed: brk2 is already declared, or names a state variable -/
#guard_msgs (error) in example := sol[D]{ stop(); }

/-- error: Solidity elaboration failed: ret4 is already declared, or names a state variable -/
#guard_msgs (error) in example := sol[D]{ uint v; v = find(3); }

end Flags

/-- The blocks' `y`s are renamed apart from the last one, but not to the state variable `y_1`. -/
theorem renamed_apart : Passes sol[C]{
    y_1 = 1000;
    { uint y = 1; out = y; } { uint y = 2; out = out + y * 10 + y_1; }
    uint y = 3; out = y * 100 + out; assert(out == 1321); assert(y_1 == 1000); } := by
  decide +kernel

/-! ### (6) Named returns -/

theorem return_shadows_state :
    Passes sol[C]{ x = 40; out = own(); assert(out == 5); assert(x == 40); } := by decide +kernel

theorem return_unassigned :
    Passes sol[C]{ x = 40; out = 9; out = none(); assert(out == 0); assert(x == 40); } := by
  decide +kernel

/-- A local that shadows the return: returned by `return`, not by falling off the end. -/
theorem return_shadowed : Passes sol[C]{ out = inner(); assert(out == 13); } ∧
    Passes sol[C]{ out = redecl(); assert(out == 0); } := by decide +kernel

/-! ### (7) Recursion -/

/-- Each frame keeps its own `r` across the call, and the state's `x` and `r` stay. -/
theorem recursion :
    ⊢ dl!{ ⟨ x = 7; r = 8; out = rec(1); ⟩ (out == 11 ∧ x == 7 ∧ r == 8) } := by sol_prove
#guard leaves out sol[C]{ x = 7; r = 8; out = rec(1); } == some 11
#guard leaves out sol[C]{ out = rec(3); } == some 1123

/-! ### Refusals -/

section Refused

/-- error: Solidity elaboration failed: x is already declared, or names a state variable -/
#guard_msgs in example := sol[C]{ uint x = 1; }

/-- error: Solidity elaboration failed: y is already declared, or names a state variable -/
#guard_msgs in example := sol[C]{ uint y = 1; { uint y = 2; } }

/-- error: Solidity elaboration failed: unknown name b -/
#guard_msgs in example := sol[C]{ { uint b = 1; } out = b; }

/-- error: Solidity elaboration failed: unknown name b -/
#guard_msgs in example := sol[C]{ if (out == 0) { uint b = 1; } out = b; }

/-- error: Solidity elaboration failed: unknown name i -/
#guard_msgs (error) in example := sol[C]{ for (uint i = 0; i < 3; i++) { } out = i; }

/-- error: Solidity elaboration failed: unknown name b -/
#guard_msgs in example := sol[C]{ uint b = b; }

/-- error: Solidity elaboration failed: unknown name q -/
#guard_msgs in example := sol[C]{ out = bad(1); }

/-- error: Solidity elaboration failed: unknown name i -/
#guard_msgs (error) in example := sol[C]{ out = badFor(); }

/-- error: Solidity elaboration failed: unknown name q -/
#guard_msgs in example := sol[C]{ out = badInit(); }

end Refused

open Lean Elab Command in
run_elab do
  for target in [``Capture.put_leaves, ``Capture.set_leaves, ``Capture.get_leaves,
      ``Capture.put_reads_state, ``Capture.set_writes_state, ``Capture.get_reads_state,
      ``Capture.put_mentioned, ``Capture.put_calculus, ``Capture.put_calculus_mentioned,
      ``Capture.set_spec, ``Capture.ordinary_declaration, ``Custom.explicit_parameter_shadowing,
      ``Callee.pointer_calls_function, ``Callee.pointer_renamed, ``Callee.inner_calls_local,
      ``Callee.uint_local_called, ``Callee.pointer_calculus, ``Redeclared.twice,
      ``local_shadows_state, ``local_shadows_param, ``local_shadows_function, ``siblings,
      ``siblings_in_program, ``header_shadowed, ``do_while_condition, ``initializer_reads_outer,
      ``initializer_reads_state, ``user_captures, ``Flags.user_flags, ``renamed_apart,
      ``return_shadows_state, ``return_unassigned, ``return_shadowed, ``recursion] do
    let dependencies ← collectAxioms target
    unless dependencies.all (fun name =>
        [``propext, ``Classical.choice, ``Quot.sound].contains name) do
      throwError "unexpected logical dependencies for {target}: {dependencies}"

end Solidity.HuntScoping

import Solidity.Calculus.Closers
import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.Surface
import Solidity.Semantics.EntryReturn

/-!
# Modifier hunt: order, repeated and skipped bodies, returns, arguments, names

Expected values come from solc 0.8.38 (`1835d247`), legacy and via IR, optimizer off: the bytecode
of the same contracts, with `go` public, run on `@ethereumjs/evm` (Prague). In `follows[C, l, r]`,
the elaborated program returns `l` from `go()`, and `r` when elaborated for via IR. Outside
`Finding` these are solc's values. Most functions append digits to `t`, so a value is a trace.

## Admission regression for unnamed returns

An unnamed return slot is spelled `_ret` for one return and `_ret0`, `_ret1`, …
by position for several. The refusal guards pin collisions with state members,
function parameters and explicit returns. `Finding.named` checks the ordinary
unnamed case and `twice` checks an ordinary named return. The historical witness
theorems in `Finding` use explicit slot names to retain the old raw contracts.

## No difference found

The eight sections below state solc's rule for each point. In legacy a function and all its
modifiers share one set of parameter and return slots. Via IR each `_;` is a call: it gets copies of
the parameters and fresh return slots. The model documents both (`docs/solc-alignment.md`, "Modifier
placeholder frames").

Refused, so no meaning is given: `_;` inside `unchecked` (solc refuses it too), and `return` inside
`unchecked` with statements after the block (`UncheckedReturn`; solc accepts it, a limit).

These are checks of single programs, not a theorem about all modifiers.
Existing derivations of the same rules: `Solidity/Taclets/Modifiers/Derived.lean`.
-/

namespace Solidity.HuntModifiers

open scoped Solidity.Scoped

/-- `with_ir C` declares `C.IR`: `C` elaborated for solc's IR pipeline. -/
local macro "with_ir " C:ident : command =>
  `(def $(Lean.mkIdent (C.getId ++ `IR)) : Contract := { $C with evalOrder := .viaIR })

set_option hygiene false in
/-- `go()` returns `l` in the elaborated `C`, and `r` in `C.IR`. -/
local macro "follows[" C:ident ", " l:sol_expr ", " r:sol_expr "]" : term => do
  let R := Lean.mkIdent (C.getId ++ `IR)
  `((Prog.run (State.init $C) (sol[$C]{ uint q = go(); assert(q == $l); })).isOk = true ∧
    (Prog.run (State.init $R) (sol[$R]{ uint q = go(); assert(q == $r); })).isOk = true)

set_option hygiene false in
/-- As `follows`, after a deployment with the argument `a`. -/
local macro "deployed[" C:ident ", " a:sol_expr ", " l:sol_expr ", " r:sol_expr "]" : term => do
  let R := Lean.mkIdent (C.getId ++ `IR)
  `((Prog.run (State.init $C)
      (sol[$C]{ constructor($a); uint q = go(); assert(q == $l); })).isOk = true ∧
    (Prog.run (State.init $R)
      (sol[$R]{ constructor($a); uint q = go(); assert(q == $r); })).isOk = true)

/-- Decides `follows` for programs with loops: a bounded run that ends is the run. -/
local macro "decide_loops" : tactic => `(tactic|
  constructor <;>
    exact Eq.trans (congrArg Except.isOk (EntryReturn.bounded_exact _ _ 9 (by decide +kernel)))
      (by decide +kernel))

/-! ## Refusal at `contract!` admission -/

/-- error: unnamed return would synthesize '_ret', which is already declared -/
#guard_msgs in
example : Contract := contract!{
  uint _ret;
  uint t;
  modifier m(uint k) { t = k; _; }
  function f() m(_ret) returns(uint) { return 7; }
  function go() returns(uint) { _ret = 9; uint r = f(); return t * 10 + r; } }

/-- error: unnamed return would synthesize '_ret1', which is already declared -/
#guard_msgs in
example : Contract := contract!{
  modifier m() { _; }
  function set(uint v) m returns(uint, uint) { _ret1 = v; return (1, 2); }
  uint _ret1 = 0;
  function go() returns(uint) { (uint a, uint b) = set(5); return _ret1; } }

/-- error: unnamed return would synthesize '_ret', which is already declared -/
#guard_msgs in
example : Contract := contract!{
  uint t;
  modifier m(uint k) { t = k; _; }
  function f(uint _ret) m(_ret) returns(uint) { return _ret + 1; }
  function go() returns(uint) { uint r = f(4); return t * 10 + r; } }

/-- error: unnamed return would synthesize '_ret0', which is already declared -/
#guard_msgs in
example : Contract := contract!{
  function f() returns(uint, uint _ret0) { return (1, 2); } }

/-- error: unnamed return would synthesize '_ret1', which is already declared -/
#guard_msgs in
example : Contract := contract!{
  function f(uint[] memory _ret1) returns(uint r, uint) { return (1, 2); } }

/-- error: unnamed return would synthesize '_ret', which is already declared -/
#guard_msgs in
example : Contract := contract!{
  function _ret() { }
  function f() returns(uint) { _ret(); return 1; } }

/-- error: unnamed return would synthesize '_ret', which is already declared -/
#guard_msgs in
example : Contract := contract!{
  uint _ret;
  function f() returns(uint[] memory) { return new uint[](1); } }

-- A similar name is fine when none of the unnamed slots would generate it.
example : Contract := contract!{
  function single(uint _ret1) returns(uint) { return _ret1; }
  function mixed() returns(uint _ret0, uint) { return (1, 2); } }

namespace Finding

/-- Historical raw contract for the state-read collision. The corresponding
Solidity with unnamed returns reads the state variable and returns 97. -/
def StateArg : Contract := contract!{
  uint _ret;
  uint t;
  modifier m(uint k) { t = k; _; }
  function f() m(_ret) returns(uint _ret) { return 7; }
  function go() returns(uint _ret) { _ret = 9; uint r = f(); return t * 10 + r; } }
with_ir StateArg

/-- Actual: the model returns 7 in both pipelines. -/
theorem stateArg : follows[StateArg, 7, 7] := by decide +kernel

/-- Control: neither returns solc's 97; the `assert` fails. -/
theorem stateArg_not_solc :
    (Prog.run (State.init StateArg) (sol[StateArg]{ uint q = go(); assert(q == 97); })).halt?
      = some .panic ∧
    (Prog.run (State.init StateArg.IR)
      (sol[StateArg.IR]{ uint q = go(); assert(q == 97); })).halt? = some .panic := by
  decide +kernel

section
local instance : InContract := ⟨StateArg⟩
/-- Actual: from every state, `f()` after `_ret = 9` leaves 0 in `t`; solc's code leaves 9. -/
theorem calculus : ⊢ dl!{ ⟨ _ret = 9; uint r = f(); ⟩ t == 0 } := by sol_prove
end

/-- Historical raw contract for the state-write collision. The corresponding
Solidity with unnamed returns writes the state variable and returns 5. -/
def LostWrite : Contract := contract!{
  uint _ret1;
  modifier m() { _; }
  function set(uint v) m returns(uint _ret0, uint _ret1) { _ret1 = v; return (1, 2); }
  function go() returns(uint) { (uint a, uint b) = set(5); return _ret1; } }
with_ir LostWrite

/-- Actual: the model returns 0 in both pipelines. -/
theorem lostWrite : follows[LostWrite, 0, 0] := by decide +kernel

/-- Historical raw contract for the parameter collision. The corresponding
Solidity with an unnamed return reads the parameter and returns 45. -/
def ParamRet : Contract := contract!{
  uint t;
  modifier m(uint k) { t = k; _; }
  function f(uint _ret) m(_ret) returns(uint _ret) { return _ret + 1; }
  function go() returns(uint) { uint r = f(4); return t * 10 + r; } }
with_ir ParamRet

/-- Actual: the model returns 1 in both pipelines. -/
theorem paramRet : follows[ParamRet, 1, 1] := by decide +kernel

/-- Control: `StateArg` with the state variable called `s`. -/
def Named : Contract := contract!{
  uint s;
  uint t;
  modifier m(uint k) { t = k; _; }
  function f() m(s) returns(uint) { return 7; }
  function go() returns(uint) { s = 9; uint r = f(); return t * 10 + r; } }
with_ir Named

theorem named : follows[Named, 97, 97] := by decide +kernel

end Finding

/-! ## 1. Two modifiers

solc: the first listed is outermost. Code before `_;` runs in the order listed, code after it in the
reverse order. Two applications of one modifier have separate locals and parameters. -/

/-- Trace 1, 3, body, 4, 2. -/
def Order : Contract := contract!{
  uint t;
  function d(uint n) { t = t * 10 + n; }
  modifier a(uint k) { d(k); _; d(2);}
  modifier b() { d(3); _; d(4);}
  function f() a(1) b { d(5);}
  function go() returns(uint) { f(); return t; } }
with_ir Order

theorem order : follows[Order, 13542, 13542] := by decide +kernel

/-- One modifier twice; its local is set to 0 at the end of each application. -/
def SameTwice : Contract := contract!{
  uint t;
  modifier m(uint k) { uint l = k; t = t * 10 + l; _; t = t * 10 + l; l = 0; }
  function f(uint p) m(p) m(p + 1) { p = 7; }
  function go() returns(uint) { f(1); return t; } }
with_ir SameTwice

theorem sameTwice : follows[SameTwice, 1221, 1221] := by decide +kernel

/-! ## 2. Two placeholders

solc: the body's locals start at zero in each run. In legacy the second run sees the parameters and
return values the first one left. Via IR it starts from the modifier's own slots, which the first
run does not change (memory they point to is shared), and the last run's return values are the
result. -/

/-- `l` is 1 in both runs; `p` and `r` go on in legacy and start again via IR. -/
def Twice : Contract := contract!{
  uint t;
  modifier m() { _; _; }
  function f(uint p) m returns(uint r) { uint l; l += 1; p += 1; r += p;
    t = t * 100 + l * 10 + p; }
  function go() returns(uint) { uint r = f(1); return t * 1000 + r; } }
with_ir Twice

theorem twice : follows[Twice, 1213005, 1212002] := by decide +kernel

/-- A memory return: legacy goes on with the array, via IR allocates a new one. -/
def MemRet : Contract := contract!{
  modifier m() { _; _; }
  function f() m returns(uint[] memory r) { if(r.length == 0) { r = new uint[](1); } r[0] += 1; }
  function go() returns(uint) { uint[] memory a = f(); return a[0]; } }
with_ir MemRet

theorem memRet : follows[MemRet, 2, 1] := by decide +kernel

/-! ## 3. A placeholder on one path

solc: the return variables are zero at first, and skipping the body does not set them. When an outer
modifier enters again, legacy keeps what the first entry returned and via IR drops it. -/

/-- The body runs in the first entry of `m` and is skipped in the second. -/
def SkipAgain : Contract := contract!{
  uint t;
  modifier tw() { _; _; }
  modifier m() { t++; if(t == 1) {_;} }
  function f() tw m returns(uint r) { r = 7; }
  function go() returns(uint) { return f(); } }
with_ir SkipAgain

theorem skipAgain : follows[SkipAgain, 7, 0] := by decide +kernel

/-- No run, one run, two runs. -/
def SkipSecond : Contract := contract!{
  modifier m(uint n) { if(n > 0) {_;} if(n > 1) {_;} }
  function f(uint n) m(n) returns(uint r) { r += 7; }
  function go() returns(uint) { return f(0) * 10000 + f(1) * 100 + f(2); } }
with_ir SkipSecond

theorem skipSecond : follows[SkipSecond, 714, 707] := by decide +kernel

/-! ## 4. `return`

solc: a `return` in the body ends the body, and one in a modifier ends that modifier. Code after the
`_;` of the modifiers outside it still runs, and does not change a value already returned. -/

/-- `t = 5; return t;`, then `t` becomes 51; the returned value stays 5. -/
def RetBody : Contract := contract!{
  uint t;
  modifier m() { _; t = t * 10 + 1; }
  function f() m returns(uint) { t = 5; return t; }
  function go() returns(uint) { uint r = f(); return r * 1000 + t; } }
with_ir RetBody

theorem retBody : follows[RetBody, 5051, 5051] := by decide +kernel

/-- `m` returns before its `_;`, inside `o`. -/
def RetMod : Contract := contract!{
  uint t;
  modifier o() { _; t = t * 10 + 1; }
  modifier m(bool c) { if(c) { return; } _; t = t * 10 + 2; }
  function f(bool c) o m(c) returns(uint r) { r = 9; t = t * 10 + 3; }
  function go() returns(uint) { uint a = f(true); uint b = f(false);
    return a * 100000 + b * 10000 + t; } }
with_ir RetMod

theorem retMod : follows[RetMod, 91321, 91321] := by decide +kernel

/-! ## 5. Arguments

solc: the arguments are evaluated from left to right each time the modifier is entered, so after
the code before the `_;` outside it. They are values: a later change of the parameter is not seen.
They may read and write the parameters and the named return variables. -/

/-- `g()` runs after `t = 1` of the outer modifier. -/
def ArgEff : Contract := contract!{
  uint t;
  function g() returns(uint) { t = t * 10 + 7; return t; }
  modifier o() { t = 1; _; t = t * 10 + 8;}
  modifier m(uint k) { t = t * 100 + k; _; }
  function f() o m(g()) { t = t * 10 + 9; }
  function go() returns(uint) { f(); return t; } }
with_ir ArgEff

theorem argEff : follows[ArgEff, 171798, 171798] := by decide +kernel

/-- The body changes `p`; `k` stays 3. -/
def ArgParam : Contract := contract!{
  uint t;
  modifier m(uint k) { _; t = t * 10 + k; }
  function f(uint p) m(p) { p = 5; t = p; }
  function go() returns(uint) { f(3); return t; } }
with_ir ArgParam

theorem argParam : follows[ArgParam, 53, 53] := by decide +kernel

/-- Reads and calls that change what is read, in several arguments. -/
def ArgOrder : Contract := contract!{
  uint t;
  uint n;
  function b() returns(uint) { n = n + 1; return n; }
  modifier m(uint x,uint y,uint z) { t = t * 1000 + x * 100 + y * 10 + z; _; }
  function f() m(n,b(),n) m(b(),n,b()) { }
  function go() returns(uint) { f(); return t; } }
with_ir ArgOrder

theorem argOrder : follows[ArgOrder, 11223, 11223] := by decide +kernel

/-- `m(p++)` entered twice: via IR the second entry has the parameter of the call again. -/
def ArgIncTwice : Contract := contract!{
  uint t;
  modifier tw() { _; _; }
  modifier m(uint k) { t = t * 10 + k; _; }
  function f(uint p) tw m(p++) returns(uint r) { t = t * 10 + p; r += p; }
  function go() returns(uint) { uint r = f(1); return t * 100 + r; } }
with_ir ArgIncTwice

theorem argIncTwice : follows[ArgIncTwice, 122305, 121202] := by decide +kernel

/-- `m(r++)` with the body skipped: legacy returns 1, via IR 0. -/
def ArgRetIncSkip : Contract := contract!{
  uint t;
  modifier m(uint k) { t = k; if(k > 9) {_;} }
  function f() m(r++) returns(uint r) { t = t * 10 + r; r += 1; }
  function go() returns(uint) { uint r = f(); return t * 100 + r; } }
with_ir ArgRetIncSkip

theorem argRetIncSkip : follows[ArgRetIncSkip, 1, 0] := by decide +kernel

/-! ## 6. Equal names

solc: a modifier's body is resolved in the scope of the modifier, its arguments in that of the
function. Neither sees the locals of the other. -/

/-- State variable, modifier local and body local `x`; parameters `y` of both. -/
def Names : Contract := contract!{
  uint x;
  uint t;
  modifier m(uint y) { uint x = 4; t = t * 10 + x; _; t = t * 10 + x; t = t * 10 + y; }
  function f(uint y) m(y + 1) { uint z = x; uint x = 6; t = t * 10 + x; t = t * 10 + y;
    t = t * 10 + z; }
  function go() returns(uint) { x = 9; f(2); return t; } }
with_ir Names

theorem names : follows[Names, 462943, 462943] := by decide +kernel

/-- The modifier reads and writes the state variable that the parameter shadows in `f`. -/
def Capture : Contract := contract!{
  uint x;
  uint t;
  modifier m() { t = t * 10 + x; x = 8; _; t = t * 10 + x; }
  function f(uint x) m { t = t * 10 + x; x = 1; }
  function go() returns(uint) { x = 9; f(2); return t; } }
with_ir Capture

theorem capture : follows[Capture, 928, 928] := by decide +kernel

/-- `n(p)` inside `m`, which has a local `p`: the argument is the function's. -/
def InnerArg : Contract := contract!{
  uint t;
  modifier m() { uint p = 4; _; t = t * 10 + p; }
  modifier n(uint k) { uint p = k + 1; _; t = t * 10 + p; }
  function f(uint p) m n(p) { t = t * 10 + p; }
  function go() returns(uint) { f(2); return t; } }
with_ir InnerArg

theorem innerArg : follows[InnerArg, 234, 234] := by decide +kernel

/-! ## 7. Loops, nested blocks, `unchecked`

solc: a placeholder in a loop runs the body at each iteration. `break`, `continue` and `return` act
on their own loop or body only. `_;` inside `unchecked` is an error, and an `unchecked` block of the
modifier does not reach the body. -/

/-- A `return` in the body and one in the loop of the modifier. -/
def LoopRet : Contract := contract!{
  uint t;
  modifier m(uint n) { for(uint i = 0;i < n;i++) { _; if(i == 1) { return; } t = t * 10 + i;
    } t = 99; }
  function f() m(4) returns(uint r) { t = t * 10 + 5; return r + 1; }
  function go() returns(uint) { uint r = f(); return t * 100 + r; } }
with_ir LoopRet

theorem loopRet : follows[LoopRet, 50502, 50501] := by decide_loops

/-- `continue` and `break` in the modifier, `return` from a loop of the body. -/
def LoopBrk : Contract := contract!{
  uint t;
  modifier m(uint n) { uint i; while(i < n) { i++; if(i == 2) { continue; } if(i == 4) { break;
    } { _; } } t = t * 10 + i; }
  function f(uint n) m(6) returns(uint r) { for(uint i = 0;i < n;i++) { t = t * 10 + i;
    if(i == 1) { return r + 3; } } }
  function go() returns(uint) { uint r = f(5); return t * 100 + r; } }
with_ir LoopBrk

theorem loopBrk : follows[LoopBrk, 101406, 101403] := by decide_loops

/-- A placeholder in a nested block. -/
def Nested : Contract := contract!{
  uint t;
  modifier m() { uint q = 1; { uint q2 = 2; t = t * 10 + q2; _; } t = t * 10 + q; }
  function f() m { uint q = 7; t = t * 10 + q; }
  function go() returns(uint) { f(); return t; } }
with_ir Nested

theorem nested : follows[Nested, 271, 271] := by decide +kernel

/-- `unchecked` around the code before and after `_;`: `t` wraps there. -/
def UncMod : Contract := contract!{
  uint8 t;
  modifier m(uint8 k) { unchecked { t = t-k; } _; unchecked { t += 250; } }
  function f(uint8 p) m(p) { t = t/2; }
  function go() returns(uint) { f(6); return t; } }
with_ir UncMod

theorem uncMod : follows[UncMod, 119, 119] := by decide +kernel

/-- Only the body's subtraction, 5 - 6, can fail: it is checked. solc panics with `0x11` in both
pipelines; the model gives an arithmetic panic as a revert (`docs/solc-alignment.md`). -/
def UncAround : Contract := contract!{
  uint8 t;
  modifier m() { unchecked { t = t + 5; } _; }
  function f() m { t = t - 6; }
  function go() returns(uint) { f(); return t; } }
with_ir UncAround

theorem uncAround :
    (Prog.run (State.init UncAround) (sol[UncAround]{ uint q = go(); })).halt? = some .revert ∧
    (Prog.run (State.init UncAround.IR) (sol[UncAround.IR]{ uint q = go(); })).halt?
      = some .revert := by decide +kernel

/-- solc: "The placeholder statement "_" cannot be used inside an "unchecked" block." -/
def UncheckedHole : Contract := contract!{
  uint t;
  modifier m() { unchecked { _; } }
  function f() m { t = 1; } }

/-- error: Solidity elaboration failed: `_;` inside `unchecked { … }` -/
#guard_msgs in
example : Prog UncheckedHole [] [] := sol[UncheckedHole]{ f(); }

/-- solc accepts it: a limit of the elaborator. -/
def UncheckedReturn : Contract := contract!{
  uint t;
  modifier m(bool c) { unchecked { t = t + 1; if (c) { return; } } _; }
  function f(bool c) m(c) { t = t + 5; } }

/--
error: Solidity elaboration failed: `return` inside `unchecked { … }` with statements after
the block
-/
#guard_msgs (whitespace := lax) in
example : Prog UncheckedReturn [] [] := sol[UncheckedReturn]{ f(true); }

/-! ## 8. Constructors

solc: the initializers run first, then the modifiers around the constructor's body, by the same
rules. A `return` in either one ends that one only. -/

/-- Arguments that read the parameter and the state; with 4 the inner modifier skips the body. -/
def CtorA : Contract := contract!{
  uint t = 1;
  uint z;
  modifier m(uint k) { t = t * 10 + k; _; t = t * 10 + k; }
  modifier s(bool c) { if(c) { return; } _; }
  constructor(uint p) m(p) m(t) s(p == 4) { p = 5; t = t * 10 + p; z = t; }
  function go() returns(uint) { return t * 10000 + z; } }
with_ir CtorA

theorem ctorA_run : deployed[CtorA, 3, 1436331435, 1436331435] := by decide +kernel

/-- Two placeholders; a parameter and a modifier local have the name of an initialized variable. -/
def CtorB : Contract := contract!{
  uint x = 5;
  uint t;
  modifier tw(uint k) { uint x = k + 1; _; t = t * 10 + x; _; }
  constructor(uint x) tw(x++) { x += 1; t = t * 10 + x; }
  function go() returns(uint) { return t * 10 + x; } }
with_ir CtorB

theorem ctorB : deployed[CtorB, 3, 5465, 5455] := by decide +kernel

/-- A `return` from a loop of the body, then the code after `_;`. -/
def CtorC : Contract := contract!{
  uint x = 5;
  uint t;
  modifier w() { _; t = t * 10 + x; }
  constructor(uint p) w { for(uint i = 0;i < p + 2;i++) { if(i == 3) { return; } x += 1;
    } t = 8; }
  function go() returns(uint) { return t * 10 + x; } }
with_ir CtorC

theorem ctorC : deployed[CtorC, 3, 88, 88] := by decide_loops

theorem ctorA_skip : deployed[CtorA, 4, 155440000, 155440000] := by decide +kernel

open Lean Elab Command in
run_elab do
  for target in [``Finding.stateArg, ``Finding.stateArg_not_solc, ``Finding.calculus,
      ``Finding.lostWrite, ``Finding.paramRet, ``Finding.named, ``order, ``sameTwice, ``twice,
      ``memRet, ``skipAgain, ``skipSecond, ``retBody, ``retMod, ``argEff, ``argParam,
      ``argOrder, ``argIncTwice, ``argRetIncSkip, ``names, ``capture, ``innerArg, ``loopRet,
      ``loopBrk, ``nested, ``uncMod, ``ctorA_run, ``ctorB, ``ctorC, ``ctorA_skip, ``uncAround] do
    let dependencies ← collectAxioms target
    unless dependencies.all (fun name =>
        [``propext, ``Classical.choice, ``Quot.sound].contains name) do
      throwError "unexpected logical dependencies for {target}: {dependencies}"

end Solidity.HuntModifiers

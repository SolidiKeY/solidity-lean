import Solidity.Tools.Run

/-!
# Hunt: the scope of `unchecked` blocks

## A known mismatch, run: `a /= b` inside `unchecked` keeps the signed overflow check

Already recorded, not a new discovery: SF2-S4 in
`docs/audits/semantic-fidelity-tools/sf2-theorem-premises.md` (at `int256`) and obstruction O-1 in
`Solidity/Examples/Lowering/Total/FullDomainCheckedness.lean`. `docs/solc-alignment.md` does not list
it as a deviation. New here are runs of elaborated programs: a narrow type, every kind of target
below, and the via-IR schedule.

**Claim.** `unchecked { a /= b; }` on signed operands, with `a` the smallest value of its type and
`b = -1`, fails in the model. solc wraps: the result is the smallest value again. The same program
written `a = a / b;` wraps in the model too.

**Outside source.** solc 0.8.34 and 0.8.38 (legacy and via IR, optimizer off), run on
`@ethereumjs/evm` (Osaka), return `-128` for `divLocal(-128, -1)` and the other targets below, and
fail with `Panic(0x11)` for the checked `divChecked(-128, -1)`.

**Culprit.** `uncheckStmts` (`Solidity/Syntax/Elab/Lower.lean`) and `RawExpr.uncheck`
(`Solidity/Syntax/Elab/Context.lean`) leave `/=` as it is, since `/` has no wrapping operator. The
`.opAssign` arm of `Solidity/Syntax/Elab/Arms.lean` sends only the operators without
`hasCompoundAssign` through `narrowWrapNode`, whose signed case is what makes `a / b` wrap. So `/=`
becomes the checked `Stmt.opAssign`, followed at a narrow type by `narrowCheck` (`-128 / -1` is `128`
at `int`, and that check refuses it), whatever `ElabScope.unchecked` says.

**Witness.** `div_assign_reverts` (a local at `int8` and at `int`), `div_assign_targets`
(storage, a struct field, an array element, a mapping value, a memory field, an expression),
`updateRun` (a loop's update) and `div_assign_viaIR`; `div_wraps` is the binary form.

**Suggested fix.** Inside `unchecked`, elaborate a signed `l /= r` as `l = l / r` through
`narrowWrapNode`, as the arm does for `+%`, once the target's effects are captured.

## The eight points

solc's rule for each is the documented one ("Checked or Unchecked Arithmetic"): `unchecked` is
lexical and changes the overflow of `+ - * ** ++ --`, unary `-`, `+= -= *=`, and signed `/` and `/=`
at `MIN / -1`. It lists `%` and `%=` too, which have no overflowing case. The expected values below
are what the two compilers returned.

1. A called function's arithmetic stays checked: `calls_stay_checked`, `self_call_stays_checked`.
2. A `_;` inside `unchecked` is refused, as in solc (`Hole`). A modifier's own block, and a modified
   function called from a block: `modifiers`.
3. Division and remainder by zero fail: `zero_divisor`.
4. Index, `pop` and enum conversion fail: `bounds_stay`.
5. Narrow and signed wrapping, and `-MIN`: `wraps_unsigned`, `wraps_signed`.
6. `++`, `--`, compound assignment (but `/=`, above), `**`, loop conditions and updates:
   `compound`, `powers`, `loopRun`, `outerLoopRun`.
7. A wrapped index or argument: `wrapped_operands`.
8. Statements after the block are checked: `after_block`, `afterLoopRun`.

**Limits, not findings.** Refused although solc accepts them, among others: `++` inside an expression
of a block, a `return` in a block with statements after it, and a signed `/` in a block with an
effect in an operand (last section). The model has one failure
`.revert` for the panics `0x11`, `0x12`, `0x31` and `0x32`, so the panic code is not compared.
A literal `**` is not folded exactly, in or out of a block (`RedTeam/Syntax/LiteralFolding.lean`),
and a constant's mode via IR is `RedTeam/Frontend/ConstantWrapViaIR.lean`; neither is repeated here.

These are runs of the elaborated programs on the stated inputs, not a proof for all programs. The
theorems are kernel-checked; the runs with a loop are `#guard`s, which use the compiled loop.
-/

namespace Solidity.Examples.RedTeam.Hunt.UncheckedScope

def T : Contract := contract!{
  enum E { A, B, C }
  struct P { int8 b; uint c; }
  uint s; uint8 s8; int8 i8; uint[] xs; int8[] ys; mapping(uint8 => int8) mi; mapping(uint8 => uint) m8;
  P p;

  function divLocal(int8 a, int8 b) returns (int8) { unchecked { a /= b; } return a; }
  function divWord(int a, int b) returns (int) { unchecked { a /= b; } return a; }
  function divChecked(int8 a, int8 b) returns (int8) { a /= b; return a; }
  function divBinary(int8 a, int8 b) returns (int8) { unchecked { a = a / b; } return a; }
  function divBinaryWord(int a, int b) returns (int) { unchecked { return a / b; } }
  function divRoot(int8 a, int8 b) returns (int8) { i8 = a; unchecked { i8 /= b; } return i8; }
  function divField(int8 a, int8 b) returns (int8) { p.b = a; unchecked { p.b /= b; } return p.b; }
  function divElem(int8 a, int8 b) returns (int8) { ys.push(a); unchecked { ys[0] /= b; } return ys[0]; }
  function divMap(int8 a, int8 b) returns (int8) { mi[3] = a; unchecked { mi[3] /= b; } return mi[3]; }
  function divMem(int8 a, int8 b) returns (int8) {
    P memory q = P(a, 0); unchecked { q.b /= b; } return q.b; }
  function divExpr(int8 a, int8 b) returns (int8) { unchecked { int8 r = (a /= b); return r; } }
  function divUpdate(int8 a, int8 b, uint n) returns (int8) {
    unchecked { for (uint i = 0; i < n; a /= b) { i++; } } return a; }

  function inc8(uint8 x) public returns (uint8) { return x + 1; }
  function sub(uint a, uint b) returns (uint) { return a - b; }
  function idw(uint8 x) returns (uint8) { return x; }
  function wrapIn(uint8 x) returns (uint8) { unchecked { return x + 1; } }
  function rec(uint8 n) returns (uint8) { if (n == 0) { return 0; } return rec(n - 1) + 100; }
  function callInc(uint8 x) returns (uint8) { unchecked { return inc8(x); } }
  function callNested(uint8 x) returns (uint8) { unchecked { return callInc(x) + 1; } }
  function callRec(uint8 n) returns (uint8) { unchecked { return rec(n); } }
  function callShort(uint8 x) returns (bool) { unchecked { return x > 3 && inc8(x) > 0; } }
  function callWrap(uint8 x) returns (uint8) { uint8 r = wrapIn(x); return r + 1; }
  function callBoth(uint8 x) returns (uint8) {
    uint8 r; uint8 q; unchecked { r = inc8(x); } q = inc8(x); unchecked { r = r + q; } return r; }
  function callSelf(uint8 x) public returns (uint8) { unchecked { return this.inc8(x); } }

  modifier un(uint8 k) { unchecked { s8 = k + 1; } _; s8 = s8 - 1; }
  modifier dec() { s = s - 1; _; }
  function withUn(uint8 k) un(k) returns (uint8) { return s8; }
  function withDec() dec returns (uint) { return 7; }
  function callUn(uint8 k) returns (uint8) { unchecked { return withUn(k); } }
  function callDec(uint a) returns (uint) { s = a; unchecked { return withDec(); } }

  function udiv(uint a, uint b) returns (uint) { unchecked { return a / b; } }
  function umod(uint a, uint b) returns (uint) { unchecked { return a % b; } }
  function sdiv(int8 a, int8 b) returns (int8) { unchecked { return a / b; } }
  function smod(int8 a, int8 b) returns (int8) { unchecked { return a % b; } }
  function divA(uint8 a, uint8 b) returns (uint8) { unchecked { a /= b; } return a; }
  function modA(uint8 a, uint8 b) returns (uint8) { unchecked { a %= b; } return a; }
  function divWrapped(uint8 a, uint8 b) returns (uint8) { unchecked { return a / (b + 1); } }

  function atS(uint i) returns (uint) { xs.push(4); unchecked { return xs[i]; } }
  function popEmpty() returns (uint) { unchecked { xs.pop(); } return 1; }
  function toE(uint8 n) returns (uint) { unchecked { E e = E(n); return uint(e); } }
  function toEw(uint8 n) returns (uint) { unchecked { E e = E(n + 1); return uint(e); } }
  function atMem(uint i) returns (uint) {
    uint[] memory a = new uint[](2); a[1] = 8; unchecked { return a[i - 1]; } }

  function add8(uint8 a, uint8 b) returns (uint8) { unchecked { return a + b; } }
  function sub8(uint8 a, uint8 b) returns (uint8) { unchecked { return a - b; } }
  function mul8(uint8 a, uint8 b) returns (uint8) { unchecked { return a * b; } }
  function widen(uint8 a, uint8 b) returns (uint) { unchecked { return a + b; } }
  function half(uint8 a, uint8 b) returns (uint8) { unchecked { return (a + b) / 2; } }
  function sadd(int8 a, int8 b) returns (int8) { unchecked { return a + b; } }
  function ssub(int8 a, int8 b) returns (int8) { unchecked { return a - b; } }
  function smul(int8 a, int8 b) returns (int8) { unchecked { return a * b; } }
  function neg8(int8 a) returns (int8) { unchecked { return -a; } }
  function negW(int a) returns (int) { unchecked { return -a; } }

  function incU(uint8 x) returns (uint8) { unchecked { x++; } return x; }
  function decS(int8 x) returns (int8) { unchecked { x−−; } return x; }
  function comp(uint8 x) returns (uint8) { unchecked { s8 = x; s8++; s8 *= 2; s8 -= 3; } return s8; }
  function compS(int8 x, int8 y) returns (int8) { unchecked { x += y; x *= y; } return x; }
  function pow8(uint8 x, uint8 y) returns (uint8) { unchecked { return x ** y; } }
  function powS(int8 x, uint8 y) returns (int8) { unchecked { return x ** y; } }
  function powW(uint x, uint y) returns (uint) { unchecked { return x ** y; } }
  function upd(uint8 n) returns (uint) {
    uint r = 0; unchecked { for (uint8 i = 250; i > n; i++) { r += 1; } } return r; }
  function cond(uint8 n) returns (uint) {
    uint r = 0; unchecked { for (uint8 i = n; i + 1 != 0; i++) { r = r + 1; } } return r; }
  function doCond(uint8 n, uint8 k) returns (uint) {
    uint r = 0; unchecked { uint8 i = n; do { i += 100; r++; } while (i + 50 > k); } return r; }
  function updChecked(uint8 x, uint8 k) returns (uint8) {
    for (uint8 i = 254; i > k; i++) { unchecked { x++; } } return x; }

  function ixAdd(uint i) returns (uint) { xs.push(4); xs.push(6); unchecked { return xs[i + 1]; } }
  function ixNarrow(uint8 i) returns (uint) { xs.push(4); xs.push(5); unchecked { return xs[i + 2]; } }
  function key(uint8 k) returns (uint) { m8[0] = 9; unchecked { return m8[k + 1]; } }
  function argW(uint8 x) returns (uint8) { unchecked { return idw(x + 1); } }
  function argC(uint8 x) returns (uint8) { unchecked { return inc8(x + 1); } }
  function argS(uint a) returns (uint) { unchecked { return sub(a - 1, a); } }

  function aft(uint8 x) returns (uint8) { unchecked { x = x + 1; } return x - 1; }
  function aftBranch(uint8 x) returns (uint8) { if (x > 3) { unchecked { x += 1; } x += 1; } return x; }
  function aftLoop(uint8 n, uint8 k) returns (uint8) {
    for (uint8 i = 0; i < k; i++) { unchecked { n++; if (n == 0) { continue; } } n += 1; } return n; }
  function aftNeg(int8 x) returns (int8) { unchecked { x = -x; } return -x; }

  function postIn(uint8 x) returns (uint8) { unchecked { uint8 y = x++; return y; } }
  function divEffect(int8 a) returns (int8) { unchecked { return a / g(-1); } }
  function g(int8 x) returns (int8) { return x; }
  function early(uint8 x) returns (uint8) { unchecked { if (x == 255) { return x + 1; } } return x + 1; }
}

def IR : Contract := { T with evalOrder := .viaIR }

/-- The run of `P` from the fresh state succeeds: every `assert` of its own that the run reaches
holds. -/
abbrev Ok {C : Contract} {Γ : Ctx} (P : Prog C [] Γ) : Prop := (Prog.run (State.init C) P).halt? = none

/-- The run of `P` from the fresh state fails with the model's `.revert`. -/
abbrev Fails {C : Contract} {Γ : Ctx} (P : Prog C [] Γ) : Prop :=
  (Prog.run (State.init C) P).halt? = some .revert

/-! ## The mismatch -/

/-- solc returns `-128` and `type(int).min`. -/
theorem div_assign_reverts :
    Fails (sol[T]{ int8 r = divLocal(-128, -1); }) ∧
    Fails (sol[T]{ int r = divWord(type(int).min, -1); }) := by decide +kernel

/-- The same at every other kind of target; solc returns `-128` for each. -/
theorem div_assign_targets :
    Fails (sol[T]{ int8 r = divRoot(-128, -1); }) ∧ Fails (sol[T]{ int8 r = divField(-128, -1); }) ∧
    Fails (sol[T]{ int8 r = divElem(-128, -1); }) ∧ Fails (sol[T]{ int8 r = divMap(-128, -1); }) ∧
    Fails (sol[T]{ int8 r = divMem(-128, -1); }) ∧ Fails (sol[T]{ int8 r = divExpr(-128, -1); }) := by
  decide +kernel

/-- A loop's update; solc returns `-128`. -/
def updateRun := sol[T]{ int8 r = divUpdate(-128, -1, 1); }
#guard Fails updateRun

theorem div_assign_viaIR :
    Fails (sol[IR]{ int8 r = divLocal(-128, -1); }) ∧
    Fails (sol[IR]{ int r = divWord(type(int).min, -1); }) := by decide +kernel

/-- `a = a / b;` and `return a / b;` wrap, as in solc. -/
theorem div_wraps :
    Ok (sol[T]{ int8 r = divBinary(-128, -1); assert(r == -128);
      int w = divBinaryWord(type(int).min, -1); assert(w == type(int).min); }) := by decide +kernel

/-- Controls: other operands of `/=` agree with solc, and outside a block it is checked. -/
theorem div_assign_controls :
    Ok (sol[T]{ int8 r = divLocal(-7, 2); assert(r == -3); r = divLocal(127, -1); assert(r == -127); }) ∧
    Fails (sol[T]{ int8 r = divLocal(5, 0); }) ∧
    Fails (sol[T]{ int8 r = divChecked(-128, -1); }) := by decide +kernel

/-! ## (1), (2): calls and modifiers -/

theorem calls_stay_checked :
    Fails (sol[T]{ uint8 r = callInc(255); }) ∧ Fails (sol[T]{ uint8 r = callNested(255); }) ∧
    Fails (sol[T]{ uint8 r = callRec(3); }) ∧ Fails (sol[T]{ bool r = callShort(255); }) ∧
    Fails (sol[T]{ uint8 r = callWrap(254); }) ∧ Fails (sol[T]{ uint8 r = callBoth(255); }) ∧
    Ok (sol[T]{ uint8 r = callNested(254); assert(r == 0); r = callRec(2); assert(r == 200);
      bool b = callShort(3); assert(!b); r = callWrap(255); assert(r == 1);
      r = callBoth(200); assert(r == 146); }) := by decide +kernel

/-- A state whose own address is not zero, so that `this` has code. -/
def deployed : State T [] := { State.init T with tx := { selfAddress := ⟨9, rfl⟩ } }

theorem self_call_stays_checked :
    (Prog.run deployed (sol[T]{ uint8 r = callSelf(255); })).halt? = some .revert ∧
    (Prog.run deployed (sol[T]{ uint8 r = callSelf(4); assert(r == 5); })).halt? = none := by
  decide +kernel

/-- `un`'s block wraps and its code after `_;` is checked; `dec` is checked under a caller's block. -/
theorem modifiers :
    Fails (sol[T]{ uint8 r = callUn(255); }) ∧ Fails (sol[T]{ uint r = callDec(0); }) ∧
    Ok (sol[T]{ uint8 r = callUn(1); assert(r == 2); assert(s8 == 1);
      uint d = callDec(1); assert(d == 7); assert(s == 0); }) := by decide +kernel

def Hole : Contract := contract!{
  uint8 s;
  modifier h() { unchecked { _; } }
  function f() h { s = s - 1; }
}

/-! solc: 'The placeholder statement "_" cannot be used inside an "unchecked" block.' -/

/-- error: #run: `_;` inside `unchecked { … }` -/
#guard_msgs in #run Hole.f()

/-! ## (3), (4): checks that `unchecked` does not remove -/

theorem zero_divisor :
    Fails (sol[T]{ uint r = udiv(5, 0); }) ∧ Fails (sol[T]{ uint r = umod(5, 0); }) ∧
    Fails (sol[T]{ int8 r = sdiv(5, 0); }) ∧ Fails (sol[T]{ int8 r = smod(5, 0); }) ∧
    Fails (sol[T]{ uint8 r = divA(5, 0); }) ∧ Fails (sol[T]{ uint8 r = modA(5, 0); }) ∧
    Fails (sol[T]{ uint8 r = divWrapped(5, 255); }) ∧
    Ok (sol[T]{ uint r = udiv(5, 2); assert(r == 2); int8 t = sdiv(-7, 2); assert(t == -3);
      t = smod(-7, 3); assert(t == -1); t = smod(-128, -1); assert(t == 0); }) := by decide +kernel

theorem bounds_stay :
    Fails (sol[T]{ uint r = atS(1); }) ∧ Fails (sol[T]{ uint r = popEmpty(); }) ∧
    Fails (sol[T]{ uint r = atMem(0); }) ∧
    (Prog.run (State.init T) (sol[T]{ uint r = toE(3); })).halt? = some .panic ∧
    (Prog.run (State.init T) (sol[T]{ uint r = toEw(2); })).halt? = some .panic ∧
    Ok (sol[T]{ uint r = atS(0); assert(r == 4); r = atMem(2); assert(r == 8);
      r = toE(2); assert(r == 2); r = toEw(255); assert(r == 0); }) := by decide +kernel

/-! ## (5), (6): wrapping -/

theorem wraps_unsigned :
    Ok (sol[T]{ uint8 r = add8(200, 100); assert(r == 44); r = sub8(1, 2); assert(r == 255);
      r = mul8(20, 20); assert(r == 144); r = half(255, 3); assert(r == 1);
      uint w = widen(255, 1); assert(w == 0); }) := by decide +kernel

theorem wraps_signed :
    Ok (sol[T]{ int8 r = sadd(127, 1); assert(r == -128); r = ssub(-128, 1); assert(r == 127);
      r = smul(-128, -1); assert(r == -128); r = smul(100, 3); assert(r == 44);
      r = sdiv(-128, -1); assert(r == -128); r = neg8(-128); assert(r == -128);
      int w = negW(type(int).min); assert(w == type(int).min); }) := by decide +kernel

theorem compound :
    Ok (sol[T]{ uint8 r = incU(255); assert(r == 0); r = comp(255); assert(r == 253);
      int8 t = decS(-128); assert(t == 127); t = compS(127, 2); assert(t == 2); }) := by decide +kernel

theorem powers :
    Ok (sol[T]{ uint8 r = pow8(2, 8); assert(r == 0); r = pow8(3, 6); assert(r == 217);
      r = pow8(0, 0); assert(r == 1); int8 t = powS(-2, 7); assert(t == -128);
      t = powS(3, 5); assert(t == -13); uint w = powW(2, 256); assert(w == 0); }) := by decide +kernel

/-- The update and the condition of a loop in a block wrap; those of a loop around it do not. -/
def loopRun := sol[T]{ uint r = upd(3); assert(r == 6); r = cond(250); assert(r == 5);
  r = doCond(7, 60); assert(r == 2); }
#guard Ok loopRun
def outerLoopRun := sol[T]{ uint8 r = updChecked(255, 250); }
#guard Fails outerLoopRun

/-! ## (7), (8): operands of other checks, and the statements after -/

theorem wrapped_operands :
    Ok (sol[T]{ uint r = ixAdd(type(uint).max); assert(r == 4); r = key(255); assert(r == 9);
      uint8 t = argW(255); assert(t == 0); t = argC(255); assert(t == 1);
      r = argS(0); assert(r == type(uint).max); }) ∧
    Ok (sol[T]{ uint r = ixNarrow(254); assert(r == 4); }) ∧
    Fails (sol[T]{ uint r = ixAdd(1); }) ∧ Fails (sol[T]{ uint r = ixNarrow(0); }) ∧
    Fails (sol[T]{ uint8 r = argC(254); }) ∧ Fails (sol[T]{ uint r = argS(5); }) := by decide +kernel

theorem after_block :
    Fails (sol[T]{ uint8 r = aft(255); }) ∧ Fails (sol[T]{ uint8 r = aftBranch(254); }) ∧
    Fails (sol[T]{ int8 r = aftNeg(-128); }) ∧
    Ok (sol[T]{ uint8 r = aft(4); assert(r == 4); r = aftBranch(255); assert(r == 1);
      int8 t = aftNeg(7); assert(t == 7); }) := by decide +kernel

/-- The rest of a loop's body after a block that may `continue`. -/
def afterLoopRun := sol[T]{ uint8 r = aftLoop(255, 2); assert(r == 2); r = aftLoop(253, 2); assert(r == 0); }
#guard Ok afterLoopRun

/-! ## Accepted by solc, refused here -/

/-- error: #run: `++` or `−−` inside an expression in `unchecked` -/
#guard_msgs in #run T.postIn(255)

/-- error: #run: `return` inside `unchecked { … }` with statements after the block -/
#guard_msgs in #run T.early(255)

/--
error: #run: se1 / g(-1) inside `unchecked`: a signed quotient of an operand with an effect
-/
#guard_msgs in #run T.divEffect(-128)

/-! ## Axioms -/

/-- info: 'Solidity.Examples.RedTeam.Hunt.UncheckedScope.div_assign_reverts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms div_assign_reverts

/-- info: 'Solidity.Examples.RedTeam.Hunt.UncheckedScope.div_assign_targets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms div_assign_targets

/-- info: 'Solidity.Examples.RedTeam.Hunt.UncheckedScope.div_assign_viaIR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms div_assign_viaIR

/-- info: 'Solidity.Examples.RedTeam.Hunt.UncheckedScope.div_wraps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms div_wraps

/-- info: 'Solidity.Examples.RedTeam.Hunt.UncheckedScope.div_assign_controls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms div_assign_controls

/-- info: 'Solidity.Examples.RedTeam.Hunt.UncheckedScope.calls_stay_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms calls_stay_checked

/-- info: 'Solidity.Examples.RedTeam.Hunt.UncheckedScope.self_call_stays_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms self_call_stays_checked

/-- info: 'Solidity.Examples.RedTeam.Hunt.UncheckedScope.modifiers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms modifiers

/-- info: 'Solidity.Examples.RedTeam.Hunt.UncheckedScope.zero_divisor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms zero_divisor

/-- info: 'Solidity.Examples.RedTeam.Hunt.UncheckedScope.bounds_stay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bounds_stay

/-- info: 'Solidity.Examples.RedTeam.Hunt.UncheckedScope.wraps_unsigned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms wraps_unsigned

/-- info: 'Solidity.Examples.RedTeam.Hunt.UncheckedScope.wraps_signed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms wraps_signed

/-- info: 'Solidity.Examples.RedTeam.Hunt.UncheckedScope.compound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compound

/-- info: 'Solidity.Examples.RedTeam.Hunt.UncheckedScope.powers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms powers

/-- info: 'Solidity.Examples.RedTeam.Hunt.UncheckedScope.wrapped_operands' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms wrapped_operands

/-- info: 'Solidity.Examples.RedTeam.Hunt.UncheckedScope.after_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms after_block

end Solidity.Examples.RedTeam.Hunt.UncheckedScope

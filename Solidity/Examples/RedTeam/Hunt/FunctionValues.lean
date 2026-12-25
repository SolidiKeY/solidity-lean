import Solidity.Backend.CompilerEndpoint
import Solidity.Calculus.Surface

/-!
# Function-value hunt: an external call reads a plain argument too late

**Claim.** `docs/solc-alignment.md`, "Evaluation order": "Preserve early reads before later effects".
So in `h(x, bump())` the argument `x` is read before `bump()` runs.

**solc's rule** (0.8.38). The arguments of an external call are evaluated left to right, each to a
value, under the legacy and the via-IR pipeline. With `x = 5`, `bump()` setting `x` to `9` and
returning `1`, and `pair(a, b) = 100 * a + b`, both `h(x, bump())` for `h = this.pair` and
`this.pair(x, bump())` return `501`, and `h(z, z++)` for a local `z = 5` returns `505`. Observed
with both pipelines, on `@ethereumjs/evm` 10.1.3 (Osaka).

**Culprit.** `Solidity/Syntax/Elab/Stmt.lean:476` (`extDispatchWith`): `if x.isPure then as := as ++
[x]` leaves a side-effect-free argument in place, while a later effectful one is captured in a local
before the call. A read of a variable has no effect, but its value depends on when it is read.
Internal calls through a value are not affected: `dispatchCaptures` captures every argument. The
direct call `this.pair(x, bump())` shows the same result without passing through `extDispatchWith`.

**Witness.** The elaborated program is accepted and calls `pair` with another value than solc does:
`value_wrong`, `value_wrong_viaIR`, `direct_wrong` and `local_wrong` return normally past a `require`
of the wrong result; `value_not_solc` reverts at a `require` of solc's. `internal_control` and
`captured_control` agree with solc. `compiler_refuses`: `Compiler.compile` does not accept the
program, so there is no compiled run to compare and no compiler theorem is refuted.

**Suggested fix.** Capture every argument in order in `extDispatchWith`, as `dispatchCaptures` does,
and the arguments of a direct external call likewise, unless no later argument has an effect.

**Not this finding.** A callee that is not a name is read before the arguments under both schedules:
a recorded deviation (`docs/feature-work/finite-dispatch.md`). `Source/IndexedEventOrder.lean` is
another order defect, of `emit` in the source semantics.

**What is left.** The hunt stopped at this finding, on point (5) of its plan. `calleeOrder`,
`external_callee` and `self_sender` were checked before it and follow solc. The uninitialized and
deleted values, equality, the candidates' types, overriding, recursion, the address and selector
parts and an address without code are not attacked here.
-/

namespace Solidity.HuntFunctionValues

open Solidity.Evm

def C : Contract := contract!{
  uint x;
  address who;
  function (uint) returns (uint) op;
  function (uint, uint) external returns (uint) ext;
  function pair(uint a, uint b) returns (uint r) { r = 100 * a + b; }
  function other(uint a, uint b) returns (uint r) { r = 7000 + a + b; }
  function bump() returns (uint r) { x = 9; r = 1; }
  function same(uint a) returns (uint r) { r = a; }
  function twice(uint a) returns (uint r) { r = 2 * a; }
  function setOp() returns (uint r) { op = twice; r = 7; }
  function setExt() returns (uint r) { ext = this.other; r = 1; }
  function record() returns (uint r) { who = msg.sender; r = 1; }
}

/-- `C` under solc's via-IR evaluation order. -/
def CIR : Contract := { C with evalOrder := .viaIR }

/-- The initial state of `D` at the address `7`. -/
def start (D : Contract) : State D [] :=
  { State.init D with tx := { (State.init D).tx with selfAddress := ⟨7, by decide⟩ } }

/-! ## The finding -/

def valueWrong := (sol[C]{
  x = 5; function (uint, uint) external returns (uint) h = this.pair;
  uint y = h(x, bump()); require(y == 901); } : Prog C [] _)

/-- Actual: the call receives `9`, the value `bump()` leaves in `x`. -/
theorem value_wrong : (Prog.run (start C) valueWrong).isOk = true := by decide +kernel

/-- Expected `501`, solc's result: the model reverts. -/
theorem value_not_solc : (Prog.run (start C) (sol[C]{
    x = 5; function (uint, uint) external returns (uint) h = this.pair;
    uint y = h(x, bump()); require(y == 501); })).halt? = some .revert := by decide +kernel

/-- The via-IR schedule gives the same wrong result. -/
theorem value_wrong_viaIR : (Prog.run (start CIR) (sol[CIR]{
    x = 5; function (uint, uint) external returns (uint) h = this.pair;
    uint y = h(x, bump()); require(y == 901); })).isOk = true := by decide +kernel

/-- So does the direct external call. -/
theorem direct_wrong : (Prog.run (start C) (sol[C]{
    x = 5; uint y = this.pair(x, bump()); require(y == 901); })).isOk = true := by decide +kernel

/-- A local is read late too: `605`, where solc returns `505`. -/
theorem local_wrong : (Prog.run (start C) (sol[C]{
    uint z = 5; function (uint, uint) external returns (uint) h = this.pair;
    uint y = h(z, z++); require(y == 605); })).isOk = true := by decide +kernel

theorem compiler_refuses :
    (Compiler.compile 0 (Frag.init []) valueWrong).isNone = true := by decide +kernel

/-! ## Controls that follow solc -/

/-- The same call through an internal value returns `501`. -/
theorem internal_control : (Prog.run (start C) (sol[C]{
    x = 5; function (uint, uint) returns (uint) h = pair;
    uint y = h(x, bump()); require(y == 501); })).isOk = true := by decide +kernel

/-- With `x` captured by hand the external call returns `501`. -/
theorem captured_control : (Prog.run (start C) (sol[C]{
    x = 5; function (uint, uint) external returns (uint) h = this.pair;
    uint a = x; uint y = h(a, bump()); require(y == 501); })).isOk = true := by decide +kernel

/-- An internal callee is read after its arguments under legacy (`14`), before them under via-IR
(`7`), as solc does. -/
theorem calleeOrder :
    (Prog.run (start C) (sol[C]{
      op = same; uint y = op(setOp()); require(y == 14); })).isOk = true ∧
    (Prog.run (start CIR) (sol[CIR]{
      op = same; uint y = op(setOp()); require(y == 7); })).isOk = true := by
  constructor <;> decide +kernel

/-- An external callee is read before its arguments: `pair` runs, not `other`. -/
theorem external_callee : (Prog.run (start C) (sol[C]{
    ext = this.pair; uint y = ext(3, setExt()); require(y == 301); })).isOk = true := by
  decide +kernel

/-- A call through `this.record` runs with the contract as `msg.sender`, unlike the caller. -/
theorem self_sender : (Prog.run (start C) (sol[C]{
    require(msg.sender != address(this));
    function () external returns (uint) h = this.record;
    uint y = h(); require(who == address(this)); })).isOk = true := by decide +kernel

open Lean Elab Command in
run_elab do
  for target in [``value_wrong, ``value_not_solc, ``value_wrong_viaIR, ``direct_wrong,
      ``local_wrong, ``compiler_refuses, ``internal_control, ``captured_control, ``calleeOrder,
      ``external_callee, ``self_sender] do
    let dependencies ← collectAxioms target
    unless dependencies.all (fun name =>
        [``propext, ``Classical.choice, ``Quot.sound].contains name) do
      throwError "unexpected logical dependencies for {target}: {dependencies}"

end Solidity.HuntFunctionValues

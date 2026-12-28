import Solidity.Backend.CompilerEndpoint
import Solidity.Calculus.Closers
import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.Surface
import Solidity.Examples.RedTeam.Source.Run
import Solidity.Frontend.Static.Consts
import Solidity.Semantics.Deploy
import Solidity.Syntax.Splice

/-!
# Hunt: when and in which order constants, immutables and initializers are evaluated

Two layers are attacked: `contract!{ … }`, where a `constant` or an `immutable` is a state variable
with an initializer (`Solidity/Syntax/Contract.lean:37`), and the source semantics
(`Solidity/Source/`), which has inheritance and both pipelines. **Outside source**, for every
value and refusal attributed to solc below: solc 0.8.30, optimizer off, legacy and via IR, the
contracts deployed and called on `@ethereumjs/evm` (Cancun). The `#guard`s are evaluated runs of
the source semantics, not kernel theorems, as in `Solidity/Examples/RedTeam/Source/`.

## Findings

**1. A constant declared after its use reads as `0` (`Forward`).** In solc a constant has one value,
wherever it is declared. `contract!` runs its initializer at deployment in declaration order, so
`uint x = K; uint constant K = 5;` leaves `x = 0` (solc: 5), and `A = B + 1` before `B = 2` is `1`
and stays so (solc: 3). `calculus` derives the wrong value.
Culprit: `Solidity/Syntax/Elab/Arms.lean:835` (`calleeBody` runs `C.inits` in order, constants
among them). `Solidity/Frontend/ExecutableAst/Shared/Translate.lean:727` builds the same roots from
solc's JSON (read, not run here). Suggested fix: run the constants' initializers first, in
dependency order, or substitute them, as the `SolcJson` import does; refuse a cycle.

**2. A constant is computed by the deployment (`Late`).** Same culprit, two more effects. A constant
whose checked arithmetic overflows makes the deployment revert, where solc deploys and only a use
can panic (`overflow_reverts`). An initializer that is no compile-time constant (`msg.sender`,
a state variable) and a cycle are accepted; solc rejects them (`environment`, `cycle`).
Suggested fix: as for 1, with solc's purity check.

**3. Constants and immutables take storage slots (`Slots`).** `Solidity/Evm/Layout.lean:7` claims
the layout "what solc does"; `rootSlot` (`:56`) counts every root of `C.vars`. With a constant and
an immutable before it, `x` is compiled to slot `2`; solc gives it slot `0`. Seen by a raw storage
read or a `delegatecall`, not by the typed run. Suggested fix: leave such roots out of the
layout, or refuse them in the compiled fragment.

**4. Via IR, a constant's arithmetic mode is that of each use, in the source semantics too
(`Source.mode`).** solc's IR pipeline evaluates a constant in the mode of the use it generates
first; `Solidity/Source/Eval.lean:712-717` evaluates it in the frame of the current use under both
pipelines. Both directions differ: a call that returns 44 fails, and one that panics returns 44.
`RedTeam/Frontend/ConstantWrapViaIR.lean` records the first direction for the `SolcJson` import.

## Already recorded, not findings

* `contract!` accepts a write to a constant or an immutable (`RedTeam/Typing/ConstantWrite.lean`);
  `Known` shows it inside a constructor.
* The source semantics evaluates several base-constructor arguments in the order written, not in
  solc's (`RedTeam/Source/BaseArgOrder.lean`). `baseArgument` has one argument, and the two order
  theorems say when the arguments are evaluated, not in which order among themselves.
* The source elaborator refuses an immutable assigned in a constructor, which solc accepts
  (`docs/coverage-plan.md`, S02 status).

## Coverage by point

| Point | `contract!` | Source semantics |
|---|---|---|
| 1. initializer reading a later variable | `forward_variable` | `forward` |
| 2. bases, initializers, constructor bodies | `order` (no inheritance here) | `legacy_order`, `viaIR_order`, `bases`, `baseArgument`; several arguments: known defect |
| 3. immutable read early, assigned twice | `early_and_twice` | unsupported: `immutable_unsupported` |
| 4. immutable from `msg.sender`, an argument | `sender_and_argument`, `parameter_scope` | `sender` (inline only) |
| 5. constant from a constant, a hash | `hash` (declared in order; else finding 1) | `constants`; a hash is only checked to be pure |
| 6. illegal writes | known defect | `no_write`, `writes_refused` |
| 7. slots | finding 3 | not attacked: its storage is by path |
-/

namespace Solidity.HuntConstantsImmutables

/-- The deployment `P` by account 7, without value, succeeds: every `assert` of `P` itself
that the run reaches holds. -/
def deploys {C : Contract} {Γ : Ctx} (P : Prog C [] Γ) : Bool :=
  match C.deployT P { msgSender := ⟨7, rfl⟩ } with
  | .ok _ => true
  | .error _ => false

/-! ## Finding 1 -/

namespace Forward

def C : Contract := contract!{
  uint x = K;
  uint constant K = 5;
  uint constant A = B + 1;
  uint constant B = 2; }

/-- Actual: `x` is `0` and `A` is `1`. -/
theorem actual : deploys sol[C]{ constructor();
    assert(x == 0); assert(K == 5); assert(A == 1); assert(B == 2); } = true := by decide +kernel

/-- Expected: solc's `x == 5` and `A == 3`; each fails. -/
theorem expected_fails : deploys sol[C]{ constructor(); assert(x == 5); } = false ∧
    deploys sol[C]{ constructor(); assert(A == 3); } = false := by decide +kernel

local instance : InContract := ⟨C⟩
open scoped Scoped in
/-- Actual: the calculus derives the value solc does not give. -/
theorem calculus :
    ⊢ dl!{ { storage := mtSt } ⟨ constructor(); uint r = x; ⟩ r == 0 } := by sol_prove

/-- Declared before their uses, the same constants have solc's values. -/
def Ordered : Contract := contract!{
  uint constant K = 5;
  uint constant B = 2;
  uint constant A = B + 1;
  uint x = K; }

theorem ordered : deploys sol[Ordered]{ constructor(); assert(x == 5); assert(A == 3); } = true := by
  decide +kernel

end Forward

/-! ## Finding 2 -/

namespace Late

def Overflow : Contract := contract!{
  uint8 constant X = 200;
  uint8 constant Y = X + 100;
  function a() public returns (uint8) { unchecked { return Y; } } }

/-- Actual: the deployment reverts. solc deploys the contract, and `a()` returns 44. -/
theorem overflow_reverts :
    (match Overflow.deployT sol[Overflow]{ constructor(); } { msgSender := ⟨7, rfl⟩ } with
      | .ok _ => none
      | .error halt => some halt) = some .revert := by decide +kernel

/-- solc: "Initial value for constant variable has to be compile-time constant." -/
def Environment : Contract := contract!{
  uint x = 3;
  address constant K = msg.sender;
  uint constant J = x; }

theorem environment : deploys sol[Environment]{ constructor();
    assert(K == address(7)); assert(J == 3); } = true := by decide +kernel

/-- solc: "The value of the constant K has a cyclic dependency via J." -/
def Cycle : Contract := contract!{ uint constant K = J; uint constant J = K; }

theorem cycle : deploys sol[Cycle]{ constructor(); assert(K == 0); assert(J == 0); } = true := by
  decide +kernel

end Late

/-! ## Finding 3 -/

namespace Slots
open Solidity.Evm

def C : Contract := contract!{ uint constant K = 1; uint immutable I = 2; uint x; }
/-- What is left in storage under solc. -/
def Plain : Contract := contract!{ uint x; }

def P := (sol[C]{ x = 3; } : Prog C [] _)

/-- Actual: slot `2`. Expected: slot `0`, which `x` has without the other two. -/
theorem slots : rootSlot C "x" = .root 2 ∧ rootSlot Plain "x" = .root 0 := by decide +kernel

theorem accepted : (Compiler.compile 0 (Frag.init []) P).isSome = true := by decide +kernel

/-- The words a successful run leaves in slots `0` and `2`. -/
def words : Evm.Out → Option (Nat × Nat)
  | .ok m _ => some (m.store (.root 0), m.store (.root 2))
  | _ => none

/-- Actual: the compiled `x = 3;` writes slot `2` and leaves slot `0` alone. -/
theorem compiled : words (run (compileProg 0 P) (Machine.init (fun _ => 0) (wmod 0))) =
    some (0, 3) := by decide +kernel

end Slots

/-! ## The known defect: a write to a constant -/

namespace Known

/-- solc: "Cannot assign to a constant variable." -/
def C : Contract := contract!{ uint constant K = 1; constructor() { K = 2; } }

theorem constant_written : deploys sol[C]{ constructor(); assert(K == 2); } = true := by
  decide +kernel

end Known

/-! ## `contract!` agrees with solc -/

namespace Agree

def Variables : Contract := contract!{ uint a = b + 1; uint b = 5; }

/-- Point 1: a later state variable still holds its default. -/
theorem forward_variable :
    deploys sol[Variables]{ constructor(); assert(a == 1); assert(b == 5); } = true := by
  decide +kernel

def Order : Contract := contract!{
  uint n;
  uint a = t();
  uint b = t();
  uint immutable I = t();
  modifier m() { n = n + 100; _; }
  function t() internal returns (uint) { n = n + 1; return n; }
  constructor() m { n = n * 10; } }

/-- Point 2: the initializers in declaration order, each once, then the modifier and the body. -/
theorem order : deploys sol[Order]{ constructor();
    assert(a == 1); assert(b == 2); assert(I == 3); assert(n == 1030); } = true := by
  decide +kernel

def Early : Contract := contract!{
  uint s;
  uint immutable I;
  constructor() { s = I; I = 4; I = I + 5; } }

/-- Point 3: the immutable reads `0` before its assignment, and the second one counts. -/
theorem early_and_twice :
    deploys sol[Early]{ constructor(); assert(s == 0); assert(I == 9); } = true := by
  decide +kernel

def Argument : Contract := contract!{
  address immutable o = msg.sender;
  uint immutable I;
  uint d = I + 1;
  constructor(uint v) { I = v + 1; } }

/-- Point 4: the deployer and the argument; `d` is initialized before `I` is assigned. -/
theorem sender_and_argument : deploys sol[Argument]{ constructor(41);
    assert(o == address(7)); assert(I == 42); assert(d == 1); } = true := by decide +kernel

def Scope : Contract := contract!{
  uint a = 1;
  uint b = a + 1;
  constructor(uint a) { b = b + a; } }

/-- Point 4: an initializer does not see the constructor's parameter of the same name. -/
theorem parameter_scope :
    deploys sol[Scope]{ constructor(40); assert(a == 1); assert(b == 42); } = true := by
  decide +kernel

def Hash : Contract := contract!{
  uint constant A = 2;
  uint constant B = A * 3;
  bytes32 constant H = keccak256("abc");
  bytes32 constant H2 = H; }

/-- Point 5: a constant of a constant, and `keccak256("abc")` as solc computes it. -/
theorem hash : deploys sol[Hash]{ constructor(); assert(B == 6); assert(H2 == H);
    assert(uint(H) ==
      35286403120855365962805127237049809881669876751651884979611909062921250761797); } = true := by
  decide +kernel

end Agree

/-! ## The source semantics -/

namespace Source
open Solidity.Source Solidity.Examples.RedTeam.Source
open Solidity.Roadmap (Outcome Pipeline)

/-- Point 6: a name that resolves to a constant or an immutable is no assignable location, in any
context, a constructor's included. -/
theorem no_write {Γ : Source.Ctx} {x : String} {d : Source.Decl} {τ : STy}
    (h : Γ.resolve x = some (.decls [d])) (hm : d.mutable = false) :
    ¬ Nonempty (LVal Γ (.ident x) τ) := by
  rintro ⟨l⟩
  cases l with
  | loc h' _ => rw [h] at h'; cases h'
  | state h' _ m => rw [h] at h'; cases h'; rw [hm] at m; cases m

/-- Point 2, legacy: the initializers of every contract, most base first; then the base arguments,
their own order not stated here; then the constructor bodies, most base first. -/
theorem legacy_order {E : Env} (G : Glob E) (F : Fr) (n : Nat) (c : String)
    (lc : Locals E.layout (G.prog.ctorLocals c)) (h : G.pipeline = .legacy) :
    construct G F n c lc = (do
      for X in ((E.linearize c).getD [c]).reverse do runInits G F n (G.prog.inits X)
      let acc ← collectArgs G F n ((E.linearize c).getD [c]) [⟨c, lc⟩]
      for X in ((E.linearize c).getD [c]).reverse do runCtorBody G F n acc X) := by
  simp only [construct, h]

/-- Point 2, via IR: the base arguments, their own order not stated here; then, most base first,
each contract's initializers and its constructor body. -/
theorem viaIR_order {E : Env} (G : Glob E) (F : Fr) (n : Nat) (c : String)
    (lc : Locals E.layout (G.prog.ctorLocals c)) (h : G.pipeline = .viaIR) :
    construct G F n c lc = (do
      let acc ← collectArgs G F n ((E.linearize c).getD [c]) [⟨c, lc⟩]
      for X in ((E.linearize c).getD [c]).reverse do
        runInits G F n (G.prog.inits X)
        runCtorBody G F n acc X) := by
  simp only [construct, h]

/-- Deploying `C` succeeds and the getters or functions `fs` then have the outcomes `os`. -/
def gives (p : Pipeline) (text : String) (fs : List String) (os : List Outcome) : Bool :=
  run p text "C" (fs.map (⟨·, 0, []⟩)) == some (.success [] :: os)

/-- The text parses; the result says whether it elaborates and whether its constants are pure. -/
def checks (text : String) : Option (Bool × Bool) :=
  match Solidity.Frontend.Checked.parse text.toUTF8.toList with
  | .error _ => none
  | .ok u =>
    let r := resolveUnit { pipeline := .legacy } u
    some ((elaborate r).isSome, Solidity.Frontend.Static.constInitsB r)

/-- Point 1. -/
def forward : String := "contract C { uint public a = b + 1; uint public b = 5; }"
#guard gives .legacy forward ["a()", "b()"] [ret 1, ret 5]
#guard gives .viaIR forward ["a()", "b()"] [ret 1, ret 5]

/-- Points 1 and 5: the constants of finding 1 have solc's values here. -/
def constants : String := "contract C {
  uint public x = K; uint public constant K = 5;
  uint public constant A = B + 1; uint public constant B = 2; }"
#guard gives .legacy constants ["x()", "K()", "A()", "B()"] [ret 5, ret 5, ret 3, ret 2]
#guard gives .viaIR constants ["x()", "K()", "A()", "B()"] [ret 5, ret 5, ret 3, ret 2]

/-- Point 2: `C`'s initializer runs before `A`'s body (legacy) or after it (via IR). -/
def bases : String := "
contract A { uint public a = 1; constructor() { a = a + 10; } }
contract C is A { uint public c = a; constructor() { a = a * 2; } }"
#guard gives .legacy bases ["a()", "c()"] [ret 22, ret 1]
#guard gives .viaIR bases ["a()", "c()"] [ret 22, ret 11]

/-- Point 2: a base argument that reads a variable the derived contract initializes. -/
def baseArgument : String := "
contract A { uint public a; constructor(uint v) { a = v; } }
contract C is A { uint public c = 7; constructor() A(c) {} }"
#guard gives .legacy baseArgument ["a()", "c()"] [ret 7, ret 7]
#guard gives .viaIR baseArgument ["a()", "c()"] [ret 0, ret 7]

/-- Point 4: inline immutables; the deployer is account 7. -/
def sender : String := "contract C {
  address public immutable o = msg.sender; uint public immutable I = 3; uint public d = I + 1; }"
#guard gives .legacy sender ["o()", "I()", "d()"] [ret 7, ret 3, ret 4]
#guard gives .viaIR sender ["o()", "I()", "d()"] [ret 7, ret 3, ret 4]

/-- One variable with an attribute, written by a statement of a function and of the constructor. -/
def writes (qualifier inFunction inConstructor : String) : String :=
  "contract C { uint " ++ qualifier ++ " K = 1; constructor() { " ++ inConstructor ++
    " } function f() public { " ++ inFunction ++ " } }"

/-- Point 6: each form of write is refused, for a constant in the constructor too; the control is
the same text without `constant` or `immutable`, or without the write. -/
def writes_refused : Bool := ["K = 2;", "K += 2;", "K++;", "delete K;"].all fun s =>
  checks (writes "constant" s "") == some (false, true) &&
  checks (writes "immutable" s "") == some (false, true) &&
  checks (writes "constant" "" s) == some (false, true) &&
  checks (writes "public" s s) == some (true, true)
#guard writes_refused
#guard checks (writes "constant" "" "") == some (true, true)
#guard checks (writes "immutable" "" "") == some (true, true)

/-- Point 3: solc accepts an immutable assigned in the constructor; the elaborator refuses it, an
unsupported form. -/
def immutable_unsupported : String := writes "immutable" "" "K = 2;"
#guard checks immutable_unsupported == some (false, true)

-- Point 5: a constant that is no compile-time constant is refused by `constInitsB`
-- (`Solidity/Frontend/Static/Consts.lean`), not by `elaborate`.
#guard checks "contract C { address constant K = msg.sender; }" == some (true, false)
#guard checks "contract C { uint x; uint constant K = x; }" == some (true, false)
#guard checks "contract C { bytes32 constant H = keccak256(\"abc\"); }" == some (true, true)

/-! ### Finding 4 -/

/-- `Y` overflows; `a` and `b` read it in the two modes, `a` first. -/
def mode (first second : String) : String := "contract C {
  uint8 constant X = 200; uint8 constant Y = X + 100;
  function a() public returns (uint8) { " ++ first ++ " }
  function b() public returns (uint8) { " ++ second ++ " } }"
def wrapped : String := "unchecked { return Y; }"
def checked : String := "return Y;"

/-- Of two transactions after the deployment, `f` reverts with the whole data of `Panic(0x11)` and
`g` then returns `n`. -/
def panics (p : Pipeline) (text f g : String) (n : Nat) : Bool :=
  match run p text "C" [⟨f, 0, []⟩, ⟨g, 0, []⟩] with
  | some [.success [], .revert d, o] => d == panicData .arithmetic && o == ret n
  | _ => false

-- legacy, as solc: the mode of each use
#guard panics .legacy (mode wrapped checked) "b()" "a()" 44
#guard panics .legacy (mode checked wrapped) "a()" "b()" 44
-- via IR, solc: `a()` and `b()` return 44
#guard panics .viaIR (mode wrapped checked) "b()" "a()" 44
-- via IR, solc: `a()` and `b()` panic
#guard panics .viaIR (mode checked wrapped) "a()" "b()" 44

end Source

open Lean Elab Command in
run_elab do
  for target in [``Forward.actual, ``Forward.expected_fails, ``Forward.calculus, ``Forward.ordered,
      ``Late.overflow_reverts, ``Late.environment, ``Late.cycle, ``Slots.slots, ``Slots.accepted,
      ``Slots.compiled, ``Known.constant_written, ``Agree.forward_variable, ``Agree.order,
      ``Agree.early_and_twice, ``Agree.sender_and_argument, ``Agree.parameter_scope, ``Agree.hash,
      ``Source.no_write, ``Source.legacy_order, ``Source.viaIR_order] do
    let dependencies ← collectAxioms target
    unless dependencies.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "unexpected logical dependencies for {target}: {dependencies}"

end Solidity.HuntConstantsImmutables

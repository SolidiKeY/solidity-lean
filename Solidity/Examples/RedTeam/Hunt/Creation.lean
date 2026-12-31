import Solidity.Backend.CompilerEndpoint
import Solidity.Calculus.Closers
import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.Surface
import Solidity.Examples.RedTeam.Source.Run
import Solidity.Semantics.ContractWorld
import Solidity.Semantics.Deploy
import Solidity.Syntax.Splice

/-!
# Creation hunt: constructors, immutables and contract creation

"solc" is 0.8.38+commit.1835d247 (legacy and via IR, optimizer off), its code run by one
transaction per step on `@ethereumjs/vm` (Osaka). "Source" is `Solidity.Source.deploy`, "typed" is
`Contract.deployT` with the program `constructor();`. Three findings, then the points that agree.

## Finding 1. A constructor runs its own contract's code (`SelfCode`)

**Claim.** `Solidity/Examples/Tactics/SelfCall.lean`: a self-call runs the callee "when the receiver
is the contract's own address". So a derived constructor obligation holds of the deployment.
**Culprit.** `Solidity/Syntax/Elab/Stmt.lean:203` (`trySelfBodyWith`) and `:236`
(`receiveSelfBodyWith`) attach the body without asking whether the caller is a constructor. During
construction the account has no code. `docs/options.md` O8 does not mention it.
**Outside source.** `Value`, deployed with 1 or more: solc leaves `a = 1`, `b = true`; the model
leaves `a = 2`, and the calculus derives `[ constructor(); ] a == 2` from the deployment's state.
`Plain` and `Try`: solc checks the code size, outside the `catch`, so both deployments revert; the
model deploys them. **Suggested fix.** In a constructor, its initializers and what they call, give
these forms no self body: `this.f()` reverts, with `try` or without; a funded value call to `this`
succeeds and runs nothing.
**Beside it.** `unfunded_run`: the self branch of `TRun.tryCall` has no funding check, so a value call
to `this` of more than the balance runs `receive` too. solc gives `b = false`, in a constructor or not.

## Finding 2. A deployment leaves its transient storage (`Transient`)

**Culprit.** `Solidity/Source/Semantics.lean` (`deploy`) does not end the transaction, as `runTx`
does with `endTx`; `sessionFrom` goes on from that state. **Outside source.** solc: `t()` returns 0
in the next transaction; Source returns 5. **Suggested fix.** `endTx` after the deployment.

## Finding 3. Legacy initializers run before the value check (`CheckOrder`)

**Culprit.** `Solidity/Source/Semantics.lean` (`deploy`) checks the value and the length of the
arguments first in both pipelines; solc legacy runs the initializers before both checks.
**Outside source.** `uint x = 1 / x;` deployed with value 1 to a constructor that is not payable:
solc legacy reverts with `Panic(0x12)`, via IR with no data; Source reverts with no data in both.
With too few arguments solc legacy gives `Panic(0x12)` too and Source, run in `.legacy` only, no data;
via IR was not compared. **Suggested fix.**
Under `.legacy`, run the initializers before the two checks.

These are runs of the models and, in finding 1, a derivable sequent, not refutations of a goal
theorem. The theorems are checked by the kernel, the `#guard` lines by evaluation.
Known before and not repeated: `Source/BaseArgOrder`, `Source/ConstructorBalance`,
`Source/ConstructorSelfPayment`, `Typing/ConstantWrite`.

## The eight points

1. `Order`: legacy runs every initializer, then every body; via IR contract by contract. The typed
   side has bases only in an import; `Examples/Tactics/Inheritance.lean` checks the legacy order.
   Not attacked here: an import under via IR.
2. `Order`: in one text initializers read a base's variable and the base's constructor body calls
   the override; in the other a base's initializer calls the override, which reads a derived variable.
3. `Immutable`: solc reads 0 before the assignment and allows several, or none on a branch, in the
   constructor. The typed run agrees; Source agrees on reads and refuses an assignment, a
   known limit (`docs/coverage-plan.md`, S02 status).
4. `World`, `Reverts`: no contract, no write, no payment; the creator gets the revert.
5. `World`, `Reverts`: the creation reverts; an implicit constructor is not payable.
6. Finding 1 for the typed run. `Reverts`: `this.f()` reverts in Source, as in solc.
7. `World`: the caller of `World.create` names the address, and an occupied one is refused. A
   nonce that a failed creation uses up is not modelled (a limit).
8. Source refuses `salt`. In `World` a creation at an occupied address fails, and one at the address
   of a failed creation succeeds. The caller gives the address; how CREATE2 derives it, from the
   salt and the initcode, is not modelled (a limit).

The compiler refuses the ten constructor programs listed in `compiled_refused`, so there is no
compiled run of them to compare.
-/

namespace Solidity.HuntCreation

/-- The value of the state variable `r` after a run that succeeds. -/
def valueOf {C : Contract} {Γ : Ctx} {p : PrimTy} (r : SRef C (.prim p)) :
    TRes (State C Γ) → Option p.Denote
  | .ok σ => (σ.storage.find r).map fun | .prim v => v
  | .error _ => none

/-- Deployed at address 7 with `value`. -/
def at7 (value : Semantics.Word := ⟨0, rfl⟩) : TTx := { selfAddress := ⟨7, rfl⟩, msgValue := value }

namespace SelfCode

/-- `receive() external payable { a = 2; }`, and a constructor that pays `this`. -/
def Value : Contract := contract!{
  uint a; bool b;
  function receive() public payable { a = 2; }
  constructor() payable {
    require(msg.value > 0); a = 1; (bool ok, ) = payable(this).call{value: 1}(""); b = ok; } }

def valueCtor : Prog Value [] [] := sol[Value]{ constructor(); }

/-- Actual: `a = 2`. Expected (solc): `a = 1`, `b = true`. -/
theorem value_run :
    (valueOf (SRef.ofRoot "a" rfl) (Value.deployT valueCtor (at7 ⟨5, rfl⟩))).map (·.1) = some 2 ∧
    valueOf (SRef.ofRoot "b" rfl) (Value.deployT valueCtor (at7 ⟨5, rfl⟩)) = some true := by
  decide +kernel

local instance : InContract := ⟨Value⟩

/-- Actual: derived. Expected: false of every deployment that succeeds, since solc's
leaves `a = 1`; the box also accepts a revert, which the constructor's `require` allows. -/
theorem value_calculus : ⊨ᶠ dl!{
    { storage := mtSt ‖ net := store(mtSt, at(msg.sender), msg.value) ‖ selfBalance := msg.value }
      [ constructor(); ] (a == 2) } := by sol_prove

def Unfunded : Contract := contract!{
  uint a; bool b;
  function receive() public payable { a = 2; }
  constructor() payable { a = 1; (bool ok, ) = payable(this).call{value: 9}(""); b = ok; } }

/-- Actual: `a = 2`, `b = true` with a balance of 5. Expected (solc): `a = 1`, `b = false`. -/
theorem unfunded_run :
    (valueOf (SRef.ofRoot "a" rfl)
      (Unfunded.deployT sol[Unfunded]{ constructor(); } (at7 ⟨5, rfl⟩))).map (·.1) = some 2 ∧
    valueOf (SRef.ofRoot "b" rfl)
      (Unfunded.deployT sol[Unfunded]{ constructor(); } (at7 ⟨5, rfl⟩)) = some true := by
  decide +kernel

def Plain : Contract := contract!{
  uint a; function f() public { a = 2; } constructor() { a = 1; this.f(); } }

/-- Actual: the deployment succeeds. Expected (solc): it reverts. -/
theorem plain_run : (valueOf (SRef.ofRoot "a" rfl)
    (Plain.deployT sol[Plain]{ constructor(); } at7)).map (·.1) = some 2 := by decide +kernel

def Try : Contract := contract!{
  uint a; uint b;
  function f() public { a = 2; }
  constructor() { a = 1; try this.f() { b = 5; } catch { b = 6; } } }

def tryCtor : Prog Try [] [] := sol[Try]{ constructor(); }

/-- Actual: the deployment succeeds. Expected (solc): it reverts. -/
theorem try_run :
    (valueOf (SRef.ofRoot "a" rfl) (Try.deployT tryCtor (at7))).map (·.1) = some 2 ∧
    (valueOf (SRef.ofRoot "b" rfl) (Try.deployT tryCtor (at7))).map (·.1) = some 5 := by
  decide +kernel

end SelfCode

open Solidity.Source Solidity.Source.SemanticsExamples Solidity.Source.Examples
open Solidity.Roadmap (Outcome Pipeline)
open Solidity.Examples.RedTeam.Source (run ret Call)

/-- The outcomes of deploying `C` of `text`, then of calling its getters. -/
def outcomes (p : Pipeline) (text : String) (getters : List String) (value : Nat := 0) :
    Option (List Outcome) :=
  run p text "C" (getters.map fun g => { sig := g }) value

/-- The text parses, and `elaborate` refuses it under both pipelines. -/
def refuses (text : String) : Bool :=
  match Solidity.Frontend.Checked.parse text.toUTF8.toList with
  | .error _ => false
  | .ok u => [Pipeline.legacy, .viaIR].all fun p => (elaborate (resolveUnit { pipeline := p } u)).isNone

/-- Under both pipelines the getters return `values` after a deployment that succeeds. -/
def leaves (text : String) (getters : List String) (values : List Nat) : Bool :=
  [Pipeline.legacy, .viaIR].all fun p =>
    outcomes p text getters == some (.success [] :: values.map ret)

namespace Transient

def tDecl : Syn (.part false) := .stateVar u256 (some .pub) none none true "t" .none

/-- `contract C { uint public transient t; constructor() { t = 5; } }`; the tree has the constructor
with an empty body, and `P` supplies the assignment. -/
def E : Env := (Syn.unit (.cons (.contract false "C" .none .nil (.cons tDecl
  (.cons (.constructor .nil .nil false none (.block .nil)) .nil))) .nil)).env

def t : Source.Decl := ⟨.stateVar, "t", some "C", false, tDecl⟩
theorem t_ty : t.varTy E = some uint := by decide

def P : Program E where
  body _ := none
  consts _ := none
  inits _ := []
  ctor c := if c = "C" then some ⟨[], [], false, [], [], .stmt (.expr (.assign (.state t t_ty rfl)
    (.conv (.const (Q.ofInt 5)) (.inl (lit_ok _ _ 5 (by decide)))))) .nil, []⟩ else none
  ctorLocals _ := []
  baseArgs _ := []
  contracts := ["C"]

/-- One request after the deployment: `t()`. -/
def env : Solidity.Roadmap.SessionEnv :=
  { envS with requests := fun _ i =>
      if i = 0 then some (.request ⟨user, addr 0, word 0, word 0, selOf "t()"⟩) else none }

/-- Actual: the session's second transaction reads 5. Expected (solc): 0. -/
theorem session_leaks (p : Pipeline) :
    (sessionFrom ⟨P, p, toyFixed, "C"⟩ env (addr 0) 30).final = some (ret 5) := by
  cases p <;> decide +kernel

-- the same from the source text
#guard leaves "contract C { uint public transient t; constructor() { t = 5; } }" ["t()"] [5]
-- control: the assignment runs in a transaction of its own, and the next one reads 0
#guard [Pipeline.legacy, .viaIR].all fun p =>
  outcomes p "contract C { uint public transient t; function s() public { t = 5; } }" ["s()", "t()"] ==
    some [.success [], .success [], ret 0]

end Transient

namespace CheckOrder

def xDecl (e : Syn (.opt .expr)) : Syn (.part false) := .stateVar u256 (some .pub) none none false "x" e

/-- `contract C { uint public x = 1 / x; }` -/
def text : String := "contract C { uint public x = 1 / x; }"

def E : Env := (Syn.unit (.cons (.contract false "C" .none .nil (.cons (xDecl .none) .nil)) .nil)).env

def x : Source.Decl := ⟨.stateVar, "x", some "C", false, xDecl .none⟩
theorem x_ty : x.varTy E = some uint := by decide

def P : Program E where
  body _ := none
  consts _ := none
  inits c := if c = "C" then [⟨x, uint, x_ty, .binary .div
    (.conv (.const (Q.ofInt 1)) (.inl (lit_ok _ _ 1 (by decide)))) (.state x x_ty)⟩] else []
  ctor _ := none
  ctorLocals _ := []
  baseArgs _ := []
  contracts := ["C"]

def deployed (p : Pipeline) (value : Nat) : Option Outcome :=
  (runAt (fun n => deploy (E := E) ⟨P, p, toyFixed, fun _ => word 0, fun _ _ => false,
    answerOnly, word 0⟩ n "C" thisC user (Solidity.Examples.RedTeam.Source.w value) [])
    (St.init E) 20).1.toOption

/-- Actual: with value 1, no data. Expected: solc legacy returns `Panic(0x12)`, as without value. -/
theorem no_data : deployed .legacy 1 = some (.revert []) ∧
    deployed .legacy 0 = some (.revert (panicData .divZero)) := by decide +kernel

/-- Agreement: solc via IR. -/
theorem viaIR_agrees : deployed .viaIR 1 = some (.revert []) ∧
    deployed .viaIR 0 = some (.revert (panicData .divZero)) := by decide +kernel

#guard outcomes .legacy text [] 1 == some [.revert []]
#guard outcomes .legacy text [] == some [.revert (panicData .divZero)]
-- too few arguments: solc legacy returns `Panic(0x12)` here too; via IR is not checked
#guard outcomes .legacy "contract C { uint public x = 1 / x; constructor(uint y) {} }" [] ==
  some [.revert []]

end CheckOrder

namespace Order

/-- `m` and `d` read the base's `n`; the base's body calls the override of `g`. -/
def text : String := "
contract A { uint public n = 1; uint public s; constructor() { s = g(); }
  function g() internal virtual returns (uint) { return 1; } }
contract C is A { uint public m = n + 1; uint public d = n; constructor() { n = 9; }
  function g() internal override returns (uint) { n = n + 5; return m; } }"

-- solc: the same values
#guard outcomes .legacy text ["n()", "s()", "m()", "d()"] ==
  some [.success [], ret 9, ret 2, ret 2, ret 1]
#guard outcomes .viaIR text ["n()", "s()", "m()", "d()"] ==
  some [.success [], ret 9, ret 0, ret 7, ret 6]

-- a base initializer calls the override, which reads `m` before its initializer: 0
#guard leaves "
contract A { uint public x = g(); function g() internal virtual returns (uint) { return 1; } }
contract C is A { uint m = 7; uint public y = x + 1;
  function g() internal override returns (uint) { return m + 3; } }" ["x()", "y()"] [3, 4]

end Order

namespace Immutable

-- read before its initializer, and never assigned: 0
#guard leaves "contract C { uint public a = b + 1; uint public immutable b = 7; }"
  ["a()", "b()"] [1, 7]
#guard leaves "contract C { uint public immutable b; uint public c = b + 1; }" ["b()", "c()"] [0, 1]
-- an assignment is refused, where solc allows the first two
#guard refuses "contract C { uint public immutable b = 7; constructor() { b = 8; } }"
#guard refuses "contract C { uint public immutable b; constructor() { if (b == 0) b = 3; } }"
#guard refuses "contract C { uint public immutable b; function f() public { b = 3; } }"

def Early : Contract := contract!{ uint a = b + 1; uint immutable b = 7; constructor() { } }
def Twice : Contract := contract!{ uint immutable x = 7; constructor() { x = 8; x = x + 1; } }
def Branch : Contract := contract!{ uint immutable x; constructor(bool f) { if (f) { x = 3; } } }

/-- solc: the same values. -/
theorem typed :
    (valueOf (SRef.ofRoot "a" rfl) (Early.deployT sol[Early]{ constructor(); } at7)).map (·.1) = some 1 ∧
    (valueOf (SRef.ofRoot "b" rfl) (Early.deployT sol[Early]{ constructor(); } at7)).map (·.1) = some 7 ∧
    (valueOf (SRef.ofRoot "x" rfl) (Twice.deployT sol[Twice]{ constructor(); } at7)).map (·.1) = some 9 ∧
    (valueOf (SRef.ofRoot "x" rfl) (Branch.deployT sol[Branch]{ constructor(true); } at7)).map (·.1) =
      some 3 ∧
    (valueOf (SRef.ofRoot "x" rfl) (Branch.deployT sol[Branch]{ constructor(false); } at7)).map (·.1) =
      some 0 := by decide +kernel

end Immutable

namespace Reverts

-- a constructor that reverts: the revert's data goes to the creator
#guard outcomes .legacy "contract C { uint public a = 5; constructor() { a = 1 / (a - 5); } }" [] ==
  some [.revert (panicData .divZero)]
-- value: the constructor of `C` decides, and an implicit one is not payable
#guard outcomes .legacy "contract C { constructor() {} }" [] 1 == some [.revert []]
#guard outcomes .legacy "contract A { constructor() payable {} } contract C is A { }" [] 1 ==
  some [.revert []]
-- the code is empty in the constructor
#guard outcomes .legacy "contract C { constructor() { this.f(); } function f() public {} }" [] ==
  some [.revert []]
-- creation expressions are refused; the same text without one is accepted
#guard outcomes .legacy "contract D {} contract C { function f() public { } }" [] == some [.success []]
#guard ["new D();", "new D{salt: bytes32(0)}();", "try new D() {} catch {}"].all fun e =>
  refuses ("contract D {} contract C { function f() public { " ++ e ++ " } }")

end Reverts

namespace World
open Solidity.ContractWorld

def Child : Contract := contract!{ uint v; constructor(bool f) payable { v = 7; if (f) { revert(); } } }
def Unpaid : Contract := contract!{ uint v; constructor() { v = 1; } }
def catalog : Bool → Contract | true => Child | false => Unpaid

def num (n : Nat) (h : PrimTy.uint.inRange n = true := by decide +kernel) : ContractWorld.Word := ⟨n, h⟩
def account (n : Nat) (h : PrimTy.uint.inRange n = true := by decide +kernel)
    (h' : (n : Int) < 2 ^ 160 := by decide +kernel) : ContractWorld.Address := ⟨⟨n, h⟩, h'⟩

/-- The creator, at address 1, holds 10. -/
def start : ContractWorld.World catalog :=
  .empty catalog fun a => if a = account 1 then num 10 else num 0

def good : Prog Child [] [] := sol[Child]{ constructor(false); }
def bad : Prog Child [] [] := sol[Child]{ constructor(true); }
def paying (v : ContractWorld.Word) : Context := { sender := account 1, mode := .ordinary v }

/-- `create` with a `catch`: the next world, and whether the creation failed. -/
def attempt (w : ContractWorld.World catalog) (a : ContractWorld.Address) (P : Prog Child [] [])
    (v : ContractWorld.Word) : TRes (ContractWorld.World catalog × Bool) :=
  w.tryCreate (.ok ()) true (fun _ => a) (fun _ => P) (fun _ => paying v)
    (fun next _ => .ok (next, false)) (fun before _ => .ok (before, true))

/-- The address holds a `Child` with `v`, and its balance. -/
def child (w : ContractWorld.World catalog) (a : ContractWorld.Address) : Option Int × Int :=
  (do let st ← w.storage? (⟨a⟩ : Handle true)
      let .prim v ← st.find (SRef.ofRoot "v" rfl)
      pure v.1, (w.balance a).1)

/-- Two creations with a failed one between them: two contracts, nothing at the third address,
and the payment of the failed one is with the creator. -/
theorem two_and_a_failure : (do
    let (w, e₁) ← attempt start (account 2) good (num 1)
    let (w, e₂) ← attempt w (account 3) bad (num 1)
    let (w, e₃) ← attempt w (account 4) good (num 2)
    pure ([e₁, e₂, e₃], [child w (account 2), child w (account 3), child w (account 4)],
      (w.accounts (account 3)).isNone, (w.balance (account 1)).1) : TRes _).toOption =
    some ([false, true, false], [(some 7, 1), (none, 0), (some 7, 2)], true, 7) := by decide +kernel

/-- Three creations at one given address. The first reverts and leaves the address free; the second
succeeds; the third fails, and the contract of the second stays. -/
theorem same_address : (do
    let (w, e₁) ← attempt start (account 2) bad (num 1)
    let (w, e₂) ← attempt w (account 2) good (num 1)
    let (w, e₃) ← attempt w (account 2) good (num 1)
    pure ([e₁, e₂, e₃], child w (account 2), (w.balance (account 1)).1) : TRes _).toOption =
    some ([true, false, true], (some 7, 1), 9) := by decide +kernel

/-- Value sent to a constructor that is not payable; without value the creation succeeds. -/
theorem unpaid :
    (start.create false (account 2) (sol[Unpaid]{ constructor(); }) (paying (num 1))).isOk = false ∧
    (start.create false (account 2) (sol[Unpaid]{ constructor(); }) (paying (num 0))).isOk = true := by
  decide +kernel

end World

/-- These programs are outside the compiled fragment: `constructor();` of `Value`, `Try`,
`Unfunded`, `Plain`, `Early`, `Twice` and `Unpaid`, `constructor(true);` of `Branch`, and the
creations `good` and `bad` of `World`. -/
theorem compiled_refused :
    (Evm.Compiler.compile 0 (Evm.Frag.init []) SelfCode.valueCtor).isNone = true ∧
    (Evm.Compiler.compile 0 (Evm.Frag.init []) SelfCode.tryCtor).isNone = true ∧
    (Evm.Compiler.compile 0 (Evm.Frag.init []) sol[SelfCode.Unfunded]{ constructor(); }).isNone = true ∧
    (Evm.Compiler.compile 0 (Evm.Frag.init []) sol[SelfCode.Plain]{ constructor(); }).isNone = true ∧
    (Evm.Compiler.compile 0 (Evm.Frag.init []) sol[Immutable.Early]{ constructor(); }).isNone = true ∧
    (Evm.Compiler.compile 0 (Evm.Frag.init []) sol[Immutable.Twice]{ constructor(); }).isNone = true ∧
    (Evm.Compiler.compile 0 (Evm.Frag.init []) sol[Immutable.Branch]{ constructor(true); }).isNone = true ∧
    (Evm.Compiler.compile 0 (Evm.Frag.init []) World.good).isNone = true ∧
    (Evm.Compiler.compile 0 (Evm.Frag.init []) World.bad).isNone = true ∧
    (Evm.Compiler.compile 0 (Evm.Frag.init []) sol[World.Unpaid]{ constructor(); }).isNone = true := by
  decide +kernel

open Lean Elab Command in
run_elab do
  for target in [``SelfCode.value_run, ``SelfCode.value_calculus, ``SelfCode.try_run,
      ``SelfCode.unfunded_run, ``SelfCode.plain_run,
      ``Transient.session_leaks, ``CheckOrder.no_data, ``CheckOrder.viaIR_agrees, ``Immutable.typed,
      ``World.two_and_a_failure, ``World.same_address, ``World.unpaid, ``compiled_refused] do
    let dependencies ← collectAxioms target
    unless dependencies.all (fun name =>
        [``propext, ``Classical.choice, ``Quot.sound].contains name) do
      throwError "unexpected logical dependencies for {target}: {dependencies}"

end Solidity.HuntCreation

import Solidity.Calculus.Closers
import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.Surface
import Solidity.Site.Playground.Sound

/-!
# Playground hunt: rows of `DirectRuntime.check` that solc's run contradicts

The runtime's verdicts are sound for the obligation it builds (`checkWithGoals_sound`,
`Solidity/Site/Playground/Sound.lean`); the open goal `Solidity.Goals.playground` speaks of that
obligation too. The defects below are in the step before it, from the request to the obligation,
or in what the row leaves unsaid.

The requests are the AST of solc 0.8.34 (the page's pin) without source positions, selectors and
identifiers the readers do not use, and with the `loopSpec` that `scripts/solc-ast.mjs` adds to
a loop. "EVM" below is solc's bytecode, legacy and via IR, run on
`@ethereumjs/evm` (Osaka) outside this file. `runtime[C]{ r, f }` is the formula that
`checkWithGoals r` itself captured for `f`; the kernel cannot run the `partial` readers, so what
`check` answers is a checked evaluation (`#guard_msgs`), and the theorems are about that formula.

## 1. A `constant` is an arbitrary storage word (`Constant`)

**Culprit.** `Solidity/Frontend/ExecutableAst/Shared/Translate.lean:729`: a `constant` becomes a
storage root, its initializer kept in `inits` (`:738`), which by the comment there no function's
obligation reads. The representation is deliberate; the wrong row is its consequence.
**Actual.** `uint constant X = 5;` with `return X;` under `ensures \result == 5` is shown wrong, at
the storage `X = 0`. **EVM.** Returns 5. **Fix.** Read a `constant` as its initializer, or assume
`X == initializer`. (An `immutable` takes the same path, but a constructor may set it, so this fix
is not one for it.)

## 2. Facts of every call are missing from the obligation (`Environment`)

Three true assertions of a function without a clause are shown wrong.

* `msg.value < 2^128`. The import assumes this chain fact in a payable function that reads the value
  (`Solidity/Frontend/Problems.lean:175`, `docs/semantic-gaps.md`); `Solidity/Tools/DirectRuntime.lean:18`
  passes `boundValue := false`, and so does `Solidity/Tools/PositionedTrace.lean:195`. **EVM.**
  Succeeds up to `2^128 - 1`; above it the assertion fails, but no account holds that much ether.
  **Fix.** Pass the bound as the import does.
* `msg.value <= address(this).balance`. The plain obligation (`Shared/Intrinsic.lean:48`, `:70`) does
  not credit the payment to the balance, as the specified one does. **EVM.** Succeeds. **Fix.** Book
  the payment.
* `a <= address(2^160 - 1)` for an `address a`, at an `a` that is no address. An `address` is read as
  a `uint` (known: `Solidity/Examples/RedTeam/Typing/AddressRange.lean`), and neither the runtime nor
  the import states its range. **EVM.** Succeeds; the argument `2^160` reverts in the decoder, before
  the body. **Fix.** Give an `address` parameter the range `0 .. 2^160 - 1`.

## 3. An unsatisfiable `requires` is shown as proved without a sign (`Vacuous`)

The verdict is true, as a partial claim; what is missing is the sign.
**Culprit.** `Solidity/Tools/DirectRuntime.lean:247` (`finishRow`): the row has no field for it, and
the runtime does not run the opt-in audit of `Solidity/Tools/Preconditions.lean`.
**Actual.** `requires false` with `ensures \result == 1` gives a `proved` row with an empty reason.
**EVM.** The function returns 0. **Fix.** Report a refuted precondition in the row's reason.

## 4. Edited AST input is accepted with another meaning (`Edited`)

soljson does not produce these inputs; `check` is stated for any request.
**Culprits.** `Solidity/Frontend/SolcJson/Contract.lean:21` (`docText`): a `documentation` that is
no object with a `text` reads as no documentation, so its clauses are lost. `Translate.lean:377`:
the identifier of a variable is its name; `referencedDeclaration` is not compared.
**Actual.** A wrong function becomes proved once its documentation is a plain string; a reference
redirected from `a` to `b` leaves the row that of `a`. **Fix.** Refuse both.

## Points without a defect

* Retry (`Loops`): wrong invariant, nested loops, `break`, `continue`, `return`. The retry proves a
  function whose loop invariant is false; its claim about the run is true.
* Counterexample (`Rows`): the state and argument shown violate the clause when run.
* Names and rows (`Rows`): two overloads keep their own clauses; an empty body without a clause is
  proved, as it should be; a constructor, a modifier, a narrow parameter, `receive` and `skip` each
  have a row that is not a verdict.
-/

namespace Solidity.HuntPlaygroundVerdicts

open Lean Solidity.Frontend Solidity.Tools.DirectRuntime Solidity.Site.PlaygroundDraft
open Solidity.Frontend.ExecutableAst.Shared Solidity.Site.Playground.SoundProof

/-- Per row: the function, its status and tag, and whether a retry capture answers it. -/
def report (request : Except String Json) : Except String (List String) := do
  let (rows, goals) ← checkWithGoals (← request)
  return (rowsOf rows).map fun row =>
    let text (key : String) := (row.getObjValAs? String key).toOption.getD "?"
    let id := (row.getObjValAs? Int "sourceId").toOption
    let retried := goals.any fun g => g.retry && some g.sourceId == id
    s!"{text "function"}: {text "status"} [{text "tag"}]{if retried then " retry" else ""}"

/-- What the row of the refuted function `name` shows: the environment, then the state before. -/
def shown (request : Except String Json) (name : String) : Except String (List String) := do
  let (rows, _) ← checkWithGoals (← request)
  let some row := (rowsOf rows).find? fun row => (row.getObjValAs? String "function").toOption ==
      some name && (row.getObjValAs? String "status").toOption == some "refuted"
    | throw s!"no refuted row for {name}"
  return (← (← row.getObjVal? "counterexample").getObjValAs? (List String) "lines").take 2

/-- The first goal the runtime itself captured for the function `name`. -/
def captured (request : Except String Json) (name : String) : Except String RequestGoalCapture := do
  let (_, goals) ← checkWithGoals (← request)
  match goals.find? (·.functionName == name) with
  | some g => return g
  | none => throw s!"no goal for {name}"

/-- `runtime[C]{ request, name }`: the formula `checkWithGoals` captured, over the contract `C`. -/
syntax "runtime[" term "]{ " term ", " term " }" : term

elab_rules : term
  | `(runtime[ $c ]{ $request, $name }) =>
    elabAgainst c fun q => `((captured $request $name).map fun g => Fml.quote $q g.formula)

/-- `φ` under a premise of `callPre` the runtime leaves off: for a formula over one parameter the
range of an `address`, which the import leaves off too; otherwise the bound `msg.value < 2^128`. -/
def restrict {C : Contract} : Fml C [] → Fml C []
  | .all x .uint body => .all x .uint
      (.imp (Problem.callPre C [(x, .val .uint)] false [(x, 0, 2 ^ 160 - 1)]) body)
  | φ => .imp (Problem.callPre C [] false [] true) φ

/-- `runtime[C]`, restricted by `restrict`. -/
syntax "runtimeRestricted[" term "]{ " term ", " term " }" : term

elab_rules : term
  | `(runtimeRestricted[ $c ]{ $request, $name }) =>
    elabAgainst c fun q =>
      `((captured $request $name).map fun g => Fml.quote $q (restrict g.formula))

namespace Constant

/-- `contract K { uint constant X = 5; … }`: `named` returns `X`, `literal` returns `5`, both under
`ensures \result == 5`. -/
def request : Except String Json := Json.parse r#"{"contract":{"contractKind":"contract","id":23,"name":"K","nodeType":"ContractDefinition","nodes":[{"id":4,"mutability":"constant","name":"X","nodeType":"VariableDeclaration","storageLocation":"default","typeDescriptions":{"typeString":"uint256"},"typeName":{"name":"uint","nodeType":"ElementaryTypeName","typeDescriptions":{"typeString":"uint256"}},"value":{"kind":"number","nodeType":"Literal","typeDescriptions":{"typeString":"int_const 5"},"value":"5"},"visibility":"internal"},{"body":{"nodeType":"Block","statements":[{"expression":{"name":"X","nodeType":"Identifier","referencedDeclaration":4,"typeDescriptions":{"typeString":"uint256"}},"nodeType":"Return"}]},"documentation":{"nodeType":"StructuredDocumentation","text":"@custom:key ensures \\result == 5"},"id":13,"kind":"function","name":"named","nodeType":"FunctionDefinition","parameters":{"nodeType":"ParameterList","parameters":[]},"returnParameters":{"nodeType":"ParameterList","parameters":[{"id":8,"mutability":"mutable","name":"r","nodeType":"VariableDeclaration","storageLocation":"default","typeDescriptions":{"typeString":"uint256"},"typeName":{"name":"uint","nodeType":"ElementaryTypeName","typeDescriptions":{"typeString":"uint256"}},"visibility":"internal"}]},"stateMutability":"pure","visibility":"public"},{"body":{"nodeType":"Block","statements":[{"expression":{"kind":"number","nodeType":"Literal","typeDescriptions":{"typeString":"int_const 5"},"value":"5"},"nodeType":"Return"}]},"documentation":{"nodeType":"StructuredDocumentation","text":"@custom:key ensures \\result == 5"},"id":22,"kind":"function","name":"literal","nodeType":"FunctionDefinition","parameters":{"nodeType":"ParameterList","parameters":[]},"returnParameters":{"nodeType":"ParameterList","parameters":[{"id":17,"mutability":"mutable","name":"r","nodeType":"VariableDeclaration","storageLocation":"default","typeDescriptions":{"typeString":"uint256"},"typeName":{"name":"uint","nodeType":"ElementaryTypeName","typeDescriptions":{"typeString":"uint256"}},"visibility":"internal"}]},"stateMutability":"pure","visibility":"public"}]}}"#

/-- info: Except.ok ["named: refuted [specified]", "literal: proved [specified]"] -/
#guard_msgs in #eval report request

/-- info: Except.ok ["msg.sender = 1, msg.value = 0", "before: X = 0"] -/
#guard_msgs in #eval shown request "named"

def C : Contract := { vars := [("X", .prim .uint)], inits := [("X", .num 5)] }

/- The decoder keeps the initializer: `C` has the variables and the initializers it read. -/
#guard match captured request "named" with
  | .ok g => g.contract.vars == C.vars && reprStr g.contract.inits == reprStr C.inits
  | .error _ => false

def named : Fml C [] := runtime[C]{ request, "named" }
def literal : Fml C [] := runtime[C]{ request, "literal" }

local instance : InContract := ⟨C⟩

/-- Actual: the obligation is false, at `X = 0`. -/
theorem named_wrong : ¬ Holds named :=
  not_holds_of_not_valid (by decide +kernel)
    (Fml.not_valid_of_eval3Peel (dom := Tools.poolDom []) [] (State.init C) (by decide +kernel))

/-- Expected: it holds wherever `X` has its declared value. -/
theorem named_declared : Fml.Valid (.imp dl!{ X == 5 } named) := by
  unfold named
  sol_symex
  sol_close

/-- Control: the same clause of `return 5;`. -/
theorem literal_right : Fml.Valid literal := by
  unfold literal
  sol_symex
  sol_close

end Constant

namespace Environment

/-- `balance`: `assert(msg.value <= address(this).balance);`, `supply`:
`assert(msg.value < 2^128);`, both `payable`; `param(address a)`:
`assert(a <= address(2^160 - 1));`; `control`: `uint v = msg.value; assert(v == msg.value);`. -/
def request : Except String Json := Json.parse r#"
  {"contract":{"contractKind":"contract","id":81,"name":"E","nodeType":"ContractDefinition",
  "nodes":[
  {"body":{"nodeType":"Block",
  "statements":[{"expression":{"arguments":[{"commonType":{"typeString":"uint256"},
  "leftExpression":{"expression":{"name":"msg","nodeType":"Identifier",
  "referencedDeclaration":-15,"typeDescriptions":{"typeString":"msg",
  "typeIdentifier":"t_magic_message"}},"memberName":"value","nodeType":"MemberAccess",
  "typeDescriptions":{"typeString":"uint256"}},"nodeType":"BinaryOperation","operator":"<=",
  "rightExpression":{"expression":{"arguments":[{"name":"this","nodeType":"Identifier",
  "referencedDeclaration":-28,"typeDescriptions":{"typeString":"contract E"}}],
  "expression":{"nodeType":"ElementaryTypeNameExpression",
  "typeDescriptions":{"typeString":"type(address)"},"typeName":{"name":"address",
  "nodeType":"ElementaryTypeName"}},"kind":"typeConversion","nodeType":"FunctionCall",
  "typeDescriptions":{"typeString":"address"}},"memberName":"balance","nodeType":"MemberAccess",
  "typeDescriptions":{"typeString":"uint256"}},"typeDescriptions":{"typeString":"bool"}}],
  "expression":{"name":"assert","nodeType":"Identifier","referencedDeclaration":-3,
  "typeDescriptions":{"typeString":"function (bool) pure"}},"kind":"functionCall",
  "nodeType":"FunctionCall","typeDescriptions":{"typeString":"tuple()"}},
  "nodeType":"ExpressionStatement"}]},"id":38,"kind":"function","name":"balance",
  "nodeType":"FunctionDefinition","parameters":{"nodeType":"ParameterList","parameters":[]},
  "returnParameters":{"nodeType":"ParameterList","parameters":[]},"stateMutability":"payable",
  "visibility":"public"},
  {"body":{"nodeType":"Block",
  "statements":[{"expression":{"arguments":[{"commonType":{"typeString":"uint256"},
  "leftExpression":{"expression":{"name":"msg","nodeType":"Identifier",
  "referencedDeclaration":-15,"typeDescriptions":{"typeString":"msg",
  "typeIdentifier":"t_magic_message"}},"memberName":"value","nodeType":"MemberAccess",
  "typeDescriptions":{"typeString":"uint256"}},"nodeType":"BinaryOperation","operator":"<",
  "rightExpression":{"kind":"number","nodeType":"Literal",
  "typeDescriptions":{"typeString":"int_const 3402...(31 digits omitted)...1456"},
  "value":"340282366920938463463374607431768211456"},"typeDescriptions":{"typeString":"bool"}}],
  "expression":{"name":"assert","nodeType":"Identifier","referencedDeclaration":-3,
  "typeDescriptions":{"typeString":"function (bool) pure"}},"kind":"functionCall",
  "nodeType":"FunctionCall","typeDescriptions":{"typeString":"tuple()"}},
  "nodeType":"ExpressionStatement"}]},"id":49,"kind":"function","name":"supply",
  "nodeType":"FunctionDefinition","parameters":{"nodeType":"ParameterList","parameters":[]},
  "returnParameters":{"nodeType":"ParameterList","parameters":[]},"stateMutability":"payable",
  "visibility":"public"},
  {"body":{"nodeType":"Block",
  "statements":[{"expression":{"arguments":[{"commonType":{"typeString":"address"},
  "leftExpression":{"name":"a","nodeType":"Identifier","referencedDeclaration":51,
  "typeDescriptions":{"typeString":"address"}},"nodeType":"BinaryOperation","operator":"<=",
  "rightExpression":{"arguments":[{"kind":"number","nodeType":"Literal",
  "typeDescriptions":{"typeString":"int_const 1461...(41 digits omitted)...2975"},
  "value":"1461501637330902918203684832716283019655932542975"}],
  "expression":{"nodeType":"ElementaryTypeNameExpression",
  "typeDescriptions":{"typeString":"type(address)"},"typeName":{"name":"address",
  "nodeType":"ElementaryTypeName"}},"kind":"typeConversion","nodeType":"FunctionCall",
  "typeDescriptions":{"typeString":"address"}},"typeDescriptions":{"typeString":"bool"}}],
  "expression":{"name":"assert","nodeType":"Identifier","referencedDeclaration":-3,
  "typeDescriptions":{"typeString":"function (bool) pure"}},"kind":"functionCall",
  "nodeType":"FunctionCall","typeDescriptions":{"typeString":"tuple()"}},
  "nodeType":"ExpressionStatement"}]},"id":64,"kind":"function","name":"param",
  "nodeType":"FunctionDefinition","parameters":{"nodeType":"ParameterList","parameters":[{"id":51,
  "mutability":"mutable","name":"a","nodeType":"VariableDeclaration","storageLocation":"default",
  "typeDescriptions":{"typeString":"address"},"typeName":{"name":"address",
  "nodeType":"ElementaryTypeName","stateMutability":"nonpayable",
  "typeDescriptions":{"typeString":"address"}},"visibility":"internal"}]},
  "returnParameters":{"nodeType":"ParameterList","parameters":[]},"stateMutability":"pure",
  "visibility":"public"},
  {"body":{"nodeType":"Block","statements":[{"declarations":[{"id":68,"mutability":"mutable",
  "name":"v","nodeType":"VariableDeclaration","storageLocation":"default",
  "typeDescriptions":{"typeString":"uint256"},"typeName":{"name":"uint",
  "nodeType":"ElementaryTypeName","typeDescriptions":{"typeString":"uint256"}},
  "visibility":"internal"}],"initialValue":{"expression":{"name":"msg","nodeType":"Identifier",
  "referencedDeclaration":-15,"typeDescriptions":{"typeString":"msg",
  "typeIdentifier":"t_magic_message"}},"memberName":"value","nodeType":"MemberAccess",
  "typeDescriptions":{"typeString":"uint256"}},"nodeType":"VariableDeclarationStatement"},
  {"expression":{"arguments":[{"commonType":{"typeString":"uint256"},"leftExpression":{"name":"v",
  "nodeType":"Identifier","referencedDeclaration":68,"typeDescriptions":{"typeString":"uint256"}},
  "nodeType":"BinaryOperation","operator":"==","rightExpression":{"expression":{"name":"msg",
  "nodeType":"Identifier","referencedDeclaration":-15,"typeDescriptions":{"typeString":"msg",
  "typeIdentifier":"t_magic_message"}},"memberName":"value","nodeType":"MemberAccess",
  "typeDescriptions":{"typeString":"uint256"}},"typeDescriptions":{"typeString":"bool"}}],
  "expression":{"name":"assert","nodeType":"Identifier","referencedDeclaration":-3,
  "typeDescriptions":{"typeString":"function (bool) pure"}},"kind":"functionCall",
  "nodeType":"FunctionCall","typeDescriptions":{"typeString":"tuple()"}},
  "nodeType":"ExpressionStatement"}]},"id":80,"kind":"function","name":"control",
  "nodeType":"FunctionDefinition","parameters":{"nodeType":"ParameterList","parameters":[]},
  "returnParameters":{"nodeType":"ParameterList","parameters":[]},"stateMutability":"payable",
  "visibility":"public"}
  ]}}"#

/-- info: Except.ok ["balance: refuted [diamond]", "supply: refuted [diamond]", "param: refuted [diamond]",
 "control: proved [diamond]"] -/
#guard_msgs in #eval report request

def C : Contract := { vars := [] }
def balance : Fml C [] := runtime[C]{ request, "balance" }
def supply : Fml C [] := runtime[C]{ request, "supply" }
def param : Fml C [] := runtime[C]{ request, "param" }
def control : Fml C [] := runtime[C]{ request, "control" }

local instance : InContract := ⟨C⟩

/-- A call that sends `2^255` wei to a contract whose balance stays 0. -/
def rich : State C [] := { State.init C with tx := { msgValue := ⟨2 ^ 255, by decide +kernel⟩ } }

theorem balance_wrong : ¬ Holds balance :=
  not_holds_of_not_valid (by decide +kernel)
    (Fml.not_valid_of_eval3Peel (dom := Tools.poolDom []) [] rich (by decide +kernel))

theorem supply_wrong : ¬ Holds supply :=
  not_holds_of_not_valid (by decide +kernel)
    (Fml.not_valid_of_eval3Peel (dom := Tools.poolDom []) [] rich (by decide +kernel))

/-- Actual: refuted at an argument that is no address. -/
theorem param_wrong : ¬ Holds param :=
  not_holds_of_not_valid (by decide +kernel)
    (Fml.not_valid_of_eval3Peel (dom := Tools.poolDom [])
      [(.user "a", .uint ⟨2 ^ 160, by decide +kernel⟩)] (State.init C) (by decide +kernel))

/-- The obligation follows from its assertion. -/
theorem balance_asserts :
    Fml.Valid (.imp dl!{ msg.value <= address(this).balance } balance) := by
  unfold balance
  sol_symex
  sol_close

/-- Expected: true in every state whose balance is some earlier one with the payment credited. -/
theorem balance_credited (σ : State C []) (before : Nat)
    (credited : σ.selfBalance.1 = before + σ.tx.msgValue.1) : holds σ balance :=
  balance_asserts σ (by
    have h : σ.tx.msgValue.1 ≤ σ.selfBalance.1 := by omega
    show _ = _
    exact congrArg some (decide_eq_true h))

def supplyBounded : Fml C [] := runtimeRestricted[C]{ request, "supply" }
def paramInRange : Fml C [] := runtimeRestricted[C]{ request, "param" }

set_option maxRecDepth 4096 in
theorem restricted : supplyBounded = restrict supply ∧ paramInRange = restrict param :=
  ⟨rfl, rfl⟩

/-- Expected: true under `callPre`'s own bound of `msg.value`. -/
theorem supply_bounded : Fml.Valid (restrict supply) := by
  rw [← restricted.1]
  unfold supplyBounded
  sol_symex
  sol_close

/-- Expected: true of every argument the ABI decoder accepts. -/
theorem param_in_range : Fml.Valid (restrict param) := by
  rw [← restricted.2]
  unfold paramInRange
  sol_symex
  sol_close

theorem control_right : Fml.Valid control := by
  unfold control
  sol_symex
  sol_close

end Environment

namespace Vacuous

/-- `vacuous`: `requires false; ensures \result == 1`; `control`: the same without the `requires`.
Both `return x;`. -/
def request : Except String Json := Json.parse r#"{"contract":{"contractKind":"contract","id":102,"name":"V","nodeType":"ContractDefinition","nodes":[{"id":83,"mutability":"mutable","name":"x","nodeType":"VariableDeclaration","storageLocation":"default","typeDescriptions":{"typeString":"uint256"},"typeName":{"name":"uint","nodeType":"ElementaryTypeName","typeDescriptions":{"typeString":"uint256"}},"visibility":"internal"},{"body":{"nodeType":"Block","statements":[{"expression":{"name":"x","nodeType":"Identifier","referencedDeclaration":83,"typeDescriptions":{"typeString":"uint256"}},"nodeType":"Return"}]},"documentation":{"nodeType":"StructuredDocumentation","text":"@custom:key requires false\n @custom:key ensures \\result == 1"},"id":92,"kind":"function","name":"vacuous","nodeType":"FunctionDefinition","parameters":{"nodeType":"ParameterList","parameters":[]},"returnParameters":{"nodeType":"ParameterList","parameters":[{"id":87,"mutability":"mutable","name":"r","nodeType":"VariableDeclaration","storageLocation":"default","typeDescriptions":{"typeString":"uint256"},"typeName":{"name":"uint","nodeType":"ElementaryTypeName","typeDescriptions":{"typeString":"uint256"}},"visibility":"internal"}]},"stateMutability":"view","visibility":"public"},{"body":{"nodeType":"Block","statements":[{"expression":{"name":"x","nodeType":"Identifier","referencedDeclaration":83,"typeDescriptions":{"typeString":"uint256"}},"nodeType":"Return"}]},"documentation":{"nodeType":"StructuredDocumentation","text":"@custom:key ensures \\result == 1"},"id":101,"kind":"function","name":"control","nodeType":"FunctionDefinition","parameters":{"nodeType":"ParameterList","parameters":[]},"returnParameters":{"nodeType":"ParameterList","parameters":[{"id":96,"mutability":"mutable","name":"r","nodeType":"VariableDeclaration","storageLocation":"default","typeDescriptions":{"typeString":"uint256"},"typeName":{"name":"uint","nodeType":"ElementaryTypeName","typeDescriptions":{"typeString":"uint256"}},"visibility":"internal"}]},"stateMutability":"view","visibility":"public"}]}}"#

/-- info: Except.ok ["vacuous: proved [specified]", "control: refuted [specified]"] -/
#guard_msgs in #eval report request

/-- The whole row of `vacuous`. -/
def row : Except String (Option String) := do
  return (rowsOf (← Solidity.Tools.DirectRuntime.check (← request))).head?.map Json.compress

/--
info: Except.ok (some "{\"function\":\"vacuous\",\"reading\":\"solc\",\"reason\":\"\",\"sourceId\":92,\"status\":\"proved\",\"tag\":\"specified\",\"verification\":\"direct\"}")
-/
#guard_msgs in #eval row

def C : Contract := { vars := [("x", .prim .uint)] }
def vacuous : Fml C [] := runtime[C]{ request, "vacuous" }
def control : Fml C [] := runtime[C]{ request, "control" }

/-- No entry state meets the premise, so the obligation says nothing of a run. -/
theorem no_entry : match vacuous with
    | .imp pre _ => ∀ σ : State C [], ¬ holds σ pre
    | _ => False := by
  intro σ h
  simp [holds] at h

theorem vacuous_holds : Holds vacuous :=
  holds_of_valid rfl (by decide +kernel) fun σ h => (no_entry σ h).elim

/-- Control: without `requires false` the clause is false. -/
theorem control_wrong : ¬ Holds control :=
  not_holds_of_not_valid (by decide +kernel)
    (Fml.not_valid_of_eval3Peel (dom := Tools.poolDom []) [] (State.init C) (by decide +kernel))

end Vacuous

namespace Edited

/-- `f(uint a, uint b)`: `return a;` under `ensures \result == b`, wrong. -/
def text : String := r#"{"contract":{"contractKind":"contract","id":116,"name":"A","nodeType":"ContractDefinition","nodes":[{"body":{"nodeType":"Block","statements":[{"expression":{"name":"a","nodeType":"Identifier","referencedDeclaration":105,"typeDescriptions":{"typeString":"uint256"}},"nodeType":"Return"}]},"documentation":{"nodeType":"StructuredDocumentation","text":"@custom:key ensures \\result == b"},"id":115,"kind":"function","name":"f","nodeType":"FunctionDefinition","parameters":{"nodeType":"ParameterList","parameters":[{"id":105,"mutability":"mutable","name":"a","nodeType":"VariableDeclaration","storageLocation":"default","typeDescriptions":{"typeString":"uint256"},"typeName":{"name":"uint","nodeType":"ElementaryTypeName","typeDescriptions":{"typeString":"uint256"}},"visibility":"internal"},{"id":107,"mutability":"mutable","name":"b","nodeType":"VariableDeclaration","storageLocation":"default","typeDescriptions":{"typeString":"uint256"},"typeName":{"name":"uint","nodeType":"ElementaryTypeName","typeDescriptions":{"typeString":"uint256"}},"visibility":"internal"}]},"returnParameters":{"nodeType":"ParameterList","parameters":[{"id":110,"mutability":"mutable","name":"r","nodeType":"VariableDeclaration","storageLocation":"default","typeDescriptions":{"typeString":"uint256"},"typeName":{"name":"uint","nodeType":"ElementaryTypeName","typeDescriptions":{"typeString":"uint256"}},"visibility":"internal"}]},"stateMutability":"pure","visibility":"public"}]}}"#

/-- `j` with the value at `path` (the member names and array places down to it) replaced by its
image under `f`; an error where the path is missing. -/
def edit (f : Json → Except String Json) : List (String ⊕ Nat) → Json → Except String Json
  | [], j => f j
  | .inl key :: path, j => return j.setObjVal! key (← edit f path (← j.getObjVal? key))
  | .inr i :: path, j => do
    let new ← edit f path (← j.getArrVal? i)
    return .arr ((← j.getArr?).modify i fun _ => new)

/-- `text` with the member of `f`'s node at `path` changed by `change`. -/
def edited (path : List (String ⊕ Nat)) (change : Json → Except String Json) : Except String Json := do
  edit change ([.inl "contract", .inl "nodes", .inr 0] ++ path) (← Json.parse text)

/-- The clause as a plain string. -/
def plain : Except String Json := edited [.inl "documentation"] (·.getObjVal? "text")

/-- info: Except.ok ["f: refuted [specified]"] -/
#guard_msgs in #eval report (Json.parse text)

/-- info: Except.ok ["f: proved [diamond]"] -/
#guard_msgs in #eval report plain

/-- Every plain-string documentation reads as none. -/
theorem plain_lost (n : Json) (s : String) (h : J.opt n "documentation" = some (.str s)) :
    docText n = "" := by
  simp only [docText, h]
  rfl

/-- Control: the same text in solc's node is read. -/
theorem node_read (n d : Json) (s : String) (h : J.opt n "documentation" = some d)
    (ht : J.str? d "text" = some s) : docText n = s := by
  simp [docText, h, ht]

/-- A `uint256` identifier that is no compile-time constant is its name, whatever declaration `j`
refers to. -/
theorem reference_ignored (read : Json → Except String RawExpr) (j type : Json) (name : String)
    (hk : node j = .ok "Identifier") (hn : str j "name" = .ok name)
    (ht : j.getObjVal? "typeDescriptions" = .ok type)
    (hs : type.getObjValAs? String "typeString" = .ok "uint256") (hc : constTy j = false) :
    expressionStep read j = .ok (.name name) := by
  unfold expressionStep
  rw [hk, ht]
  simp only [Except.toOption, Option.bind_some, hs, hc, hn]
  rfl

/-- `return a;` with its reference redirected to `b`: the row is still that of `a`. -/
def redirected : Except String Json := edited
  [.inl "body", .inl "statements", .inr 0, .inl "expression", .inl "referencedDeclaration"]
  fun id => if id == (105 : Nat) then .ok (107 : Nat) else .error "not a reference to `a`"

/-- info: Except.ok ["f: refuted [specified]"] -/
#guard_msgs in #eval report redirected

end Edited

/-! ## Points without a defect -/

namespace Loops

/-- Annotated loops: `wrongInvariant` and `wrongResult` run `while (i < 3) i++` under the false
`invariant i == 7`; `nested` breaks and continues in the inner of two loops; `returned` leaves
one by `return` before `assert(false)`. The EVM confirms each claim but those of `wrongResult`,
`nestedWrong` and `returnedWrong`. -/
def request : Except String Json := Json.parse r#"
  {"contract":{"contractKind":"contract","id":311,"name":"Loops","nodeType":"ContractDefinition",
  "nodes":[
  {"body":{"nodeType":"Block","statements":[{"declarations":[{"id":120,"mutability":"mutable",
  "name":"i","nodeType":"VariableDeclaration","storageLocation":"default",
  "typeDescriptions":{"typeString":"uint256"},"typeName":{"name":"uint",
  "nodeType":"ElementaryTypeName","typeDescriptions":{"typeString":"uint256"}},
  "visibility":"internal"}],"initialValue":{"kind":"number","nodeType":"Literal",
  "typeDescriptions":{"typeString":"int_const 0"},"value":"0"},
  "nodeType":"VariableDeclarationStatement"},{"body":{"nodeType":"Block",
  "statements":[{"expression":{"nodeType":"UnaryOperation","operator":"++","prefix":false,
  "subExpression":{"name":"i","nodeType":"Identifier","referencedDeclaration":120,
  "typeDescriptions":{"typeString":"uint256"}},"typeDescriptions":{"typeString":"uint256"}},
  "nodeType":"ExpressionStatement"}]},"condition":{"commonType":{"typeString":"uint256"},
  "leftExpression":{"name":"i","nodeType":"Identifier","referencedDeclaration":120,
  "typeDescriptions":{"typeString":"uint256"}},"nodeType":"BinaryOperation","operator":"<",
  "rightExpression":{"kind":"number","nodeType":"Literal",
  "typeDescriptions":{"typeString":"int_const 3"},"value":"3"},
  "typeDescriptions":{"typeString":"bool"}},"nodeType":"WhileStatement",
  "loopSpec":["invariant i == 7","decreases 3 - i"]},
  {"expression":{"arguments":[{"commonType":{"typeString":"uint256"},"leftExpression":{"name":"i",
  "nodeType":"Identifier","referencedDeclaration":120,
  "typeDescriptions":{"typeString":"uint256"}},"nodeType":"BinaryOperation","operator":"==",
  "rightExpression":{"kind":"number","nodeType":"Literal",
  "typeDescriptions":{"typeString":"int_const 3"},"value":"3"},
  "typeDescriptions":{"typeString":"bool"}}],"expression":{"name":"assert",
  "nodeType":"Identifier","referencedDeclaration":-3,
  "typeDescriptions":{"typeString":"function (bool) pure"}},"kind":"functionCall",
  "nodeType":"FunctionCall","typeDescriptions":{"typeString":"tuple()"}},
  "nodeType":"ExpressionStatement"}]},"id":138,"kind":"function","name":"wrongInvariant",
  "nodeType":"FunctionDefinition","parameters":{"nodeType":"ParameterList","parameters":[]},
  "returnParameters":{"nodeType":"ParameterList","parameters":[]},"stateMutability":"pure",
  "visibility":"public"},
  {"body":{"nodeType":"Block","statements":[{"declarations":[{"id":142,"mutability":"mutable",
  "name":"i","nodeType":"VariableDeclaration","storageLocation":"default",
  "typeDescriptions":{"typeString":"uint256"},"typeName":{"name":"uint",
  "nodeType":"ElementaryTypeName","typeDescriptions":{"typeString":"uint256"}},
  "visibility":"internal"}],"initialValue":{"kind":"number","nodeType":"Literal",
  "typeDescriptions":{"typeString":"int_const 0"},"value":"0"},
  "nodeType":"VariableDeclarationStatement"},{"body":{"nodeType":"Block",
  "statements":[{"expression":{"nodeType":"UnaryOperation","operator":"++","prefix":false,
  "subExpression":{"name":"i","nodeType":"Identifier","referencedDeclaration":142,
  "typeDescriptions":{"typeString":"uint256"}},"typeDescriptions":{"typeString":"uint256"}},
  "nodeType":"ExpressionStatement"}]},"condition":{"commonType":{"typeString":"uint256"},
  "leftExpression":{"name":"i","nodeType":"Identifier","referencedDeclaration":142,
  "typeDescriptions":{"typeString":"uint256"}},"nodeType":"BinaryOperation","operator":"<",
  "rightExpression":{"kind":"number","nodeType":"Literal",
  "typeDescriptions":{"typeString":"int_const 3"},"value":"3"},
  "typeDescriptions":{"typeString":"bool"}},"nodeType":"WhileStatement",
  "loopSpec":["invariant i == 7","decreases 3 - i"]},
  {"expression":{"arguments":[{"commonType":{"typeString":"uint256"},"leftExpression":{"name":"i",
  "nodeType":"Identifier","referencedDeclaration":142,
  "typeDescriptions":{"typeString":"uint256"}},"nodeType":"BinaryOperation","operator":"==",
  "rightExpression":{"kind":"number","nodeType":"Literal",
  "typeDescriptions":{"typeString":"int_const 7"},"value":"7"},
  "typeDescriptions":{"typeString":"bool"}}],"expression":{"name":"assert",
  "nodeType":"Identifier","referencedDeclaration":-3,
  "typeDescriptions":{"typeString":"function (bool) pure"}},"kind":"functionCall",
  "nodeType":"FunctionCall","typeDescriptions":{"typeString":"tuple()"}},
  "nodeType":"ExpressionStatement"}]},"id":160,"kind":"function","name":"wrongResult",
  "nodeType":"FunctionDefinition","parameters":{"nodeType":"ParameterList","parameters":[]},
  "returnParameters":{"nodeType":"ParameterList","parameters":[]},"stateMutability":"pure",
  "visibility":"public"},
  {"body":{"nodeType":"Block","statements":[{"declarations":[{"id":164,"mutability":"mutable",
  "name":"c","nodeType":"VariableDeclaration","storageLocation":"default",
  "typeDescriptions":{"typeString":"uint256"},"typeName":{"name":"uint",
  "nodeType":"ElementaryTypeName","typeDescriptions":{"typeString":"uint256"}},
  "visibility":"internal"}],"initialValue":{"kind":"number","nodeType":"Literal",
  "typeDescriptions":{"typeString":"int_const 0"},"value":"0"},
  "nodeType":"VariableDeclarationStatement"},{"body":{"nodeType":"Block",
  "statements":[{"body":{"nodeType":"Block",
  "statements":[{"condition":{"commonType":{"typeString":"uint256"},"leftExpression":{"name":"j",
  "nodeType":"Identifier","referencedDeclaration":178,
  "typeDescriptions":{"typeString":"uint256"}},"nodeType":"BinaryOperation","operator":"==",
  "rightExpression":{"kind":"number","nodeType":"Literal",
  "typeDescriptions":{"typeString":"int_const 0"},"value":"0"},
  "typeDescriptions":{"typeString":"bool"}},"nodeType":"IfStatement",
  "trueBody":{"nodeType":"Continue"}},{"expression":{"nodeType":"UnaryOperation","operator":"++",
  "prefix":false,"subExpression":{"name":"c","nodeType":"Identifier","referencedDeclaration":164,
  "typeDescriptions":{"typeString":"uint256"}},"typeDescriptions":{"typeString":"uint256"}},
  "nodeType":"ExpressionStatement"},{"nodeType":"Break"}]},
  "condition":{"commonType":{"typeString":"uint256"},"leftExpression":{"name":"j",
  "nodeType":"Identifier","referencedDeclaration":178,
  "typeDescriptions":{"typeString":"uint256"}},"nodeType":"BinaryOperation","operator":"<",
  "rightExpression":{"kind":"number","nodeType":"Literal",
  "typeDescriptions":{"typeString":"int_const 3"},"value":"3"},
  "typeDescriptions":{"typeString":"bool"}},"initializationExpression":{"declarations":[{"id":178,
  "mutability":"mutable","name":"j","nodeType":"VariableDeclaration","storageLocation":"default",
  "typeDescriptions":{"typeString":"uint256"},"typeName":{"name":"uint",
  "nodeType":"ElementaryTypeName","typeDescriptions":{"typeString":"uint256"}},
  "visibility":"internal"}],"initialValue":{"kind":"number","nodeType":"Literal",
  "typeDescriptions":{"typeString":"int_const 0"},"value":"0"},
  "nodeType":"VariableDeclarationStatement"},"isSimpleCounterLoop":true,
  "loopExpression":{"expression":{"nodeType":"UnaryOperation","operator":"++","prefix":false,
  "subExpression":{"name":"j","nodeType":"Identifier","referencedDeclaration":178,
  "typeDescriptions":{"typeString":"uint256"}},"typeDescriptions":{"typeString":"uint256"}},
  "nodeType":"ExpressionStatement"},"nodeType":"ForStatement","loopSpec":["invariant j <= 3",
  "decreases 3 - j"]}]},"condition":{"commonType":{"typeString":"uint256"},
  "leftExpression":{"name":"i","nodeType":"Identifier","referencedDeclaration":168,
  "typeDescriptions":{"typeString":"uint256"}},"nodeType":"BinaryOperation","operator":"<",
  "rightExpression":{"kind":"number","nodeType":"Literal",
  "typeDescriptions":{"typeString":"int_const 2"},"value":"2"},
  "typeDescriptions":{"typeString":"bool"}},"initializationExpression":{"declarations":[{"id":168,
  "mutability":"mutable","name":"i","nodeType":"VariableDeclaration","storageLocation":"default",
  "typeDescriptions":{"typeString":"uint256"},"typeName":{"name":"uint",
  "nodeType":"ElementaryTypeName","typeDescriptions":{"typeString":"uint256"}},
  "visibility":"internal"}],"initialValue":{"kind":"number","nodeType":"Literal",
  "typeDescriptions":{"typeString":"int_const 0"},"value":"0"},
  "nodeType":"VariableDeclarationStatement"},"isSimpleCounterLoop":true,
  "loopExpression":{"expression":{"nodeType":"UnaryOperation","operator":"++","prefix":false,
  "subExpression":{"name":"i","nodeType":"Identifier","referencedDeclaration":168,
  "typeDescriptions":{"typeString":"uint256"}},"typeDescriptions":{"typeString":"uint256"}},
  "nodeType":"ExpressionStatement"},"nodeType":"ForStatement","loopSpec":["invariant i <= 2",
  "decreases 2 - i"]},{"expression":{"arguments":[{"commonType":{"typeString":"uint256"},
  "leftExpression":{"name":"c","nodeType":"Identifier","referencedDeclaration":164,
  "typeDescriptions":{"typeString":"uint256"}},"nodeType":"BinaryOperation","operator":"==",
  "rightExpression":{"kind":"number","nodeType":"Literal",
  "typeDescriptions":{"typeString":"int_const 2"},"value":"2"},
  "typeDescriptions":{"typeString":"bool"}}],"expression":{"name":"assert",
  "nodeType":"Identifier","referencedDeclaration":-3,
  "typeDescriptions":{"typeString":"function (bool) pure"}},"kind":"functionCall",
  "nodeType":"FunctionCall","typeDescriptions":{"typeString":"tuple()"}},
  "nodeType":"ExpressionStatement"}]},"id":207,"kind":"function","name":"nested",
  "nodeType":"FunctionDefinition","parameters":{"nodeType":"ParameterList","parameters":[]},
  "returnParameters":{"nodeType":"ParameterList","parameters":[]},"stateMutability":"pure",
  "visibility":"public"},
  {"body":{"nodeType":"Block","statements":[{"declarations":[{"id":211,"mutability":"mutable",
  "name":"c","nodeType":"VariableDeclaration","storageLocation":"default",
  "typeDescriptions":{"typeString":"uint256"},"typeName":{"name":"uint",
  "nodeType":"ElementaryTypeName","typeDescriptions":{"typeString":"uint256"}},
  "visibility":"internal"}],"initialValue":{"kind":"number","nodeType":"Literal",
  "typeDescriptions":{"typeString":"int_const 0"},"value":"0"},
  "nodeType":"VariableDeclarationStatement"},{"body":{"nodeType":"Block",
  "statements":[{"body":{"nodeType":"Block",
  "statements":[{"condition":{"commonType":{"typeString":"uint256"},"leftExpression":{"name":"j",
  "nodeType":"Identifier","referencedDeclaration":225,
  "typeDescriptions":{"typeString":"uint256"}},"nodeType":"BinaryOperation","operator":"==",
  "rightExpression":{"kind":"number","nodeType":"Literal",
  "typeDescriptions":{"typeString":"int_const 0"},"value":"0"},
  "typeDescriptions":{"typeString":"bool"}},"nodeType":"IfStatement",
  "trueBody":{"nodeType":"Continue"}},{"expression":{"nodeType":"UnaryOperation","operator":"++",
  "prefix":false,"subExpression":{"name":"c","nodeType":"Identifier","referencedDeclaration":211,
  "typeDescriptions":{"typeString":"uint256"}},"typeDescriptions":{"typeString":"uint256"}},
  "nodeType":"ExpressionStatement"},{"nodeType":"Break"}]},
  "condition":{"commonType":{"typeString":"uint256"},"leftExpression":{"name":"j",
  "nodeType":"Identifier","referencedDeclaration":225,
  "typeDescriptions":{"typeString":"uint256"}},"nodeType":"BinaryOperation","operator":"<",
  "rightExpression":{"kind":"number","nodeType":"Literal",
  "typeDescriptions":{"typeString":"int_const 3"},"value":"3"},
  "typeDescriptions":{"typeString":"bool"}},"initializationExpression":{"declarations":[{"id":225,
  "mutability":"mutable","name":"j","nodeType":"VariableDeclaration","storageLocation":"default",
  "typeDescriptions":{"typeString":"uint256"},"typeName":{"name":"uint",
  "nodeType":"ElementaryTypeName","typeDescriptions":{"typeString":"uint256"}},
  "visibility":"internal"}],"initialValue":{"kind":"number","nodeType":"Literal",
  "typeDescriptions":{"typeString":"int_const 0"},"value":"0"},
  "nodeType":"VariableDeclarationStatement"},"isSimpleCounterLoop":true,
  "loopExpression":{"expression":{"nodeType":"UnaryOperation","operator":"++","prefix":false,
  "subExpression":{"name":"j","nodeType":"Identifier","referencedDeclaration":225,
  "typeDescriptions":{"typeString":"uint256"}},"typeDescriptions":{"typeString":"uint256"}},
  "nodeType":"ExpressionStatement"},"nodeType":"ForStatement","loopSpec":["invariant j <= 3",
  "decreases 3 - j"]}]},"condition":{"commonType":{"typeString":"uint256"},
  "leftExpression":{"name":"i","nodeType":"Identifier","referencedDeclaration":215,
  "typeDescriptions":{"typeString":"uint256"}},"nodeType":"BinaryOperation","operator":"<",
  "rightExpression":{"kind":"number","nodeType":"Literal",
  "typeDescriptions":{"typeString":"int_const 2"},"value":"2"},
  "typeDescriptions":{"typeString":"bool"}},"initializationExpression":{"declarations":[{"id":215,
  "mutability":"mutable","name":"i","nodeType":"VariableDeclaration","storageLocation":"default",
  "typeDescriptions":{"typeString":"uint256"},"typeName":{"name":"uint",
  "nodeType":"ElementaryTypeName","typeDescriptions":{"typeString":"uint256"}},
  "visibility":"internal"}],"initialValue":{"kind":"number","nodeType":"Literal",
  "typeDescriptions":{"typeString":"int_const 0"},"value":"0"},
  "nodeType":"VariableDeclarationStatement"},"isSimpleCounterLoop":true,
  "loopExpression":{"expression":{"nodeType":"UnaryOperation","operator":"++","prefix":false,
  "subExpression":{"name":"i","nodeType":"Identifier","referencedDeclaration":215,
  "typeDescriptions":{"typeString":"uint256"}},"typeDescriptions":{"typeString":"uint256"}},
  "nodeType":"ExpressionStatement"},"nodeType":"ForStatement","loopSpec":["invariant i <= 2",
  "decreases 2 - i"]},{"expression":{"arguments":[{"commonType":{"typeString":"uint256"},
  "leftExpression":{"name":"c","nodeType":"Identifier","referencedDeclaration":211,
  "typeDescriptions":{"typeString":"uint256"}},"nodeType":"BinaryOperation","operator":"==",
  "rightExpression":{"kind":"number","nodeType":"Literal",
  "typeDescriptions":{"typeString":"int_const 4"},"value":"4"},
  "typeDescriptions":{"typeString":"bool"}}],"expression":{"name":"assert",
  "nodeType":"Identifier","referencedDeclaration":-3,
  "typeDescriptions":{"typeString":"function (bool) pure"}},"kind":"functionCall",
  "nodeType":"FunctionCall","typeDescriptions":{"typeString":"tuple()"}},
  "nodeType":"ExpressionStatement"}]},"id":254,"kind":"function","name":"nestedWrong",
  "nodeType":"FunctionDefinition","parameters":{"nodeType":"ParameterList","parameters":[]},
  "returnParameters":{"nodeType":"ParameterList","parameters":[]},"stateMutability":"pure",
  "visibility":"public"},
  {"body":{"nodeType":"Block","statements":[{"body":{"nodeType":"Block",
  "statements":[{"condition":{"commonType":{"typeString":"uint256"},"leftExpression":{"name":"i",
  "nodeType":"Identifier","referencedDeclaration":260,
  "typeDescriptions":{"typeString":"uint256"}},"nodeType":"BinaryOperation","operator":"==",
  "rightExpression":{"kind":"number","nodeType":"Literal",
  "typeDescriptions":{"typeString":"int_const 1"},"value":"1"},
  "typeDescriptions":{"typeString":"bool"}},"nodeType":"IfStatement",
  "trueBody":{"expression":{"name":"i","nodeType":"Identifier","referencedDeclaration":260,
  "typeDescriptions":{"typeString":"uint256"}},"nodeType":"Return"}}]},
  "condition":{"commonType":{"typeString":"uint256"},"leftExpression":{"name":"i",
  "nodeType":"Identifier","referencedDeclaration":260,
  "typeDescriptions":{"typeString":"uint256"}},"nodeType":"BinaryOperation","operator":"<",
  "rightExpression":{"kind":"number","nodeType":"Literal",
  "typeDescriptions":{"typeString":"int_const 2"},"value":"2"},
  "typeDescriptions":{"typeString":"bool"}},"initializationExpression":{"declarations":[{"id":260,
  "mutability":"mutable","name":"i","nodeType":"VariableDeclaration","storageLocation":"default",
  "typeDescriptions":{"typeString":"uint256"},"typeName":{"name":"uint",
  "nodeType":"ElementaryTypeName","typeDescriptions":{"typeString":"uint256"}},
  "visibility":"internal"}],"initialValue":{"kind":"number","nodeType":"Literal",
  "typeDescriptions":{"typeString":"int_const 0"},"value":"0"},
  "nodeType":"VariableDeclarationStatement"},"isSimpleCounterLoop":true,
  "loopExpression":{"expression":{"nodeType":"UnaryOperation","operator":"++","prefix":false,
  "subExpression":{"name":"i","nodeType":"Identifier","referencedDeclaration":260,
  "typeDescriptions":{"typeString":"uint256"}},"typeDescriptions":{"typeString":"uint256"}},
  "nodeType":"ExpressionStatement"},"nodeType":"ForStatement","loopSpec":["invariant i <= 2",
  "decreases 2 - i"]},{"expression":{"arguments":[{"kind":"bool","nodeType":"Literal",
  "typeDescriptions":{"typeString":"bool"},"value":"false"}],"expression":{"name":"assert",
  "nodeType":"Identifier","referencedDeclaration":-3,
  "typeDescriptions":{"typeString":"function (bool) pure"}},"kind":"functionCall",
  "nodeType":"FunctionCall","typeDescriptions":{"typeString":"tuple()"}},
  "nodeType":"ExpressionStatement"}]},"id":282,"kind":"function","name":"returned",
  "nodeType":"FunctionDefinition","parameters":{"nodeType":"ParameterList","parameters":[]},
  "returnParameters":{"nodeType":"ParameterList","parameters":[{"id":257,"mutability":"mutable",
  "name":"r","nodeType":"VariableDeclaration","storageLocation":"default",
  "typeDescriptions":{"typeString":"uint256"},"typeName":{"name":"uint",
  "nodeType":"ElementaryTypeName","typeDescriptions":{"typeString":"uint256"}},
  "visibility":"internal"}]},"stateMutability":"pure","visibility":"public"},
  {"body":{"nodeType":"Block","statements":[{"body":{"nodeType":"Block",
  "statements":[{"condition":{"commonType":{"typeString":"uint256"},"leftExpression":{"name":"i",
  "nodeType":"Identifier","referencedDeclaration":288,
  "typeDescriptions":{"typeString":"uint256"}},"nodeType":"BinaryOperation","operator":"==",
  "rightExpression":{"kind":"number","nodeType":"Literal",
  "typeDescriptions":{"typeString":"int_const 5"},"value":"5"},
  "typeDescriptions":{"typeString":"bool"}},"nodeType":"IfStatement",
  "trueBody":{"expression":{"name":"i","nodeType":"Identifier","referencedDeclaration":288,
  "typeDescriptions":{"typeString":"uint256"}},"nodeType":"Return"}}]},
  "condition":{"commonType":{"typeString":"uint256"},"leftExpression":{"name":"i",
  "nodeType":"Identifier","referencedDeclaration":288,
  "typeDescriptions":{"typeString":"uint256"}},"nodeType":"BinaryOperation","operator":"<",
  "rightExpression":{"kind":"number","nodeType":"Literal",
  "typeDescriptions":{"typeString":"int_const 2"},"value":"2"},
  "typeDescriptions":{"typeString":"bool"}},"initializationExpression":{"declarations":[{"id":288,
  "mutability":"mutable","name":"i","nodeType":"VariableDeclaration","storageLocation":"default",
  "typeDescriptions":{"typeString":"uint256"},"typeName":{"name":"uint",
  "nodeType":"ElementaryTypeName","typeDescriptions":{"typeString":"uint256"}},
  "visibility":"internal"}],"initialValue":{"kind":"number","nodeType":"Literal",
  "typeDescriptions":{"typeString":"int_const 0"},"value":"0"},
  "nodeType":"VariableDeclarationStatement"},"isSimpleCounterLoop":true,
  "loopExpression":{"expression":{"nodeType":"UnaryOperation","operator":"++","prefix":false,
  "subExpression":{"name":"i","nodeType":"Identifier","referencedDeclaration":288,
  "typeDescriptions":{"typeString":"uint256"}},"typeDescriptions":{"typeString":"uint256"}},
  "nodeType":"ExpressionStatement"},"nodeType":"ForStatement","loopSpec":["invariant i <= 2",
  "decreases 2 - i"]},{"expression":{"arguments":[{"kind":"bool","nodeType":"Literal",
  "typeDescriptions":{"typeString":"bool"},"value":"false"}],"expression":{"name":"assert",
  "nodeType":"Identifier","referencedDeclaration":-3,
  "typeDescriptions":{"typeString":"function (bool) pure"}},"kind":"functionCall",
  "nodeType":"FunctionCall","typeDescriptions":{"typeString":"tuple()"}},
  "nodeType":"ExpressionStatement"}]},"id":310,"kind":"function","name":"returnedWrong",
  "nodeType":"FunctionDefinition","parameters":{"nodeType":"ParameterList","parameters":[]},
  "returnParameters":{"nodeType":"ParameterList","parameters":[{"id":285,"mutability":"mutable",
  "name":"r","nodeType":"VariableDeclaration","storageLocation":"default",
  "typeDescriptions":{"typeString":"uint256"},"typeName":{"name":"uint",
  "nodeType":"ElementaryTypeName","typeDescriptions":{"typeString":"uint256"}},
  "visibility":"internal"}]},"stateMutability":"pure","visibility":"public"}
  ]}}"#

/--
info: Except.ok ["wrongInvariant: proved [diamond] retry", "wrongResult: refuted [diamond]", "nested: proved [diamond] retry",
 "nestedWrong: refuted [diamond]", "returned: proved [diamond] retry", "returnedWrong: refuted [diamond]"]
-/
#guard_msgs in #eval report request

end Loops

namespace Rows

/-- A constructor, `f()` and `f(uint a)` with a clause each (true, false), a function with a
modifier, an empty body, `skip`, a `uint8` parameter and `receive`. -/
def request : Except String Json := Json.parse r#"
  {"contract":{"contractKind":"contract","id":393,"name":"Rows","nodeType":"ContractDefinition",
  "nodes":[
  {"id":313,"mutability":"mutable","name":"x","nodeType":"VariableDeclaration",
  "storageLocation":"default","typeDescriptions":{"typeString":"uint256"},
  "typeName":{"name":"uint","nodeType":"ElementaryTypeName",
  "typeDescriptions":{"typeString":"uint256"}},"visibility":"internal"},
  {"body":{"nodeType":"Block",
  "statements":[{"expression":{"arguments":[{"commonType":{"typeString":"uint256"},
  "leftExpression":{"name":"x","nodeType":"Identifier","referencedDeclaration":313,
  "typeDescriptions":{"typeString":"uint256"}},"nodeType":"BinaryOperation","operator":">",
  "rightExpression":{"kind":"number","nodeType":"Literal",
  "typeDescriptions":{"typeString":"int_const 0"},"value":"0"},
  "typeDescriptions":{"typeString":"bool"}}],"expression":{"name":"require",
  "nodeType":"Identifier","referencedDeclaration":-18,
  "typeDescriptions":{"typeString":"function (bool) pure"}},"kind":"functionCall",
  "nodeType":"FunctionCall","typeDescriptions":{"typeString":"tuple()"}},
  "nodeType":"ExpressionStatement"},{"nodeType":"PlaceholderStatement"}]},"id":323,"name":"m",
  "nodeType":"ModifierDefinition","parameters":{"nodeType":"ParameterList","parameters":[]},
  "visibility":"internal"},
  {"body":{"nodeType":"Block","statements":[{"expression":{"leftHandSide":{"name":"x",
  "nodeType":"Identifier","referencedDeclaration":313,
  "typeDescriptions":{"typeString":"uint256"}},"nodeType":"Assignment","operator":"=",
  "rightHandSide":{"kind":"number","nodeType":"Literal",
  "typeDescriptions":{"typeString":"int_const 1"},"value":"1"},
  "typeDescriptions":{"typeString":"uint256"}},"nodeType":"ExpressionStatement"}]},"id":331,
  "kind":"constructor","name":"","nodeType":"FunctionDefinition",
  "parameters":{"nodeType":"ParameterList","parameters":[]},
  "returnParameters":{"nodeType":"ParameterList","parameters":[]},"stateMutability":"nonpayable",
  "visibility":"public"},
  {"body":{"nodeType":"Block","statements":[{"expression":{"kind":"number","nodeType":"Literal",
  "typeDescriptions":{"typeString":"int_const 1"},"value":"1"},"nodeType":"Return"}]},
  "documentation":{"nodeType":"StructuredDocumentation",
  "text":"@custom:key ensures \\result == 1"},"id":340,"kind":"function","name":"f",
  "nodeType":"FunctionDefinition","parameters":{"nodeType":"ParameterList","parameters":[]},
  "returnParameters":{"nodeType":"ParameterList","parameters":[{"id":335,"mutability":"mutable",
  "name":"r","nodeType":"VariableDeclaration","storageLocation":"default",
  "typeDescriptions":{"typeString":"uint256"},"typeName":{"name":"uint",
  "nodeType":"ElementaryTypeName","typeDescriptions":{"typeString":"uint256"}},
  "visibility":"internal"}]},"stateMutability":"pure","visibility":"public"},
  {"body":{"nodeType":"Block","statements":[{"expression":{"kind":"number","nodeType":"Literal",
  "typeDescriptions":{"typeString":"int_const 2"},"value":"2"},"nodeType":"Return"}]},
  "documentation":{"nodeType":"StructuredDocumentation",
  "text":"@custom:key ensures \\result == a"},"id":351,"kind":"function","name":"f",
  "nodeType":"FunctionDefinition","parameters":{"nodeType":"ParameterList",
  "parameters":[{"id":343,"mutability":"mutable","name":"a","nodeType":"VariableDeclaration",
  "storageLocation":"default","typeDescriptions":{"typeString":"uint256"},
  "typeName":{"name":"uint","nodeType":"ElementaryTypeName",
  "typeDescriptions":{"typeString":"uint256"}},"visibility":"internal"}]},
  "returnParameters":{"nodeType":"ParameterList","parameters":[{"id":346,"mutability":"mutable",
  "name":"r","nodeType":"VariableDeclaration","storageLocation":"default",
  "typeDescriptions":{"typeString":"uint256"},"typeName":{"name":"uint",
  "nodeType":"ElementaryTypeName","typeDescriptions":{"typeString":"uint256"}},
  "visibility":"internal"}]},"stateMutability":"pure","visibility":"public"},
  {"body":{"nodeType":"Block",
  "statements":[{"expression":{"arguments":[{"commonType":{"typeString":"uint256"},
  "leftExpression":{"name":"x","nodeType":"Identifier","referencedDeclaration":313,
  "typeDescriptions":{"typeString":"uint256"}},"nodeType":"BinaryOperation","operator":">",
  "rightExpression":{"kind":"number","nodeType":"Literal",
  "typeDescriptions":{"typeString":"int_const 0"},"value":"0"},
  "typeDescriptions":{"typeString":"bool"}}],"expression":{"name":"assert",
  "nodeType":"Identifier","referencedDeclaration":-3,
  "typeDescriptions":{"typeString":"function (bool) pure"}},"kind":"functionCall",
  "nodeType":"FunctionCall","typeDescriptions":{"typeString":"tuple()"}},
  "nodeType":"ExpressionStatement"}]},"id":363,"kind":"function",
  "modifiers":[{"kind":"modifierInvocation","modifierName":{"name":"m",
  "nodeType":"IdentifierPath","referencedDeclaration":323},"nodeType":"ModifierInvocation"}],
  "name":"modified","nodeType":"FunctionDefinition","parameters":{"nodeType":"ParameterList",
  "parameters":[]},"returnParameters":{"nodeType":"ParameterList","parameters":[]},
  "stateMutability":"nonpayable","visibility":"public"},
  {"body":{"nodeType":"Block","statements":[]},"id":367,"kind":"function","name":"empty",
  "nodeType":"FunctionDefinition","parameters":{"nodeType":"ParameterList","parameters":[]},
  "returnParameters":{"nodeType":"ParameterList","parameters":[]},"stateMutability":"pure",
  "visibility":"public"},
  {"body":{"nodeType":"Block","statements":[{"expression":{"arguments":[{"kind":"bool",
  "nodeType":"Literal","typeDescriptions":{"typeString":"bool"},"value":"false"}],
  "expression":{"name":"assert","nodeType":"Identifier","referencedDeclaration":-3,
  "typeDescriptions":{"typeString":"function (bool) pure"}},"kind":"functionCall",
  "nodeType":"FunctionCall","typeDescriptions":{"typeString":"tuple()"}},
  "nodeType":"ExpressionStatement"}]},"documentation":{"nodeType":"StructuredDocumentation",
  "text":"@custom:key skip"},"id":376,"kind":"function","name":"skipped",
  "nodeType":"FunctionDefinition","parameters":{"nodeType":"ParameterList","parameters":[]},
  "returnParameters":{"nodeType":"ParameterList","parameters":[]},"stateMutability":"pure",
  "visibility":"public"},
  {"body":{"nodeType":"Block",
  "statements":[{"expression":{"arguments":[{"commonType":{"typeString":"uint16"},
  "leftExpression":{"name":"a","nodeType":"Identifier","referencedDeclaration":378,
  "typeDescriptions":{"typeString":"uint8"}},"nodeType":"BinaryOperation","operator":"<",
  "rightExpression":{"kind":"number","nodeType":"Literal",
  "typeDescriptions":{"typeString":"int_const 256"},"value":"256"},
  "typeDescriptions":{"typeString":"bool"}}],"expression":{"name":"assert",
  "nodeType":"Identifier","referencedDeclaration":-3,
  "typeDescriptions":{"typeString":"function (bool) pure"}},"kind":"functionCall",
  "nodeType":"FunctionCall","typeDescriptions":{"typeString":"tuple()"}},
  "nodeType":"ExpressionStatement"}]},"id":388,"kind":"function","name":"narrow",
  "nodeType":"FunctionDefinition","parameters":{"nodeType":"ParameterList",
  "parameters":[{"id":378,"mutability":"mutable","name":"a","nodeType":"VariableDeclaration",
  "storageLocation":"default","typeDescriptions":{"typeString":"uint8"},
  "typeName":{"name":"uint8","nodeType":"ElementaryTypeName",
  "typeDescriptions":{"typeString":"uint8"}},"visibility":"internal"}]},
  "returnParameters":{"nodeType":"ParameterList","parameters":[]},"stateMutability":"pure",
  "visibility":"public"},
  {"body":{"nodeType":"Block","statements":[]},"id":392,"kind":"receive","name":"",
  "nodeType":"FunctionDefinition","parameters":{"nodeType":"ParameterList","parameters":[]},
  "returnParameters":{"nodeType":"ParameterList","parameters":[]},"stateMutability":"payable",
  "visibility":"external"}
  ]}}"#

/--
info: Except.ok [": unsupported [diamond]", "f: proved [specified]", "f: refuted [specified]",
 "modified: unsupported [diamond]", "empty: proved [diamond]", "skipped: skipped [diamond]",
 "narrow: unsupported [diamond]", ": unsupported [diamond]"]
-/
#guard_msgs in #eval report request

/-- info: Except.ok ["a = 0, msg.sender = 1, msg.value = 0", "before: x = 0"] -/
#guard_msgs in #eval shown request "f"

end Rows

open Lean Elab Command in
run_elab do
  for target in [``Constant.named_wrong, ``Constant.named_declared, ``Constant.literal_right,
      ``Environment.balance_wrong, ``Environment.supply_wrong, ``Environment.param_wrong,
      ``Environment.balance_credited, ``Environment.restricted,
      ``Environment.supply_bounded, ``Environment.param_in_range,
      ``Environment.control_right, ``Vacuous.no_entry, ``Vacuous.vacuous_holds,
      ``Vacuous.control_wrong, ``Edited.plain_lost, ``Edited.node_read,
      ``Edited.reference_ignored] do
    let dependencies ← collectAxioms target
    unless dependencies.all (fun name =>
        [``propext, ``Classical.choice, ``Quot.sound].contains name) do
      throwError "unexpected logical dependencies for {target}: {dependencies}"

end Solidity.HuntPlaygroundVerdicts

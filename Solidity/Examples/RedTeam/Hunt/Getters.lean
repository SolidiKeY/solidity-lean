import Lean.Elab.Tactic.Basic
import Lean.Util.CollectAxioms
import Solidity.Examples.RedTeam.Source.Run

/-!
# Hunt: getters of public state variables

## Finding: a getter that overrides an implemented function is never called (`Override`)

**Claim.** `Solidity/Source/Eval.lean` (`dispatch`): an external call runs what solc's dispatcher runs.

**Expected.** A public state variable may override an external function, also one with a body. solc
0.8.34 and 0.8.38 accept `D` below, and (legacy and via-IR, optimizer off, `@ethereumjs/vm`, Osaka)
`x()` returns `2`, the value of the variable.

**Actual.** The source semantics elaborates the text (`accepted`) and answers `1`, the result of the
overridden body: `answers_one`, in the red-team harness's environment, for a call without value and
with enough fuel, from every state, so whatever `x` stores. In one contract the internal read
gives `2` and the external call `1`. A mapping that overrides `m(uint256)` fails in the same way.

**Culprit.** `dispatch` asks `Glob.pickFn` before `Glob.pickGetter`, and `Env.exposed`, the list that
`pickFn` searches, keeps a base function that a variable overrides; `Glob.dispatchFn` looks for an
overrider among functions only. An overridden function without a body is skipped, so a variable
that implements an interface or an abstract function is right.

**Suggested fix.** Let `Env.exposed` drop a function with the name and parameters of a public variable
of a more derived contract.

The witness is about the source semantics, not a refutation of an endpoint theorem. The importer
of solc's JSON resolves the same override to the getter (a run outside this file; for an interface
`Examples.Tactics.PublicGetters.interfaceOverride`).

## The other attacks

solc's rule, and what the source semantics does, by the `#guard`s below (compiled runs, not proofs).
"No answer" is a call that ends without an outcome. By reading `dispatch`, it stops with "getter of
this type is not modelled" (compare `Examples.Source.DispatchTraversal.Getter.unsupported_type`);
getters of non-value types are recorded as open in `docs/coverage-plan.md` (S03 status).

1. A struct getter returns the members that are neither mappings nor arrays (`bytes` and `string`
   members are returned): no answer.
2. One argument for each mapping or array level, outermost first: agrees. An index past the end
   is the known finding `RedTeam.Source.GetterIndexRevert`.
3. A `string` or `bytes` key is a dynamic argument: no answer.
4. The getter of a constant evaluates its initializer, with its panic; that of an immutable returns
   the stored value: agrees. An immutable assigned in the constructor is refused.
5. `this.y()` is an external call and `y` a storage read: `y` and a transaction `y()` agree;
   `this.y()` is refused, also when a base declares a function `y`.
6. See the finding.
7. A `bytes` or `string` variable is returned whole: no answer; a `string` constant or initializer
   is refused.
8. A struct with one remaining member returns that member alone: no answer.
-/

namespace Solidity.HuntGetters

open Solidity.Source Solidity.Source.SemanticsExamples Solidity.Examples.RedTeam.Source
open Solidity.Roadmap (Pipeline Outcome)

/-- Closes `a = b` by `Eq.refl`, left to the kernel to check. -/
local elab "kernel_rfl" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  let some (_, a, _) := (← Lean.Meta.whnfR (← g.getType)).eq? | throwError "not an equation"
  g.assign (← Lean.Meta.mkEqRefl a)

namespace Override

def src : String := "
contract B { function x() external view virtual returns (uint) { return 1; } }
contract D is B { uint public override x = 2; }"

def uint256 : Syn .typeName := .elem (.int false 256 (by decide))
def lit (k : Nat) : Syn .expr := .lit (.num (.dec k 0 0))

def fnX : Syn (.part false) :=
  .function (.ident "x") .nil (some .external) (some .view) .nil true none
    (.cons (.param uint256 none none) .nil)
    (.some (.block (.cons (.stmtItem (.returnStmt (.some (lit 1)))) .nil)))

def varX : Syn (.part false) :=
  .stateVar uint256 (some .pub) none (some []) false "x" (.some (lit 2))

def unit : Syn .unit := .unit
  (.cons (.contract false "B" .none .nil (.cons fnX .nil))
  (.cons (.contract false "D" .none (.cons (.inherit ⟨"B", []⟩ .none) .nil) (.cons varX .nil)) .nil))

/-- The checked parser reads the text as `unit`. -/
theorem parsed : (Frontend.Checked.parse src.toUTF8.data.toList).toOption = some unit := by
  kernel_rfl

abbrev E : Env := unit.env
def fn : Decl := ⟨.function, "x", some "B", false, fnX⟩
def var : Decl := ⟨.stateVar, "x", some "D", false, varX⟩

def frame := (fn.frame? E).get (by rfl)
def items := (ItemsD.infer (frame.ctx E fn.scope) frame.locals frame.body).get (by rfl)
def body : RBody E := RBody.ofDerivation frame items.2 []

theorem frame_eq : fn.frame? E = some frame := rfl
theorem items_eq : ItemsD.infer (frame.ctx E fn.scope) frame.locals frame.body = some items := rfl
theorem signature : fn.fnSig E = some ([], [.int IntTy.u256]) := rfl

/-- The elaborated body of `B.x`. -/
theorem source_body : (progOf E).body fn = some body := by
  have hm : (elabMods E fn frame fn.modInvs.invList).map Subtype.val = some [] := by
    rw [show fn.modInvs.invList = [] by rw [show fn.modInvs = .nil from rfl, Syn.invList], elabMods]
    rfl
  simp only [progOf, elabBody, frame_eq, items_eq]
  cases actual : elabMods E fn frame fn.modInvs.invList with
  | none => rw [actual] at hm; cases hm
  | some value =>
    rcases value with ⟨mods, hmods⟩
    simp only [actual, Option.map_some, Option.some.injEq] at hm
    subst mods
    rfl

/-- The elaborator accepts the unit. -/
theorem accepted (p : Pipeline) : (elaborate (resolveUnit { pipeline := p } unit)).isSome = true := by
  have hb : (elabBody E fn).isSome = true := by
    simpa only [progOf, Option.isSome_map] using congrArg Option.isSome source_body
  have base : ∀ c, c = "B" ∨ c = "D" → (elabBaseArgs E c).isSome = true := by
    intro c hc
    have hi : (elabInherit E c (E.inheritOf c).inheritList).isSome = true := by
      rcases hc with rfl | rfl
      · rw [show E.inheritOf "B" = .nil from rfl, Syn.inheritList]; rfl
      · rw [show E.inheritOf "D" = .cons (.inherit ⟨"B", []⟩ .none) .nil from rfl,
          Syn.inheritList, Syn.inheritList]; rfl
    unfold elabBaseArgs
    cases h : elabInherit E c (E.inheritOf c).inheritList with
    | none => rw [h] at hi; cases hi
    | some v => rcases hc with rfl | rfl <;> rfl
  have he : elaborates E = true := by
    change ((((elabBody E fn).isSome && true) && true) &&
      ((elabBaseArgs E "B").isSome && ((elabBaseArgs E "D").isSome && true))) = true
    rw [hb, base "B" (.inl rfl), base "D" (.inr rfl)]; rfl
  simp only [elaborate, show elaborates (resolveUnit { pipeline := p } unit).env = true from he,
    ↓reduceIte, Option.isSome_some]

/-- The elaborated program in the harness's environment (`RedTeam.Source.run`). -/
def glob (p : Pipeline) : Glob E :=
  ⟨progOf E, p, toyFixed, fun _ => w 0, fun _ _ => false, fun _ => .answer (.success []), w 0⟩

theorem dispatchFn (p : Pipeline) : (glob p).dispatchFn "D" fn = fn := by
  unfold Glob.dispatchFn
  rw [signature]
  change (List.findSome? (fun s => List.find? (fun d' => ((glob p).prog.body d').isSome)
      (E.fnIn s fn.name [])) ["D", "B"]).getD fn = fn
  simp only [List.findSome?_cons, show E.fnIn "D" fn.name [] = [] from rfl,
    show E.fnIn "B" fn.name [] = [fn] from rfl, List.find?_cons, List.find?_nil,
    show (glob p).prog.body fn = some body from source_body, Option.isSome_some, Option.getD_some]

/-- Actual: the call `x()` to a `D` selects the function of `B`. -/
theorem picked (p : Pipeline) (F : Fr) (hF : F.contract = "D") :
    (glob p).pickFn F (selOf "x()") = some fn := by
  unfold Glob.pickFn
  simp only [hF, show E.exposed "D" = [fn] from rfl, List.find?_cons, dispatchFn,
    show (glob p).prog.body fn = some body from source_body]
  kernel_rfl

/-- Expected: the getter of `D`'s variable, which the same call selects among the getters. -/
theorem getter (p : Pipeline) (F : Fr) (hF : F.contract = "D") :
    (glob p).pickGetter F (selOf "x()") = some (var, [], .int IntTy.u256) := by
  unfold Glob.pickGetter
  rw [hF]
  kernel_rfl

/-- Actual: in the environment `glob p`, a call `x()` without value to a `D` returns `1` from every
state, whatever `x` holds. -/
theorem answers_one (p : Pipeline) (F : Fr) (hF : F.contract = "D") (hv : F.value.val = 0)
    (n : Nat) (s : Locals E.layout [] × St E) :
    (dispatch (glob p) F (n + 10) (selOf "x()")).run s = (.ok (wordBytes (w 1)), s) := by
  have called : ∀ vs : Vals E.layout [],
      callInternal (glob p) F (n + 9) fn vs [.int IntTy.u256] = ExceptT.mk fun s =>
        (.ok (mkRet [.int IntTy.u256] (.cons (.val (intWrap IntTy.u256 1)) .nil)), s) := by
    intro vs
    funext s
    cases vs
    simp only [callInternal, hF, dispatchFn, show (glob p).prog.body fn = some body from source_body]
    kernel_rfl
  simp only [dispatch, picked p F hF, show (selOf "x()").isEmpty = false by decide +kernel, signature,
    called, hv, ne_eq, not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  kernel_rfl

end Override

/-! ## Runs of source text -/

/-- Under both pipelines, `c` is deployed and `calls` succeed with the words `expected`. -/
def words (src c : String) (calls : List Call) (expected : List Nat) : Bool :=
  [Pipeline.legacy, .viaIR].all fun p =>
    run p src c calls == some (.success [] :: expected.map ret)

/-- Whether the elaborator accepts the text. -/
def elaborated (src : String) : Bool :=
  match Frontend.Checked.parse src.toUTF8.toList with
  | .ok u => (elaborate (resolveUnit { pipeline := .legacy } u)).isSome
  | .error _ => false

/-- The text is accepted and deployed, and the call gives no answer. -/
def unanswered (src : String) (call : Call) : Bool :=
  elaborated src && words src "T" [] [] &&
    [Pipeline.legacy, .viaIR].all fun p => run p src "T" [call] == none

/-- The text parses, and the elaborator refuses it. -/
def refused (src : String) : Bool :=
  (Frontend.Checked.parse src.toUTF8.toList).toOption.isSome && !elaborated src

/-- `contract T { … }`. -/
def T (body : String) : String := "contract T { " ++ body ++ " }"

-- 6. solc: `[2]`; `[2, 2, 2]`; `[0]`
#guard words Override.src "D" [⟨"x()", 0, []⟩] [1]
#guard words "
contract B { function x() external view virtual returns (uint) { return 1; } }
contract D is B {
  uint public override x = 2;
  function inner() external view returns (uint) { return x; }
  function outer() external view returns (uint) { return B(address(this)).x(); }
}" "D" [⟨"x()", 0, []⟩, ⟨"inner()", 0, []⟩, ⟨"outer()", 0, []⟩] [1, 2, 1]
#guard words "
contract B { function m(uint) external view virtual returns (uint) { return 1; } }
contract D is B { mapping(uint => uint) public override m; }" "D" [⟨"m(uint256)", 0, [3]⟩] [1]
-- agreement: an overridden function without a body
#guard words "
interface I { function x() external view returns (uint); }
contract D is I {
  uint public override x = 2;
  function outer() external view returns (uint) { return I(address(this)).x(); }
}" "D" [⟨"x()", 0, []⟩, ⟨"outer()", 0, []⟩] [2, 2]
#guard words "
abstract contract I { function x() external view virtual returns (uint); }
contract D is I { uint public override x = 2; }" "D" [⟨"x()", 0, []⟩] [2]

-- 1 and 8. solc: `(1, true)`; `5`
#guard unanswered (T "struct S { uint a; uint[] r; mapping(uint => uint) m; bool b; } S public s;
  constructor() { s.a = 1; s.b = true; }") ⟨"s()", 0, []⟩
#guard unanswered (T "struct S { uint[] r; uint8 o; mapping(uint => uint) m; } S public s;
  constructor() { s.o = 5; }") ⟨"s()", 0, []⟩

-- 2. agreement
#guard words (T "mapping(address => mapping(uint8 => uint)) public m;
  constructor() { m[address(1)][2] = 21; }") "T"
  [⟨"m(address,uint8)", 0, [1, 2]⟩, ⟨"m(address,uint8)", 0, [2, 1]⟩] [21, 0]
#guard words (T "uint8[2][3] public g; constructor() { g[2][1] = 3; g[1][0] = 2; }") "T"
  [⟨"g(uint256,uint256)", 0, [2, 1]⟩, ⟨"g(uint256,uint256)", 0, [1, 0]⟩,
   ⟨"g(uint256,uint256)", 0, [1, 1]⟩] [3, 2, 0]
#guard words (T "mapping(uint => mapping(uint => uint)[2]) public g; constructor() { g[5][1][7] = 9; }")
  "T" [⟨"g(uint256,uint256,uint256)", 0, [5, 1, 7]⟩, ⟨"g(uint256,uint256,uint256)", 0, [7, 1, 5]⟩] [9, 0]
-- a key out of range, a missing key and a value sent: empty reverts, as in solc
#guard [⟨"m(address,uint8)", 0, [1, 256]⟩, ⟨"m(address,uint8)", 0, [1]⟩,
    (⟨"m(address,uint8)", 1, [1, 2]⟩ : Call)].all fun c =>
  [Pipeline.legacy, .viaIR].all fun p =>
    run p (T "mapping(address => mapping(uint8 => uint)) public m;") "T" [c]
      == some [.success [], .revert []]

-- 3. solc: `11` for the key `"ab"`
#guard unanswered (T "mapping(string => uint) public m; constructor() { m[\"ab\"] = 11; }")
  ⟨"m(string)", 0, [32, 2, 0x6162 * 2 ^ 240]⟩
#guard unanswered (T "mapping(bytes => uint) public m;") ⟨"m(bytes)", 0, [32, 2, 0x6162 * 2 ^ 240]⟩

-- 4. agreement
#guard words (T "uint8 public constant A = 200; uint8 public constant B = A + 55;
  int8 public constant N = -3; bytes4 public constant K = 0x01020304; uint public immutable i = 7;") "T"
  [⟨"A()", 0, []⟩, ⟨"B()", 0, []⟩, ⟨"N()", 0, []⟩, ⟨"K()", 0, []⟩, ⟨"i()", 0, []⟩]
  [200, 255, 2 ^ 256 - 3, 0x01020304 * 2 ^ 224, 7]
-- solc: `Panic(0x11)` in both
#guard [Pipeline.legacy, .viaIR].all fun p =>
  run p (T "uint8 constant A = 255; uint public constant P = uint(A + A);") "T" [⟨"P()", 0, []⟩]
    == some [.success [], .revert ([0x4e, 0x48, 0x7b, 0x71] ++ wordBytes (w 0x11))]
#guard refused (T "uint public immutable i; constructor() { i = 7; }")

-- 5. agreement; solc accepts `this.y()` and returns `6`
#guard words (T "uint public y = 6; function g() external view returns (uint) { return y; }") "T"
  [⟨"y()", 0, []⟩, ⟨"g()", 0, []⟩] [6, 6]
#guard refused (T "uint public y = 6; function g() external view returns (uint) { return this.y(); }")
#guard refused "
contract B { function x() external view virtual returns (uint) { return 1; } }
contract D is B { uint public override x = 2;
  function g() external view returns (uint) { return this.x(); } }"

-- 7. solc: the whole value
#guard unanswered (T "bytes public b;") ⟨"b()", 0, []⟩
#guard unanswered (T "string public s;") ⟨"s()", 0, []⟩
#guard refused (T "string public constant S = \"hey\";")
#guard refused (T "string public s = \"hey\";")

open Lean Elab Command in
run_elab do
  for target in [``Override.parsed, ``Override.accepted, ``Override.picked, ``Override.getter,
      ``Override.answers_one] do
    let dependencies ← collectAxioms target
    unless dependencies.all (fun name =>
        [``propext, ``Classical.choice, ``Quot.sound].contains name) do
      throwError "unexpected logical dependencies for {target}: {dependencies}"

end Solidity.HuntGetters

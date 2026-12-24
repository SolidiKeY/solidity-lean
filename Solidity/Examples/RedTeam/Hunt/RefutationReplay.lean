import Solidity.Calculus.Closers
import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.Surface
import Solidity.Tools.SmtRefute.Run

/-!
# Refutation hunt: true claims against the refutation tools

## Finding: a true claim about an `address` is reported `refuted` (`AddressBound`)

**Claim.** `owner(address a)` with `ensures a <= 2^160 - 1` holds of every call: an `address` has 160
bits, and solc's ABI decoder reverts on a wider word before the body runs.

**Verdict.** `DirectRuntime.check`, on solc's AST, answers `refuted`, "counterexample found", with
`a = 2^256 - 1` (`verdict`). No call has this argument.

**Culprit.** `Solidity/Frontend/ExecutableAst/Shared/Translate.lean:36` (`paramPrim`) reads an
`address` parameter as a `uint`, and neither `specObligation` nor the premises of
`Solidity/Tools/DirectRuntime.lean:15` (`buildObligation`, `ranges := []`) bound it. The replay is not
at fault: it refutes the formula it is given (`not_valid`), and that formula is wider than the claim.
The importer's `paramRanges` (`Solidity/Frontend/SolcJson/Contract.lean:1788`) has no `address` row
either; that path was read, not run. `docs/semantic-gaps.md` says that a parameter in its ABI range is
a premise.

**Outside source.** The code solc 0.8.34 emits for a function with an `address` parameter, run on
`@ethereumjs/evm` 10 (Osaka): the arguments `0`, `1` and `2^160 - 1` succeed, `2^160` and `2^256 - 1`
revert with no data.

**Suggested fix.** Add `a < 2^160` to the premises of an obligation for each `address` parameter.

## Lesser finding: the printed witness need not be the replayed state (`WrongWitness`)

`Assignment.json` prints the solver's observations, but `buildVal` leaves an array longer than `maxLen`
(64) at its default. For the false claim `0 < values.length` and a model with length `100`, the verdict
`refuted` is right (`empty_array`, the state replayed), yet the witness printed is a length at which the
claim holds (`long_array`). An argument the answer omits is likewise not printed (`omitted`). The model
texts are ours; a solver that satisfies the query would not give the first one.
**Suggested fix.** Print the storage and the arguments that were replayed.

## The other attacks (`Replay`)

`play` runs the tool's own `refuteLeaf` against a process that prints a recorded answer. The answers are
written by hand in z3's format and the leaf need not follow from the claim: both are the attacker's.
Each claim called true is derived, so `replay_ne_ff` refuses every assignment for it, not only these.

1. Range: `signed` refuses `2^255` and `-2^255 - 1` for an `int`. A narrow parameter is not read at all
   (`narrow`: `unsupported`). The width of an `address` is the finding above.
2. `requires`: `capped` refuses an argument that violates the clause.
3. Two keys, one slot: `distinctKeys` refuses equal words at two keys that one run writes apart, and
   `sameKey` two words at one key.
4. Unreachable states: `unwritten` holds after deployment and no function changes it, `sender` holds of
   every transaction, and both are reported `refuted`. The tool does not claim reachability: the whole
   witness is pinned and has no such field, `docs/solidity-testing.md` disclaims it for the certified
   pipeline, and `docs/source-inputs.md` says that `msg.sender` is not constrained. With the fact as an
   invariant the claim is derivable (`with_invariant`).
5. A revert: `box` refuses the argument at which the program reverts; the same answer refutes `diamond`.
6. `unknown` and answers cut short give `unknown` and `error`.
-/

namespace Solidity.HuntRefutationReplay

open Lean Solidity.Tools Solidity.Tools.SmtRefute
open scoped Scoped

namespace AddressBound

/-- solc 0.8.34's AST of `contract AddressBound { function owner(address a) external pure {} }`, the
function documented `@custom:key ensures a <= 2^160 - 1` (in decimal), without its source positions. -/
def ast : String := r#"
{"baseContracts":[],"contractKind":"contract","id":9,"name":"AddressBound","nodeType":"ContractDefinition",
"nodes":[{"body":{"id":7,"nodeType":"Block","statements":[]},"documentation":{"id":2,
"nodeType":"StructuredDocumentation","text":"@custom:key ensures a <= 1461501637330902918203684832716283019655932542975"},
"id":8,"kind":"function","modifiers":[],"name":"owner","nodeType":"FunctionDefinition",
"parameters":{"id":5,"nodeType":"ParameterList","parameters":[{"id":4,"name":"a",
"nodeType":"VariableDeclaration","storageLocation":"default","typeDescriptions":{"typeString":"address"},
"typeName":{"id":3,"name":"address","nodeType":"ElementaryTypeName","stateMutability":"nonpayable",
"typeDescriptions":{"typeString":"address"}},"visibility":"internal"}]},"returnParameters":{"id":6,
"nodeType":"ParameterList","parameters":[]},"stateMutability":"pure","visibility":"external"}]}"#

/-- The rows of the direct check of `ast`: status, reason, the argument values and `certified`. -/
def rows (ast : String) : Except String (List (String × String × List String × Option Bool)) := do
  let result ← DirectRuntime.check (Json.mkObj [("contract", ← Json.parse ast)])
  (← result.getArr?).toList.mapM fun row => do
    let witness := (row.getObjVal? "counterexample").toOption.getD .null
    let args := (witness.getObjValAs? (Array Json) "arguments").toOption.getD #[]
    return (← row.getObjValAs? String "status", ← row.getObjValAs? String "reason",
      args.toList.filterMap fun a => (a.getObjValAs? String "value").toOption,
      (witness.getObjValAs? Bool "certified").toOption)

/-- **The true claim is reported refuted**, at an argument that is no address. -/
def verdict : Except String (List (String × String × List String × Option Bool)) := rows ast

/--
info: Except.ok [("refuted",
  "counterexample found",
  ["115792089237316195423570985008687907853269984665640564039457584007913129639935"],
  some false)]
-/
#guard_msgs in #eval verdict

/-- (1) With `uint8` for `address` the row is `unsupported`: a narrow parameter is not read. -/
def narrow : Except String (List (String × String × List String × Option Bool)) :=
  rows (ast.replace "\"address\"" "\"uint8\"")

/-- info: Except.ok [("unsupported", "compact verifier: unsupported type uint8", [], none)] -/
#guard_msgs in #eval narrow

/-- The same function in the model, and with the range of an address required. -/
def C : Contract := contract!{
  ensures a <= 1461501637330902918203684832716283019655932542975;
  function owner(address a) public pure {}

  requires a < 1461501637330902918203684832716283019655932542976;
  ensures a <= 1461501637330902918203684832716283019655932542975;
  function ownerInRange(address a) public pure {}
}

/-- Actual: the obligation without the range is not valid. -/
theorem not_valid : ¬ (⊨ᶠ cspec[C]{owner}) := by sol_refute

/-- Expected: with the range of an address, which every call meets, it is derivable. -/
theorem in_range : ⊢ cspec[C]{ownerInRange} := by sol_prove

end AddressBound

namespace Replay

/-- No assignment refutes a valid claim, whatever text it was read from. -/
theorem replay_ne_ff {C : Contract} {φ : Fml C []} (h : ⊨ᶠ φ) (a : Assignment) : a.replay φ ≠ .ff :=
  fun hr => a.not_valid_of_replay hr h

/-- A solver that prints `text`, whatever it is asked. -/
def recorded (text : String) : IO Solver :=
  IO.Process.spawn { cmd := "sh", args := #["-c", "printf '%s' \"$1\"; exec cat > /dev/null", "sh", text]
                     stdin := .piped, stdout := .piped, stderr := .null }

/-- What `refuteLeaf` makes of `claim` when the solver answers `text` for `leaf`; a witness in full. -/
def play {C : Contract} (claim leaf : Fml C []) (text : String) : IO String := do
  let z ← recorded text
  let outcome ← refuteLeaf z claim ⟨_, .nil, leaf⟩
  z.kill
  let _ ← z.wait
  return match outcome with
    | .refuted w => s!"refuted {w.compress}"
    | o => o.key

def C : Contract := contract!{
  uint total;
  uint[] values;
  mapping(uint => uint) m;

  requires x < 10;
  ensures \result < 10;
  function capped(uint x) public pure returns (uint) { return x; }

  ensures total == 0;
  function get() public view {}
}
local instance : InContract := ⟨C⟩

/-! ### 1. A model outside the type's range -/

def signed : Fml C [] := dl!{ ∀ int x;
  x <= 57896044618658097711785492504343953926634992332820282019728792003956564819967 }

theorem signed_true : ⊢ signed := by unfold signed; sol_prove

/-- info: ["satNotReplayed", "satNotReplayed"] -/
#guard_msgs in #eval ["57896044618658097711785492504343953926634992332820282019728792003956564819968",
    "(- 57896044618658097711785492504343953926634992332820282019728792003956564819969)"].mapM fun n =>
  play signed signed s!"sat\n((x_int_0 {n}))\n"

/-! ### 2. A model that violates the `requires` clause -/

theorem capped_true : ⊢ cspec[C]{capped} := by sol_prove

/-- info: "satNotReplayed" -/
#guard_msgs in #eval play cspec[C]{capped} dl!{ ∀ uint x; x < 10 } "sat\n((x_uint_0 11))\n"

/-! ### 3. Two keys, one slot -/

def distinctKeys : Fml C [] := dl!{ ∀ uint x; ∀ uint y;
  ¬ (x == y) → ⟨ m[x] = 1; m[y] = 2; ⟩ m[x] == 1 }
def sameKey : Fml C [] := dl!{ ∀ uint x; ∀ uint y; x == y → m[x] == m[y] }

theorem distinctKeys_true : ⊢ distinctKeys := by unfold distinctKeys; sol_prove
theorem sameKey_true : ⊢ sameKey := by unfold sameKey; sol_prove

/-- `x`, `y`, then each key with the word read there: `m[1] = m[2] = 2`, and `m[1]` both `1` and `2`. -/
def twoReads (x y v w : Nat) : String :=
  s!"sat\n((x_uint_0 {x}) (x_uint_1 {y}) (x_uint_0 {x}) (v {v}) (x_uint_1 {y}) (w {w}))\n"

/-- info: ("satNotReplayed", "satNotReplayed") -/
#guard_msgs in #eval return (← play distinctKeys sameKey (twoReads 1 2 2 2),
  ← play sameKey sameKey (twoReads 1 1 1 2))

/-! ### 4. A state no transaction reaches -/

def unwritten : Fml C [] := dl!{ total == 0 }
def sender : Fml C [] := dl!{ msg.sender < 1461501637330902918203684832716283019655932542976 }

/-- Not valid: the formula speaks of every typed state, not of the reachable ones. -/
theorem unwritten_not_valid : ¬ (⊨ᶠ cspec[C]{get}) := by sol_refute
theorem sender_not_valid : ¬ (⊨ᶠ sender) := by sol_refute

def Inv : Contract := contract!{
  uint total;
  invariant total == 0;
  function get() public view {}
}
theorem with_invariant : ⊢ cspec[Inv]{get} := by sol_prove

/--
info: "refuted {\"arguments\":[],\"certified\":false,\"kind\":\"smt-model-replay\",\"storage\":[{\"length\":false,\"root\":\"total\",\"steps\":[],\"value\":\"1\"}],\"transaction\":[]}"
-/
#guard_msgs in #eval play cspec[C]{get} unwritten "sat\n(((ow_uint (proot \"total\")) 1))\n"

/--
info: "refuted {\"arguments\":[],\"certified\":false,\"kind\":\"smt-model-replay\",\"storage\":[],\"transaction\":[{\"key\":\"msg.sender\",\"value\":\"1461501637330902918203684832716283019655932542976\"}]}"
-/
#guard_msgs in #eval play sender sender
  "sat\n((env_msg_46_sender 1461501637330902918203684832716283019655932542976))\n"

/-! ### 5. A program that reverts -/

def box : Fml C [] := dl!{ ∀ uint x; [ require(x < 5); ] x < 5 }
def diamond : Fml C [] := dl!{ ∀ uint x; ⟨ require(x < 5); ⟩ x < 5 }

theorem box_true : ⊢ box := by unfold box; sol_prove
theorem diamond_not_valid : ¬ (⊨ᶠ diamond) := by sol_refute

/--
info: ["satNotReplayed",
  "refuted {\"arguments\":[{\"modelName\":\"x\",\"value\":\"7\"}],\"certified\":false,\"kind\":\"smt-model-replay\",\"storage\":[],\"transaction\":[]}"]
-/
#guard_msgs in #eval [box, diamond].mapM fun claim =>
  play claim dl!{ ∀ uint x; x < 5 } "sat\n((x_uint_0 7))\n"

/-! ### 6. `unknown`, or an answer cut short

The claim is false, so nothing but the answer keeps the row from `refuted`; the last answer is whole. -/

def small : Fml C [] := dl!{ ∀ uint x; x < 11 }

/--
info: ["unknown", "error", "error", "error",
  "refuted {\"arguments\":[{\"modelName\":\"x\",\"value\":\"11\"}],\"certified\":false,\"kind\":\"smt-model-replay\",\"storage\":[],\"transaction\":[]}"]
-/
#guard_msgs in #eval ["unknown\n", "", "sat\n", "sat\n((x_uint_0 11", "sat\n((x_uint_0 11))\n"].mapM
  (play small small)

end Replay

namespace WrongWitness
open Replay
local instance : InContract := ⟨C⟩

def nonempty : Fml C [] := dl!{ 0 < values.length }

/-- The verdict is right: the claim fails where the array is empty. -/
theorem empty_array : ¬ (⊨ᶠ nonempty) := by sol_refute

/-- The printed witness is wrong: the claim holds at the length it names. -/
theorem long_array : ⊢ dl!{ values.length == 100 → 0 < values.length } := by sol_prove

/--
info: "refuted {\"arguments\":[],\"certified\":false,\"kind\":\"smt-model-replay\",\"storage\":[{\"length\":true,\"root\":\"values\",\"steps\":[],\"value\":\"100\"}],\"transaction\":[]}"
-/
#guard_msgs in #eval play nonempty nonempty "sat\n(((ol (proot \"values\")) 100))\n"

/-- The claim fails by its `y`, which the answer omits: it is tried on the pool and not printed. -/
def omitted : Fml C [] := dl!{ ∀ uint x; ∀ uint y; y < 5 }

/--
info: "refuted {\"arguments\":[{\"modelName\":\"x\",\"value\":\"1\"}],\"certified\":false,\"kind\":\"smt-model-replay\",\"storage\":[],\"transaction\":[]}"
-/
#guard_msgs in #eval play omitted omitted "sat\n((x_uint_0 1))\n"

end WrongWitness

open Lean Elab Command in
run_elab do
  let env ← getEnv
  -- one traversal for all the theorems: their dependencies are largely the same
  let mut seen : CollectAxioms.State := {}
  for target in [``AddressBound.not_valid, ``AddressBound.in_range, ``Replay.replay_ne_ff,
      ``Replay.signed_true, ``Replay.capped_true, ``Replay.distinctKeys_true, ``Replay.sameKey_true,
      ``Replay.unwritten_not_valid, ``Replay.sender_not_valid, ``Replay.with_invariant,
      ``Replay.box_true, ``Replay.diamond_not_valid, ``WrongWitness.empty_array,
      ``WrongWitness.long_array] do
    seen := (((CollectAxioms.collect target).run env).run seen).2
    unless seen.axioms.all (fun name =>
        [``propext, ``Classical.choice, ``Quot.sound].contains name) do
      throwError "unexpected logical dependencies at {target}: {seen.axioms}"

end Solidity.HuntRefutationReplay

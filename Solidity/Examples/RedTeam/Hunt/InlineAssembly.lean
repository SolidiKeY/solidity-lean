import Solidity.Examples.RedTeam.Source.Run
import Solidity.Frontend.SolcJson.Body
import Solidity.Frontend.Static.WellFormedCheck
import Solidity.Semantics.Run
import Solidity.Syntax.Splice

/-!
# Inline assembly hunt: what is accepted, and what it means

solc below is 0.8.38+commit.1835d247; run results are those of its runtime code, legacy and via-IR,
optimizer off and on, on `@ethereumjs/evm` (Osaka).

## Accepted and refused forms

One statement is accepted: the rethrow `assembly { revert(add(d, 32), mload(d)) }`.

| Route | Accepts | Refuses |
|---|---|---|
| Source text (`Checked.parse`, profile, `WellFormed`, `elaborate`) | the rethrow of a `bytes memory` local, without flags and with `"memory-safe"` once or twice (`plain_accepted`, `flag_accepted`, `flag_twice`) | by typing, every other body, `"evmasm"` and a local of another type, whatever the flags (`typed_only_rethrow`); one text per point below; `"evmasm"`, a `string memory` local and the offset `0x20` (`near_misses` and the `#guard` after it) |
| `sol!{ … }`, `contract!{ … }` | the rethrow of a name with the rows of `bytes`, with the offset `32` or `0x20` | flags and every other body, as syntax (checked below); another offset or two names, in the macro |
| solc JSON (`memoryRethrow?`) | the rethrow of a local whose type is `bytes`, in memory | `bytes1[]` (checked below); other bodies: `Examples/Tactics/ComputedRevert.lean` |

## The eight points

All are refused in Source text, by the theorem named; solc's rule for the same block:

1. `dirty_local`: accepted; the word is kept (`0x1ff` to a later assembly read) and cleaned at a
   Solidity use (`0xff` returned). `docs/solc-alignment.md`, "Dirty locals after assembly".
2. `slot_offset`: accepted; reads and writes the slot of the state variable.
3. `free_pointer`: accepted, no warning; the next allocation starts at the stored address.
4. `return_leaves`, `revert_leaves`: accepted; either ends the whole call, also from an internal
   function.
5. `leave_break_continue`: `leave` is accepted inside a Yul function, `break` and `continue` inside
   a Yul loop. Elsewhere each is an error, also in the body of a Solidity loop
   (`break_solidity_loop`).
6. `memory_safe`: accepted; the annotation is trusted, not checked.
7. `view_write`, `pure_read`: errors, by mutability. The rethrow itself is `pure`. (`sol!` drops
   mutability altogether: `Examples/RedTeam/Typing/Mutability.lean`.)
8. `shadowing`: an error, "This declaration shadows a declaration outside the inline assembly block".

The rethrow does leave the whole call: `rethrow_leaves`. That run, the elaboration of accepted
texts (`elaborated`), the syntax refusals of `sol!` and the import row are evaluated, not kernel
theorems.

## Finding 1, wrong result: the rethrow of a `bytes1[] memory` (`Bytes1Array`)

**Claim.** `Solidity/Syntax/Raw.lean` (`RawStmt.revertRaw`) is "the canonical memory-byte rethrow",
and `docs/semantic-gaps.md` allows the model's mix of `bytes` and `bytes1[]` because "solc refuses
those before the import".

**Culprit.** `memoryRevert` in `Solidity/Syntax/Elab/Arms.lean` checks the operand against
`dynBytesRows`, which `bytes1[]` shares with `bytes`. solc does not refuse this mix: any memory
local is a pointer in assembly. An element of a `bytes1[]` takes a 32-byte word, so the block
reverts with the first `p.length` bytes of the element words: the first element, then zeros up to
length 32. The results differ when a later element is nonzero.

**Already recorded.** That the two types share their rows: `docs/feature-work/finite-dispatch.md`
("a dead arm at worst") and `fnRefElem?` in `Solidity/Syntax/Elab/Values.lean`. New here is a wrong
run through `sol!` and `contract!`.

**Outside source.** For `p = [0x61, 0x62]` solc's code reverts with `0x6100`, and `g()` leaves
`hit == 0`. **Witness.** `reverts_with_elements` (`0x6162`) and `caught_wrong_byte` (`hit == 1`).
**Limit.** `sol!` and `contract!` only: Source text and the solc import refuse the block.
**Suggested fix.** Mark `bytes1[]` apart from `bytes` in the rows, as `#string` marks a `string`,
and refuse it for the assembly block.

## Finding 2, over-acceptance: a `bytes` in storage or calldata (`StorageBytes`)

`sol!` reverts with the bytes of a state variable, a storage pointer or a `bytes calldata`
parameter. solc refuses all three: "Only local variables are supported. To access state variables,
use the ".slot" and ".offset" suffixes"; "You have to use the ".slot" or ".offset" suffix to access
storage reference variables"; "Call data elements cannot be accessed directly". Same culprit:
`memoryRevert` does not look at the location.

## Finding 3, over-acceptance: a local named as a Yul builtin (`BuiltinName`)

`bytes memory add` may be rethrown by `add(add, 32)`, in Source text and in `sol!`. In solc `add` is
the builtin there: "Builtin function "add" must be called". Culprit: `isRethrow` and
`StmtD.rethrow` take any name. The names to refuse are the callable builtins only;
`Solidity.Yul.reservedNames` is wider (solc accepts a local named `jump` or `dup1` here).

## Finding 4, over-acceptance: `memory-safe` twice (`flag_twice`)

solc: "Inline assembly marked memory-safe multiple times". `StmtD.rethrow` leaves the flags free, so
the text is `WellFormed`; `YulJson.ScopedParse.check` has the test that is missing here.

Findings 2 to 4 accept texts that solc rejects; no compiled code disagrees with them.
-/

namespace Solidity.HuntInlineAssembly

/-! ## Source text -/

section SourceText
open Solidity.Source Solidity.Frontend.Static

/-- A typed assembly statement is the rethrow of a `bytes memory` local, without the dialect
string. The flags are not constrained. -/
theorem typed_only_rethrow {C : Source.Ctx} {k : SCtx} {L L' : List (String × STy)} {evmasm : Bool}
    {flags : List String} {body : Syn (.list .yulStmt)}
    (h : StmtD C (k := k) L (.assembly evmasm flags body) L') :
    evmasm = false ∧ isRethrow body = true ∧ ∃ (d : String) (i : Nat), rethrowVar? body = some d ∧
      (C.at L).resolve d = some (.loc i) ∧ (L.map Prod.snd)[i]? = some (.bytes .memory) := by
  cases h with
  | rethrow hb hr ht hp => exact ⟨rfl, hb, _, _, hp, hr, ht⟩

/-- `contract C { HEAD { BODY } }` -/
def unit (head body : String) : String := "contract C { " ++ head ++ " { " ++ body ++ " } }"

def resolution (src : String) : Option Resolution :=
  match Frontend.Checked.parse (Frontend.Checked.ascii src) with
  | .ok u => some (resolveUnit { pipeline := .legacy } u)
  | .error _ => none

/-- The text parses, and the profile refuses it for its assembly alone; it is not well formed and
does not elaborate either. -/
def refused (src : String) : Bool :=
  (resolution src).any fun r =>
    r.unit.rejections == [.inlineAssembly] && !wellFormedB r && !elaborates r.env

/-- The text parses, is in the profile and is well formed. -/
def accepted (src : String) : Bool :=
  (resolution src).any fun r => inProfileSyntaxB r && wellFormedB r

/-- The text elaborates. Evaluated only: `elaborates` does not reduce in the kernel on a rethrow. -/
def elaborated (src : String) : Bool := (resolution src).any fun r => elaborates r.env

/-- A `pure` function of one `bytes memory` parameter. -/
def withBuffer (x body : String) : String :=
  unit ("function f(bytes memory " ++ x ++ ") public pure") body

theorem plain_accepted :
    accepted (withBuffer "data" "assembly { revert(add(data, 32), mload(data)) }") = true := by
  decide +kernel

theorem flag_accepted : accepted (withBuffer "data"
    "assembly (\"memory-safe\") { revert(add(data, 32), mload(data)) }") = true := by
  decide +kernel

/-- solc accepts these three with the meaning of the rethrow: refusals of valid programs. The first
does not elaborate either; for the other two that is the `#guard` below. -/
theorem near_misses :
    refused (withBuffer "data" "assembly { revert(add(data, 0x20), mload(data)) }") = true ∧
    accepted (withBuffer "data"
      "assembly \"evmasm\" { revert(add(data, 32), mload(data)) }") = false ∧
    accepted (unit "function f(string memory data) public pure"
      "assembly { revert(add(data, 32), mload(data)) }") = false := by decide +kernel

#guard [withBuffer "data" "assembly \"evmasm\" { revert(add(data, 32), mload(data)) }",
  unit "function f(string memory data) public pure"
    "assembly { revert(add(data, 32), mload(data)) }"].all fun src =>
  (resolution src).any fun r => !elaborates r.env

/-- Point 1. -/
theorem dirty_local : refused (unit "function f() public pure returns (uint8 x)"
    "assembly { x := 0x1ff }") = true := by decide +kernel

/-- Point 2. -/
theorem slot_offset : refused (unit "uint x; function f() public"
    "assembly { sstore(x.slot, add(sload(x.slot), x.offset)) }") = true := by decide +kernel

/-- Point 3. -/
theorem free_pointer : refused (unit "function f() public pure"
    "assembly { mstore(0x40, 0) }") = true := by decide +kernel

/-- Point 4. -/
theorem return_leaves : refused (unit "function f() public pure"
    "assembly { mstore(0, 7) return(0, 32) }") = true := by decide +kernel

theorem revert_leaves : refused (unit "function f() public pure"
    "assembly { revert(0, 0) }") = true := by decide +kernel

/-- Point 5. -/
theorem leave_break_continue : refused (unit "function f() public pure"
    "assembly { function h() { leave } for { let i := 0 } lt(i, 3) { i := add(i, 1) }
      { if eq(i, 1) { continue } h() break } }") = true := by decide +kernel

theorem break_solidity_loop : refused (unit "function f() public pure"
    "for (uint i = 0; i < 2; i++) { assembly { break } }") = true := by decide +kernel

/-- Point 6. -/
theorem memory_safe : refused (unit "function f() public pure"
    "assembly (\"memory-safe\") { mstore(0x40, 0) }") = true := by decide +kernel

/-- Point 7. -/
theorem view_write : refused (unit "uint x; function f() public view"
    "assembly { sstore(x.slot, 1) }") = true := by decide +kernel

theorem pure_read : refused (unit "uint x; function f() public pure returns (uint r)"
    "assembly { r := sload(x.slot) }") = true := by decide +kernel

/-- Point 8. -/
theorem shadowing : refused (unit "function f() public pure returns (uint x)"
    "assembly { let x := 1 }") = true := by decide +kernel

/-- Finding 4. solc: "Inline assembly marked memory-safe multiple times." -/
theorem flag_twice : accepted (withBuffer "data"
    "assembly (\"memory-safe\", \"memory-safe\") { revert(add(data, 32), mload(data)) }") = true := by
  decide +kernel

/-- Finding 3, in Source text. solc: "Builtin function "add" must be called." -/
theorem builtin_name :
    accepted (withBuffer "add" "assembly { revert(add(add, 32), mload(add)) }") = true := by
  decide +kernel

#guard ["assembly { revert(add(data, 32), mload(data)) }",
  "assembly (\"memory-safe\") { revert(add(data, 32), mload(data)) }",
  "assembly (\"memory-safe\", \"memory-safe\") { revert(add(data, 32), mload(data)) }"].all fun body =>
    elaborated (withBuffer "data" body)
#guard elaborated (withBuffer "add" "assembly { revert(add(add, 32), mload(add)) }")

/-- A rethrow in an internal function called from a loop. -/
def nested : String := "contract C { uint public x;
  function h() internal { bytes memory data = hex\"0102\";
    assembly { revert(add(data, 32), mload(data)) } }
  function f() public { x = 1; for (uint i = 0; i < 2; i++) { h(); } x = 2; } }"

/-- The rethrow ends the whole call, and its state changes are undone. -/
def rethrow_leaves (p : Roadmap.Pipeline) : Bool :=
  Examples.RedTeam.Source.run p nested "C" [⟨"f()", 0, []⟩, ⟨"x()", 0, []⟩] ==
    some [.success [], .revert [1, 2], Examples.RedTeam.Source.ret 0]

#guard rethrow_leaves .legacy && rethrow_leaves .viaIR

end SourceText

/-! ## The surface syntax -/

open Lean Elab Command in
run_cmd do
  let parses (s : String) : CommandElabM Bool :=
    return (Parser.runParserCategory (← getEnv) `sol_stmt s).isOk
  unless ← parses "assembly { revert(add(d, 32), mload(d)) }" do
    throwError "the rethrow does not parse"
  for body in ["{ x := 0x1ff }", "{ sstore(x.slot, 1) }", "{ mstore(0x40, 0) }", "{ return(0, 32) }",
      "{ revert(0, 0) }", "{ leave }", "{ break }", "{ continue }", "{ let x := 1 }", "{ }",
      "(\"memory-safe\") { revert(add(d, 32), mload(d)) }"] do
    if ← parses ("assembly " ++ body) then throwError "accepted: assembly {body}"
  let expands (s : String) : CommandElabM Bool := do
    let .ok stx := Parser.runParserCategory (← getEnv) `sol_stmt s | throwError "no parse: {s}"
    try discard <| liftMacroM (expandStmt ⟨stx⟩); return true catch _ => return false
  unless ← expands "assembly { revert(add(d, 0x20), mload(d)) }" do throwError "0x20 is refused"
  for args in ["add(d, 64), mload(d)", "add(d, 32), mload(e)"] do
    if ← expands ("assembly { revert(" ++ args ++ ") }") then throwError "accepted: {args}"

namespace Bytes1Array

def C : Contract := contract!{
  uint hit;
  function fail() public {
    bytes1[] memory p = new bytes1[](2); p[0] = bytes1(0x61); p[1] = bytes1(0x62);
    assembly { revert(add(p, 32), mload(p)) } }
  function g() public {
    try this.fail() { } catch (bytes memory d) { if (d[1] == 0x62) { hit = 1; } } }
}

def start : State C [] :=
  { State.ofStorage (Storage.init C) with tx := { selfAddress := ⟨7, rfl⟩ } }

def direct := (sol[C]{ fail(); } : Prog C [] _)

def caught := (sol[C]{ g(); require(hit == 1); } : Prog C [] _)

/-- Actual: the elements, `0x6162`. Expected, from solc's code: `0x6100`. -/
theorem reverts_with_elements :
    (Prog.run start direct).halt? = some (.revertWith [0x61, 0x62]) := by decide +kernel

/-- Actual: the caller of the block sees `0x62` in the second byte and the `require` passes.
Expected, from solc's code: the byte is `0` and `hit` stays `0`. -/
theorem caught_wrong_byte : (Prog.run start caught).toOption.isSome = true := by decide +kernel

open Lean Solidity.Frontend in
/-- The rethrow of a memory local `p` of type `ty`, as solc's JSON has it. -/
def imported (ty : String) : Bool :=
  let id := Json.mkObj [("nodeType", "YulIdentifier"), ("name", "p")]
  let call (f : String) (as : Array Json) := Json.mkObj [("nodeType", "YulFunctionCall"),
    ("functionName", Json.mkObj [("nodeType", "YulIdentifier"), ("name", f)]), ("arguments", .arr as)]
  let lit := Json.mkObj [("nodeType", "YulLiteral"), ("kind", "number"), ("value", "32")]
  let ref := Json.mkObj [("declaration", (1 : Nat)), ("isOffset", false), ("isSlot", false),
    ("valueSize", (1 : Nat))]
  let block := Json.mkObj [("nodeType", "YulBlock"), ("statements", .arr #[Json.mkObj [
    ("nodeType", "YulExpressionStatement"),
    ("expression", call "revert" #[call "add" #[id, lit], call "mload" #[id]])]])]
  let decl := Json.mkObj [("id", (1 : Nat)), ("nodeType", "VariableDeclaration"), ("name", "p"),
    ("storageLocation", "memory"), ("typeDescriptions", Json.mkObj [("typeString", ty)])]
  (memoryRethrow? [decl] (Json.mkObj [("nodeType", "InlineAssembly"), ("AST", block),
    ("externalReferences", .arr #[ref, ref])])).isSome

#guard imported "bytes" && !imported "bytes1[]"

end Bytes1Array

namespace StorageBytes

def C : Contract := contract!{
  bytes data;
  /- solc rejects the block: a calldata array has only `.offset` and `.length` in assembly. -/
  function f(bytes calldata d) public { assembly { revert(add(d, 32), mload(d)) } }
}

def start : State C [] := State.ofStorage (Storage.init C)

/-- solc rejects the block: a state variable has only `.slot` and `.offset` in assembly. -/
def stateVar := (sol[C]{
  data = hex"0a0b"; assembly { revert(add(data, 32), mload(data)) } } : Prog C [] _)

/-- solc rejects the block: so has a storage pointer. -/
def pointer := (sol[C]{
  data = hex"0a0b"; bytes storage p = data;
  assembly { revert(add(p, 32), mload(p)) } } : Prog C [] _)

def calldataCall := (sol[C]{ f(hex"0a0b"); } : Prog C [] _)

theorem reverts_with_calldata :
    (Prog.run start calldataCall).halt? = some (.revertWith [0x0a, 0x0b]) := by decide +kernel

theorem reverts_with_storage :
    (Prog.run start stateVar).halt? = some (.revertWith [0x0a, 0x0b]) ∧
    (Prog.run start pointer).halt? = some (.revertWith [0x0a, 0x0b]) := by decide +kernel

end StorageBytes

namespace BuiltinName

/-- solc rejects the block: `add` is the builtin. -/
def P := (sol[StorageBytes.C]{
  bytes memory add = hex"0a0b"; assembly { revert(add(add, 32), mload(add)) } } :
  Prog StorageBytes.C [] _)

theorem reverts_with_local :
    (Prog.run StorageBytes.start P).halt? = some (.revertWith [0x0a, 0x0b]) := by decide +kernel

end BuiltinName

/-! ## Axioms -/

/-- info: 'Solidity.HuntInlineAssembly.typed_only_rethrow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms typed_only_rethrow
/-- info: 'Solidity.HuntInlineAssembly.plain_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms plain_accepted
/-- info: 'Solidity.HuntInlineAssembly.flag_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms flag_accepted
/-- info: 'Solidity.HuntInlineAssembly.near_misses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms near_misses
/-- info: 'Solidity.HuntInlineAssembly.dirty_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms dirty_local
/-- info: 'Solidity.HuntInlineAssembly.slot_offset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms slot_offset
/-- info: 'Solidity.HuntInlineAssembly.free_pointer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms free_pointer
/-- info: 'Solidity.HuntInlineAssembly.return_leaves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms return_leaves
/-- info: 'Solidity.HuntInlineAssembly.revert_leaves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms revert_leaves
/-- info: 'Solidity.HuntInlineAssembly.leave_break_continue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms leave_break_continue
/-- info: 'Solidity.HuntInlineAssembly.break_solidity_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms break_solidity_loop
/-- info: 'Solidity.HuntInlineAssembly.memory_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms memory_safe
/-- info: 'Solidity.HuntInlineAssembly.view_write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms view_write
/-- info: 'Solidity.HuntInlineAssembly.pure_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pure_read
/-- info: 'Solidity.HuntInlineAssembly.shadowing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms shadowing
/-- info: 'Solidity.HuntInlineAssembly.flag_twice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms flag_twice
/-- info: 'Solidity.HuntInlineAssembly.builtin_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms builtin_name
/-- info: 'Solidity.HuntInlineAssembly.Bytes1Array.reverts_with_elements' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Bytes1Array.reverts_with_elements
/-- info: 'Solidity.HuntInlineAssembly.Bytes1Array.caught_wrong_byte' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Bytes1Array.caught_wrong_byte
/-- info: 'Solidity.HuntInlineAssembly.StorageBytes.reverts_with_storage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms StorageBytes.reverts_with_storage
/-- info: 'Solidity.HuntInlineAssembly.StorageBytes.reverts_with_calldata' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms StorageBytes.reverts_with_calldata
/-- info: 'Solidity.HuntInlineAssembly.BuiltinName.reverts_with_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms BuiltinName.reverts_with_local

end Solidity.HuntInlineAssembly

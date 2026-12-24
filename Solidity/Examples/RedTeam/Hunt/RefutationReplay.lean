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

open Lean Elab Command in
run_elab do
  for target in [``AddressBound.not_valid, ``AddressBound.in_range] do
    let dependencies ← collectAxioms target
    unless dependencies.all (fun name =>
        [``propext, ``Classical.choice, ``Quot.sound].contains name) do
      throwError "unexpected logical dependencies for {target}: {dependencies}"

end Solidity.HuntRefutationReplay

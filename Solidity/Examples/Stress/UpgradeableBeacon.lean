import Solidity.Examples.Stress.UpgradeableBeacon.World
import Solidity.Calculus.SurfaceRevert

/-!
# Stress test: a beacon and its proxies

`UpgradeableBeacon/UpgradeableBeacon.sol`, written for this test from EIP-1967's beacon design, is
read by the solc JSON import (`solc_import`), not `sol{}`: solc checks the source as written, NatSpec
clauses included, and the import reports a row per function with the reason it refuses one.

Here: the original's import, pinned row by row; the specifications of the eight functions it admits, on the
original; and minimal reproductions of what is refused, cannot be stated or is not closed.
`Model.lean` has the refused functions on a changed contract, `World.lean` the contract-wide property.
-/

solc_import "UpgradeableBeacon/UpgradeableBeacon.ast.json" hash 0xe1303279876c1b96
  as Solidity.Examples.Stress.UpgradeableBeacon.UpgradeableBeacon testing
solc_import "UpgradeableBeacon/UpgradeableBeacon.ast.json" hash 0xe1303279876c1b96
  as Solidity.Examples.Stress.UpgradeableBeacon.BeaconProxy testing

namespace Solidity.Examples.Stress.UpgradeableBeacon
open scoped Scoped

/-! ## The functions admitted unchanged -/

section Beacon
local instance : InContract := ⟨UpgradeableBeacon⟩
/-- `implementation` returns the field and changes nothing. -/
theorem spec_implementation : ⊢ spec!{ implementation } := by sol_prove
/-- `owner`, likewise. -/
theorem spec_owner : ⊢ spec!{ owner } := by sol_prove
/-- `pendingOwner`, likewise. -/
theorem spec_pendingOwner : ⊢ spec!{ pendingOwner } := by sol_prove
/-- `version`, likewise. -/
theorem spec_version : ⊢ spec!{ version } := by sol_prove
/-- `transferOwnership`: the owner names a pending owner, and nothing else changes. -/
theorem spec_transferOwnership : ⊢ spec!{ transferOwnership } := by sol_prove
/-- `acceptOwnership`: the pending owner becomes the owner. -/
theorem spec_acceptOwnership : ⊢ spec!{ acceptOwnership } := by sol_prove
/-- `renounceOwnership`: the owner leaves none, and no pending one. -/
theorem spec_renounceOwnership : ⊢ spec!{ renounceOwnership } := by sol_prove

/-! When they revert: exactly for another sender. -/
theorem transferOwnership_reverts : ⊢ dl!{ msg.sender != _owner → [ transferOwnership(a); ] false } := by sol_prove
theorem transferOwnership_succeeds :
    ⊢ dl!{ msg.sender == _owner → ⟨ transferOwnership(a); ⟩ _pendingOwner == a } := by sol_prove
theorem acceptOwnership_reverts : ⊢ dl!{ msg.sender != _pendingOwner → [ acceptOwnership(); ] false } := by sol_prove
theorem acceptOwnership_succeeds :
    ⊢ dl!{ msg.sender == _pendingOwner → ⟨ acceptOwnership(); ⟩ _owner == msg.sender } := by sol_prove
theorem renounceOwnership_reverts : ⊢ dl!{ msg.sender != _owner → [ renounceOwnership(); ] false } := by sol_prove
theorem renounceOwnership_succeeds :
    ⊢ dl!{ msg.sender == _owner → ⟨ renounceOwnership(); ⟩ _owner == 0 } := by sol_prove
end Beacon

section Proxy
local instance : InContract := ⟨BeaconProxy⟩
/-- `proxyBeacon` returns the immutable and changes nothing. -/
theorem spec_proxyBeacon : ⊢ spec!{ proxyBeacon } := by sol_prove
end Proxy

/-! ## The functions refused -/

/-- The rows an import did not elaborate: name, status, reason. -/
def refusals (rows : List Solidity.Frontend.ImportRow) : List (String × String × String) :=
  (rows.filter (·.status != .elaborated)).map fun r => (r.name, r.status.toStr, r.reason)

/--
info: [("constructor", "excluded",
    "UpgradeableBeacon.sol:90: solidity.addressCode: Observes deployed bytecode/code size, including construction/deletion states, absent from the source interpreter."),
  ("upgradeTo", "excluded",
    "UpgradeableBeacon.sol:90: solidity.addressCode: Observes deployed bytecode/code size, including construction/deletion states, absent from the source interpreter."),
  ("_setImplementation", "excluded",
    "UpgradeableBeacon.sol:90: solidity.addressCode: Observes deployed bytecode/code size, including construction/deletion states, absent from the source interpreter.")]
-/
#guard_msgs in #eval refusals UpgradeableBeacon.report
/--
info: [("constructor", "excluded",
    "UpgradeableBeacon.sol:120: solidity.addressCode: Observes deployed bytecode/code size, including construction/deletion states, absent from the source interpreter."),
  ("proxyImplementation", "unsupported",
    "UpgradeableBeacon.sol:142: _beacon.implementation(…): the callee is not a function value"),
  ("fallback", "excluded",
    "UpgradeableBeacon.sol:159: solidity.inlineAssembly: General Yul exposes machine memory, slots, opcodes and fork-dependent effects; only the separately recognized whole-buffer rethrow is abstracted."),
  ("receive", "excluded",
    "UpgradeableBeacon.sol:159: solidity.inlineAssembly: General Yul exposes machine memory, slots, opcodes and fork-dependent effects; only the separately recognized whole-buffer rethrow is abstracted."),
  ("_currentImplementation", "unsupported",
    "UpgradeableBeacon.sol:154: _beacon.implementation(…): the callee is not a function value"),
  ("_delegate", "excluded",
    "UpgradeableBeacon.sol:159: solidity.inlineAssembly: General Yul exposes machine memory, slots, opcodes and fork-dependent effects; only the separately recognized whole-buffer rethrow is abstracted.")]
-/
#guard_msgs in #eval refusals BeaconProxy.report

/-! ## Minimal reproductions -/

section Refused
/-- A contract with the names the reproductions use. -/
def Tiny : Contract := contract!{ address impl; error Bad(address a); }
local instance : InContract := ⟨Tiny⟩

/-- error: Solidity elaboration failed: member access .code on a non-struct -/
#guard_msgs in #check sol{ require(impl.code.length > 0); }
/-- error: Solidity elaboration failed: IBeacon(impl).implementation(…): the callee is not a function value -/
#guard_msgs in #check sol{ impl = IBeacon(impl).implementation(); }
/-- error: Solidity elaboration failed: member access .delegatecall on a non-struct -/
#guard_msgs in #check sol{ (bool ok, ) = impl.delegatecall(""); }

/-- The form that is read instead: a `try`. -/
example : Prog Tiny [] [.val .uint] :=
  sol{ try IBeacon(impl).implementation() returns (address t) { impl = t; } catch { revert(); } }

/-- How the grammar reads `text`: nothing if it parses, its error otherwise. -/
def parseError (cat : Lean.Name) (text : String) : Lean.Elab.Command.CommandElabM Unit := do
  if let .error e := Lean.Parser.runParserCategory (← Lean.getEnv) cat text then Lean.logInfo e

/-- info: <input>:1:16: expected identifier -/
#guard_msgs in run_cmd parseError `sol_stmt "(bool ok, bytes memory r) = impl.call(data)"
/-- info: <input>:1:11: expected 'revert' -/
#guard_msgs in run_cmd parseError `sol_stmt "assembly { let ok := delegatecall(gas(), t, 0, 0, 0, 0) }"
/-- info: <input>:1:8: expected identifier -/
#guard_msgs in run_cmd parseError `sol_member "fallback() external payable { }"
/-- info: <input>:1:15: expected end of input -/
#guard_msgs in run_cmd parseError `spec_expr "_version < type(uint256).max"

/-! ## What cannot be stated -/

/-- "`upgradeTo` emits `Upgraded`": an `emit` is no statement of the program, so no formula sees it. -/
example : (sol{ emit Upgraded(impl); } : Prog Tiny [] []) = .nil := rfl

/-- "It reverts with `Bad(msg.sender)`": the model's revert carries no data; that it reverts does hold. -/
theorem customError_empty : RFml.Valid dl!{ ⟨ revert Bad(msg.sender); ⟩ false ↯ [] } := by
  intro σ
  exact (revModal_of_revert (d := []) .diamond _ _ rfl).2 rfl
end Refused

/-! ## What the automation does not close -/

section Open
local instance : InContract := ⟨ProxyModel⟩
/-- Two calls of one beacon in a transaction give one answer.  `sol_prove` binds a fresh word per call
(`tryCallNoCallbackBox`) and leaves `x = y`, as `sol_auto` does; `same_implementation` proves the fact from the run. -/
example : True := by
  fail_if_success
    have : ⊢ dl!{ [ address x = proxyImplementation(); address y = proxyImplementation(); ] x == y } := by sol_prove
  fail_if_success
    have : ⊢ dl!{ [ address x = proxyImplementation(); address y = proxyImplementation(); ] x == y } := by sol_auto
  trivial
end Open

section Wrap
local instance : InContract := ⟨BeaconModel⟩
/-- `sol_prove` does not close the wrapping `_version += 1`; `sol_auto` does (`spec_upgradeTo`). -/
example : True := by
  fail_if_success
    have : ⊢ spec!{ upgradeTo } := by sol_prove
  trivial
end Wrap

/-- info: 'Solidity.Examples.Stress.UpgradeableBeacon.spec_acceptOwnership' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms spec_acceptOwnership
end Solidity.Examples.Stress.UpgradeableBeacon

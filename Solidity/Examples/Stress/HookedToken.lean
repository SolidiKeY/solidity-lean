import Solidity.Examples.Stress.HookedToken.MoveClauses
import Solidity.Examples.Stress.HookedToken.Sum
import Solidity.Examples.Stress.HookedToken.SupplyClauses

/-!
# Stress test: HookedToken, a token whose transfers call hooks on sender and receiver

`HookedToken/HookedToken.sol` is written for this test from the text of EIP-777, with a
specification of each function as `@custom:key` clauses. It enters by `solc_import`, not `sol{}`,
which takes Solidity as solc 0.8.38 checked it and gives each refusal as a value.

* This file: what the import accepts and refuses, the six functions it accepts whole, each proved
  against its whole specification, and small reproductions of the refusals and of the failed
  proofs (`HookedToken/Gaps.sol`).
* `HookedToken/SupplyClauses.lean`, `MoveClauses.lean`: the clauses proved of the hook functions
  of `HookedTokenModel.sol`, the contract with seven changes, listed in that file.
* `HookedToken/Sum.lean`: `sum(balanceOf) == totalSupply` for every function, hooks re-entering.

Of the hook functions no exact balance change is proved, and of `operatorSend` and `transferFrom`
no clause: `HookedTokenModel.sol` says which close, and at what cost. Their sum is proved.
-/

namespace Solidity.Examples.Stress.HookedToken
open MappingSum Callbacks
open scoped Solidity.Scoped
solc_import "HookedToken/HookedToken.ast.json" hash 0x141024037ceeca41 as Src.HookedToken testing
solc_import "HookedToken/Gaps.ast.json" hash 0xaaf57089466ef995 as Src.Gaps testing
solc_import "HookedToken/Gaps.ast.json" hash 0xaaf57089466ef995 as Src.GapsConstructor testing

/-! ## The unchanged contract -/

/-- The 12 of 18 functions the import refuses. Of the 7 excluded, each reaches `code.length` in
`_callRecipient`; `burn`, `operatorBurn` and `_burn` reach the registry query in `_callSender`;
the constructor takes strings. -/
example : (Src.HookedToken.report.filter (·.status != .elaborated)).map
      (fun r => (r.name, r.status)) =
    [("constructor", .unsupported), ("send", .excluded), ("operatorSend", .excluded),
      ("transfer", .excluded), ("transferFrom", .excluded), ("mint", .excluded),
      ("burn", .unsupported), ("operatorBurn", .unsupported), ("_send", .excluded),
      ("_burn", .unsupported), ("_callSender", .unsupported), ("_callRecipient", .excluded)] := by
  decide

/-- `decimals()`: 18; supply, owner and balances kept. -/
theorem decimals : ⊢ spec[Src.HookedToken]{ decimals } := by sol_prove
/-- `transferOwnership(newOwner)`: only the owner, not to zero; supply, registry and
balances kept. -/
theorem transferOwnership : ⊢ spec[Src.HookedToken]{ transferOwnership } := by sol_prove
/-- `isOperatorFor(operator, holder)`: the holder or an authorized operator, as two implications.
`sol_prove` leaves the short-circuit `||`. -/
theorem isOperatorFor : ⊨ᶠ spec[Src.HookedToken]{ isOperatorFor } := by
  fail_if_success (sol_prove; done)
  sol_spec
/-- `authorizeOperator(operator)`: not oneself; one entry set, the others, supply,
owner and balances kept. -/
theorem authorizeOperator : ⊢ spec[Src.HookedToken]{ authorizeOperator } := by sol_prove
/-- `revokeOperator(operator)`: not oneself; one entry cleared, the rest as above. -/
theorem revokeOperator : ⊢ spec[Src.HookedToken]{ revokeOperator } := by sol_prove
/-- `approve(spender, amount)`: not to zero; one entry set, the rest as above. -/
theorem approve : ⊢ spec[Src.HookedToken]{ approve } := by sol_prove

/-! ## Refused by the import, one construct each -/

/-- info: 14 functions (5 diamond, 0 box, 0 skip, 9 specified): 9 elaborated, 0 skipped, 1 excluded, 4 unsupported
excluded codeLength: Gaps.sol:23: solidity.addressCode: Observes deployed bytecode/code size, including construction/deletion states, absent from the source interpreter.
unsupported bareValue: Gaps.sol:24: member access .look on a non-struct
unsupported bytesArgument: Gaps.sol:25: d has a narrow element, key or value: it is used through an index, `.length`, `.push`, `.pop` or `delete`, or whole where the same narrow positions are expected, not whole
unsupported bytesEvent: Gaps.sol:26: d has a narrow element, key or value: it is used through an index, `.length`, `.push`, `.pop` or `delete`, or whole where the same narrow positions are expected, not whole
unsupported maxClause: Gaps.sol:43: solidity.specificationSyntax: <input>:1:22: expected ';' -/
#guard_msgs in #eval IO.println (Frontend.ImportRow.summary Src.Gaps.report)
/-- info: 1 functions (1 diamond, 0 box, 0 skip): 0 elaborated, 0 skipped, 0 excluded, 1 unsupported
unsupported constructor: Gaps.sol:13: name_ has a narrow element, key or value: it is used through an index, `.length`, `.push`, `.pop` or `delete`, or whole where the same narrow positions are expected, not whole -/
#guard_msgs in #eval IO.println (Frontend.ImportRow.summary Src.GapsConstructor.report)

/-! ## Not closed by the automation (`fail_if_success`); a final `sol_spec` does close the goal -/

/-- Neither tactic: `assignable \nothing` on an empty function of a contract with a `string`; a
frame over both keys at once, which `authorizeOperator` has as two clauses. -/
example : True := by
  fail_if_success (have : ⊢ spec[Src.Gaps]{ stringFrame } := by sol_prove)
  fail_if_success (have : ⊨ᶠ spec[Src.Gaps]{ stringFrame } := by sol_spec)
  fail_if_success (have : ⊢ spec[Src.Gaps]{ pairFrame } := by sol_prove)
  fail_if_success (have : ⊨ᶠ spec[Src.Gaps]{ pairFrame } := by sol_spec)
  trivial
/-- `if (a == address(0) || b == address(0)) revert();` leaves `b != address(0)`. -/
example : ⊨ᶠ spec[Src.Gaps]{ either } := by
  fail_if_success (sol_prove; done)
  sol_spec
/-- `supply == \old(supply)` of an empty function with an unused `bytes calldata` parameter. -/
example : ⊨ᶠ spec[Src.Gaps]{ bytesUnused } := by
  fail_if_success (sol_prove; done)
  sol_spec
/-- `if (b < a) revert(); unchecked { balance[from] = b - a; }` covers `a`, and debits
exactly `a`. -/
example : ⊨ᶠ spec[Src.Gaps]{ covered } := by
  fail_if_success (sol_prove; done)
  sol_spec
/-- The exact debit. -/
example : ⊨ᶠ spec[Src.Gaps]{ debit } := by
  fail_if_success (sol_prove; done)
  sol_spec
/-- The debit behind a registry query and a hook. `sol_spec` exhausts the standard budget too
(measured, not checked here). -/
example : True := by
  fail_if_success (have : ⊢ spec[Src.Gaps]{ hookedDebit } := by sol_prove)
  trivial

/-! ## Exact clauses do not survive a re-entrant hook -/

/-- `ensures supply == \old(supply)` of a function that only calls a hook, on the reading of `⊢`,
where the callee leaves this contract's storage alone. -/
theorem hook_plain : ⊢ spec[Src.Gaps]{ hook } := by sol_prove
abbrev supplyAt : SRef Src.Gaps (.prim .uint) := .ofRoot "supply" rfl
/-- The storage a callee leaves that re-enters by `bump()`, which is `supply = 1;`. -/
def one : Storage Src.Gaps :=
  match Prog.run (State.init Src.Gaps) sumCall[Src.Gaps]{ bump } with
  | .ok o => o.st.storage
  | .error _ => Storage.init _
/-- A hook at address 7. -/
def before : State Src.Gaps [.old, .val .uint] :=
  (State.init Src.Gaps).withEnv (Storage.init Src.Gaps, (⟨7, by decide⟩ : Word), ())
/-- **The clause of `hook_plain` fails if the hook re-enters by `bump()`**: the supply is 0
before the call and 1 after it. So the exact clauses are about hooks that do not re-enter. -/
theorem hook_reentered : Reaches (callee fun _ => True) before sumCall[Src.Gaps]{ hook }
    fun t => readWord before.storage supplyAt = 0 ∧ readWord t.storage supplyAt = 1 := by
  refine Reaches.inline rfl (Reaches.cons (.tryOk (st := one) (nt := []) (sb := ⟨0, rfl⟩) (vs := [])
    (rest := []) (r := show TEnv Src.Gaps _ [] from ()) ?_ ?_ rfl .nil nofun) ?_) <;> try trivial
  refine Reaches.nil fun v hv => Reaches.nil ⟨by decide +kernel, ?_⟩
  rw [hv]; decide +kernel
/-- info: 'Solidity.Examples.Stress.HookedToken.hook_reentered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hook_reentered
end Solidity.Examples.Stress.HookedToken

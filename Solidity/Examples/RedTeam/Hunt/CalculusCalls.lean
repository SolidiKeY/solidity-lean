import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.DecideComplete
import Solidity.Calculus.SurfaceSpec
import Solidity.Calculus.Surface
import Solidity.Calculus.Closers
import Solidity.Calculus.CallbackDerive

/-! # Red-team hunt: the call rules (internal and external calls, callbacks, value transfer)

Six defects. Sections 1 to 5 each prove a claim that is false of the EVM; section 6 proves
obligations whose joint reading is false. The other theorems are controls. Outside source for every
one: the same program written as Solidity, compiled by solc 0.8.38 (legacy and viaIR, no optimizer,
Osaka) and run in EthereumJS; the observed values are in the docstrings. Nothing here is fixed, and
none is in the red-team catalogue; related records are cited per section. -/

namespace Solidity.Examples.RedTeam.Hunt.CalculusCalls

/-! ## 1 · A value call to the contract itself succeeds without funds

**Culprit.** `elabValueCallWith` (`Solidity/Syntax/Elab/Stmt.lean`) turns
`payable(this).call{value: v}("")` into a `try` of the contract's `receive`; neither it nor
`TRun.tryCall` compares `v` with `address(this).balance`. `State.canPay` (`Semantics/Run.lean`)
says "A self-payment still needs funding", which the `try` path never asks. `docs/semantic-gaps.md`
lists "a value call to `this` runs `receive`" as closed and does not mention funding.

**EVM.** `CALL` with a value above the caller's balance fails before any code runs (Yellow Paper,
Appendix H, `CALL`). Observed at balance `0`: `ok == false`, `n == 0`.

**Smallest fix.** Guard the `try` branch of `elabValueCallWith` by `v <= address(this).balance`,
with `ok = false` otherwise. -/

namespace SelfCallUnfunded

def K : Contract := contract!{
  uint n;
  function receive() { n = 1; }
}

section
local instance : InContract := ⟨K⟩
open scoped Scoped

/-- From an empty balance, sending `5` to oneself succeeds and runs `receive`. -/
theorem unfunded_succeeds : ⊢ dl!{ address(this).balance == 0 →
    [ (bool ok, ) = payable(this).call{value: 5}(""); ] (ok == true && n == 1) } := by sol_prove

/-- The same under the callback reading, which the testing API uses. -/
theorem unfunded_succeeds_callback : ValidT .noCallback dl!{ address(this).balance == 0 →
    [ (bool ok, ) = payable(this).call{value: 5}(""); ] (ok == true && n == 1) } := by sol_prove

end

/-- The contract without a `receive`. -/
def Bare : Contract := contract!{ uint n; }

section
local instance : InContract := ⟨Bare⟩

/-- Deployed at `7` with no funds and no `receive`, the run refuses the same call. A control for the
funding check only: on the EVM this contract refuses the call when funded too. -/
theorem bare_refuses :
    (Prog.run { State.init Bare with tx := { selfAddress := ⟨7, rfl⟩ } }
      (sol{ (bool ok, ) = payable(this).call{value: 5}(""); assert(ok); })).halt? =
      some .panic := by decide +kernel

end
end SelfCallUnfunded

/-! ## 2 · `send` and `transfer` to the contract itself skip its `receive`

**Culprit.** `Stmt.send` with `full := false` and `Stmt.transfer` only book the payment
(`TRun.send`, `TRun.transfer`, `pay(sadr, se)` in the rules); the receiver `this` is not routed
through `receive` as the full-gas call is.

**EVM.** `receive` runs with the 2300-gas stipend. That is too little for an `SSTORE` (EIP-2200)
but enough for a `TSTORE` (100 gas, EIP-1153), so a transient write is seen. Observed with a
funded contract: `t == 1` after both, and `send` returns `true`.

**Limits of the claim.** `docs/options.md` O1 sets stipend-payment callbacks aside. This is no
foreign callee, though: the body is the contract's own, O8 says self-calls execute, and the import
registers the `receive`. The testing API answers `proved` for `send(0)` followed by
`assert(t == 0)`. The Source semantics has a rule for this case (`docs/solidity-scope.md`, EVM Q3;
`Solidity/Stipend/Rule.lean`); the calculus has none.

**Smallest fix.** Refuse a stipend payment whose receiver may be `this` where the contract's
`receive` (or payable `fallback`) writes transient state, itself or through a call. Running the body
as the full call does would be wrong: a body that does not fit the stipend must fail. -/

namespace SelfStipend

def K : Contract := contract!{
  uint transient t;
  function receive() { t = 1; }
}
local instance : InContract := ⟨K⟩
open scoped Scoped

theorem transfer_skips_receive :
    ⊢ dl!{ t == 0 → [ payable(this).transfer(1); ] t == 0 } := by sol_prove

theorem send_skips_receive :
    ⊢ dl!{ t == 0 → [ bool ok = payable(this).send(1); ] t == 0 } := by sol_prove

/-- The full-gas call of the same contract does run the `receive`. -/
theorem call_runs_receive :
    ⊢ dl!{ t == 0 → [ (bool ok, ) = payable(this).call{value: 0}(""); ] t == 1 } := by sol_prove

end SelfStipend

/-! ## 3 · A constructor's value call to the contract runs its `receive`

**Culprit.** `elabValueCallWith` does not ask whether the constructor is being elaborated.
`Solidity/Examples/RedTeam/Source/ConstructorSelfPayment.lean` records the same cause (no code yet)
for the Source semantics, with another symptom.

**EVM.** The code is stored only when creation ends, so during the constructor a `CALL` to
`address(this)` reaches an account without code: it succeeds and runs nothing (Solidity docs,
"External Function Calls": `this` cannot be called in the constructor, "as the actual contract has
not been created yet"). Observed: `ok == true`, `n == 0`.
The testing API answers `proved` for a constructor with `ensures n == 1`.

**Smallest fix.** In a constructor, and in every function inlined from it, elaborate a self value
call as the plain payment (no body); a typed `this.g()` there always reverts (`extcodesize` check,
or decoding of empty return data), and may be refused. -/

namespace CtorSelfCall

def K : Contract := contract!{
  uint n;
  constructor() { (bool ok, ) = payable(this).call{value: 0}(""); }
  function receive() { n = 1; }
}
local instance : InContract := ⟨K⟩
open scoped Scoped

theorem ctor_runs_receive : ⊢ dl!{ [ constructor(); ] n == 1 } := by sol_prove

end CtorSelfCall

/-! ## 4 · A self-call whose callee is not resolved keeps the storage

**Culprit.** `trySelfBodyWith` and `receiveSelfBodyWith` (`Solidity/Syntax/Elab/Stmt.lean`) return
`none` when they cannot inline the callee: declared after the caller, returning a reference,
recursive through `this`, a `receive` with a modifier. `elabValueCallWith` itself makes a plain
`Stmt.send` when no `receive` is declared, also if there is a `fallback`. The caller then takes the
foreign-callee reading silently, whose success leaves the storage as it was, also when the receiver
is the contract.

**EVM.** The callee runs. Observed after each program below: `later` `1`, `reference` `1`,
`recursive` `0`, `fallback` `1`, `modified` `1`, where the model proves `0`, `0`, `1`, `0`, `0`.

**Limits of the claim.** This is the deterministic reading `⊢`/`⊨ᶠ` of `contract!`. The import
orders the callees of `this.g` first, and the callback reading of the testing API havocs the
storage: it leaves the first four `pending` and refuses the last (`solidity.selfPayment`).
That a call keeps the storage is a recorded gap for foreign callees and for a contract without a
`receive` (O1; `docs/solkey-migration.md`; `spec_callKeepsStorageUnsound`), and the docstring of
`trySelfBodyWith` states its restriction. New here: the callee is a member of the same contract.

**Smallest fix.** Throw instead of falling back where the callee is a member of the contract, and
where the receiver is not known, owe `a != address(this)` as a proof obligation (a `require` would
not do: a box accepts the state in which it fails). -/

namespace SelfCallUnresolved

def Later : Contract := contract!{
  uint n;
  function f() public { n = 0; try this.g() { } catch { revert(); } }
  function g() public { n = 1; }
}

def Reference : Contract := contract!{
  uint n;
  function g() public returns (uint[] memory r) { n = 1; }
  function f() public { n = 0; try this.g() { } catch { revert(); } }
}

def Recursive : Contract := contract!{
  uint n;
  function f(uint k) public { n = k; if (k > 0) { try this.f(k - 1) { } catch { revert(); } } }
}

def Fallback : Contract := contract!{
  uint n;
  function fallback() { n = 1; }
}

def Modified : Contract := contract!{
  uint n;
  modifier m() { _; }
  function receive() m { n = 1; }
}

open scoped Scoped

section
local instance : InContract := ⟨Later⟩
theorem later_keeps : ⊢ dl!{ [ f(); ] n == 0 } := by sol_prove
end

section
local instance : InContract := ⟨Reference⟩
theorem reference_keeps : ⊢ dl!{ [ f(); ] n == 0 } := by sol_prove
end

section
local instance : InContract := ⟨Recursive⟩
theorem recursive_keeps : ⊢ dl!{ [ f(1); ] n == 1 } := by sol_prove
end

section
local instance : InContract := ⟨Fallback⟩
theorem fallback_keeps :
    ⊢ dl!{ n == 0 → [ (bool ok, ) = payable(this).call{value: 0}(""); ] n == 0 } := by sol_prove
end

section
local instance : InContract := ⟨Modified⟩
theorem modified_keeps :
    ⊢ dl!{ n == 0 → [ (bool ok, ) = payable(this).call{value: 0}(""); ] n == 0 } := by sol_prove
end

end SelfCallUnresolved

/-! ## 5 · A `private` function is reached through an external self-call

**Culprit.** `contract!` drops a function's visibility (`attrKeywords`,
`Solidity/Syntax/Contract.lean`), and `fnExternalEntry` (`Syntax/Elab/Values.lean`) accepts every
native function (one with no `sourceDecl`), `internal` ones too. Related, on dropped visibility:
`Solidity/Examples/RedTeam/Calculus/NotationInternalMsgValue.lean`.

**EVM.** `I(address(this)).g()` type-checks against an interface `I`; the dispatcher of a contract
whose `g` is `private` has no such selector, so the call reverts and the `catch` runs. Observed:
`n == 0`. The import records the visibility, and the testing API leaves it `pending`.

**Smallest fix.** Record the visibility `contract!` parses in a new field of `FunDecl`, and let
`fnExternalEntry` read it. -/

namespace SelfCallPrivate

def K : Contract := contract!{
  uint n;
  function g() private { n = 1; }
}
local instance : InContract := ⟨K⟩
open scoped Scoped

theorem private_runs :
    ⊢ dl!{ n == 0 → [ try I(address(this)).g() { } catch { }; ] n == 1 } := by sol_prove

end SelfCallPrivate

/-! ## 6 · An invariant over `msg.sender` is assumed for every sender

**Culprit.** `specPiecesWithContextV1` (`Solidity/Calculus/SurfaceSpec.lean`) reads an invariant in
the current transaction's environment, so "assumed and owed" is per sender: `g` owes
`b[msg.sender] == 0` for its own sender only, and the next caller, or a callback resuming in `cb`
(`StateInv.at`, `Semantics/Callback.lean`), is given it for another. The arguments of SolKey's
`CInv(storage, net)` do not include the sender. `g_keeps` and `get_spec` are true as stated and
wrong only when read together as "the invariant always holds"; `cb_spec` is false by itself.

**EVM.** `A` calls `g(B)`, then `B` calls `get()`: `Panic(0x01)`. `B` calls `cb(A)`, and `A`
re-enters with `g(B)` when called: `Panic(0x01)`. The testing API answers `proved` for `g`, `get`
and `cb`.

**Smallest fix.** Refuse `msg.sender` in a contract's `invariant` clause (not in `requires` or
`ensures`), and by the same argument, not run here, `msg.value` and `block.timestamp`;
`\forall address a` says what is meant. -/

namespace SenderInvariant

def K : Contract := contract!{
  mapping(address => uint) b;
  invariant b[msg.sender] == 0;
  function g(address a) public { require(a != msg.sender); b[a] = 1; }
  function get() public { assert(b[msg.sender] == 0); }
  function cb(address a) public {
    (bool ok, ) = payable(a).call{value: 0}("");
    assert(b[msg.sender] == 0);
  }
}
local instance : InContract := ⟨K⟩
open scoped Scoped

def inv : Invariant K := ⟨dl!{ b[msg.sender] == 0 }, rfl⟩

theorem g_keeps : ⊢ spec!{ g } := by sol_prove

theorem get_spec : ⊢ spec!{ get } := by sol_prove

/-- With callbacks: the callee may re-enter, and `b[msg.sender] == 0` is assumed when it returns. -/
theorem cb_spec : ValidC inv spec!{ cb } := by sol_prove

/-- In the model too, `g(a)` leaves the invariant broken for the sender `a`. -/
theorem g_breaks_other : ⊢ dl!{ [ g(a); ] b[a] == 1 } := by sol_prove

end SenderInvariant

/-- Every witness of this file, so that one axiom pin covers them all. -/
def witnesses : List (Σ' p : Prop, p) :=
  [⟨_, @SelfCallUnfunded.unfunded_succeeds⟩,
   ⟨_, @SelfCallUnfunded.unfunded_succeeds_callback⟩,
   ⟨_, @SelfCallUnfunded.bare_refuses⟩,
   ⟨_, @SelfStipend.transfer_skips_receive⟩,
   ⟨_, @SelfStipend.send_skips_receive⟩,
   ⟨_, @SelfStipend.call_runs_receive⟩,
   ⟨_, @CtorSelfCall.ctor_runs_receive⟩,
   ⟨_, @SelfCallUnresolved.later_keeps⟩,
   ⟨_, @SelfCallUnresolved.reference_keeps⟩,
   ⟨_, @SelfCallUnresolved.recursive_keeps⟩,
   ⟨_, @SelfCallUnresolved.fallback_keeps⟩,
   ⟨_, @SelfCallUnresolved.modified_keeps⟩,
   ⟨_, @SelfCallPrivate.private_runs⟩,
   ⟨_, @SenderInvariant.g_keeps⟩,
   ⟨_, @SenderInvariant.get_spec⟩,
   ⟨_, @SenderInvariant.cb_spec⟩,
   ⟨_, @SenderInvariant.g_breaks_other⟩]

/--
info: 'Solidity.Examples.RedTeam.Hunt.CalculusCalls.witnesses' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms witnesses

end Solidity.Examples.RedTeam.Hunt.CalculusCalls

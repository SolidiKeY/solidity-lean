import Solidity.Calculus.CallbackDerive
import Solidity.Calculus.Closers
import Solidity.Calculus.PaymentWitness
import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.Surface
import Solidity.Examples.RedTeam.Source.Run
import Solidity.Semantics.ExternalReturnBytes

/-!
# Red-team hunt: low-level calls and returned data

Two defects (`Static`, `Twice`); the other sections refute an attack or record a refusal. The EVM
values named below come from runs outside Lean: solc 0.8.38, legacy and via-IR, optimizer off, on
`@ethereumjs/evm` (Osaka). Nothing is repaired here.

## (5) A static call of the contract itself keeps its callee's write (`Static`, defect)

**Claim.** `docs/correctness.md`: the call type does not encode static calls, "so view calls
conservatively get callback semantics". **Culprit.** That is not conservative for a self-call:
`TRun.tryCall` (`Semantics/Run.lean`) runs the callee's body whatever the interface says of it.
`ExtCall.mode` is there, but "the semantics and the rules do not read" it (`Syntax/Scoped.lean`).

**Outside source.** For `interface V { function g() external view; }`, solc compiles
`V(address(this)).g()` to a `STATICCALL`; the body `x = 1;` halts there (EIP-214) and the `catch`
runs: the EVM returns `2` from `viaView`, `11` from `direct`.

**Witness.** `kept` and `kept_noCallback` derive that the write stays. The DSL has no interface
declarations, so its text does not say `view`. The solc import drops the mutability: on
2026-12-25 `scripts/test-solidity.mjs` (solc 0.8.34) answered `proved` for `viaView` ending in
`assert(r == 1 && x == 1)`. The repository's source semantics gives the EVM's answer (`source_runs`).
**Suggested fix.** Record the mode at the import and refuse a static self-call whose body is not
`Prog.within .view`.

## (1) Two equal payments get the same answer (`Twice`, defect of the run, not of the rules)

**Claim.** `[ bool p = (187).send(1); bool q = (187).send(1); ] p == q`, given funds for both.
**Culprit.** `State.canPay` asks the transaction's table under `sendKey addr amt`, so equal payments
share an answer. `InvocationId` (`Syntax/Scoped.lean`) records this for typed calls; a `send` has no
such field. **Outside source.** A payee with
`receive() external payable { require(address(this).balance <= 1); }` accepts the first and refuses
the second: the EVM returns `(true, false)`.

**Witness.** `same_answer_valid` and `same_answer_noCallback`: the claim is valid in the plain and in
the `noCallback` reading. No derivation is known: the box rule for `send` splits on the answer each
time, and `sol_prove` leaves the claim open. **Suggested fix.** Let the answer depend on
the call site or on the calls made before.

## Attacks refuted, and refusals

* (1) An ignored `false`: that the payment was made is refuted (`Ignored.paid_refuted`); that the
  caller goes on is derivable (`Ignored.goes_on`).
* (2) After a failed payment, storage and balance are as before, for `send` and, with callbacks, for
  the value call (`Failed`); a successful `send` to another address debits the amount.
* (3) An address with no recorded answer is paid exactly when the caller has the funds (`NoCode`),
  as an account without code is on the EVM. The model has no notion of code at such an address.
* (4) The bytes a low-level call returns cannot be bound (`refusals`). For a typed call, empty or short data
  reverts and surplus bytes are ignored (`Returned.short`, `Returned.surplus`); the revert is the
  caller's, not a `catch` (`Returned.caller`). The EVM agrees on all three.
* (6) `delegatecall`, `staticcall`, a `call` with data or without `{value: …}` are refused by the DSL
  (`refusals`), and `call`, `staticcall` and `delegatecall` by the source resolver (`source_excluded`).
* (7) That the callee cannot change `x` before the caller's next write is refuted with callbacks
  (`Reentry.unchanged_refuted`). The plain calculus derives it (`Reentry.unchanged_plain`), as
  `docs/options.md` O1 says: "Deterministic validity assumes all callbacks away". The write
  after the call wins in both readings (`Reentry.later_write`).
-/

namespace Solidity.HuntLowLevelCalls

open Semantics

def P : Contract := contract!{
  uint x;
  function g() external { x = 1; }
  function z() external { x = 0; }
}

local instance : InContract := ⟨P⟩
open scoped Scoped

abbrev payee : PrimTy.uint.Denote := ⟨187, rfl⟩
abbrev one : PrimTy.uint.Denote := ⟨1, rfl⟩

/-! ## (5) A static call whose callee writes -/
namespace Static

/-- `g` writes `1`, the call succeeds and the write is seen. -/
def claim : Fml P [] := dl!{ [ x = 0; uint r = 0;
    try I(address(this)).g() { r = 1; } catch { r = 2; }; uint y = x; ] (r == 1 && y == 1) }

/-- Actual: derivable, whatever mutability `I` declares for `g`. -/
theorem kept : ⊢ claim := by sol_prove

/-- Actual: also in the reading that the testing API uses. -/
theorem kept_noCallback : ValidT .noCallback claim := by sol_prove

/-- `viaView` calls `g` through an interface that declares it `view`, `direct` as it is. -/
def src : String := "
interface V { function g() external view; }
contract C {
  uint x;
  function g() external { x = 1; }
  function viaView() external returns (uint) {
    x = 0; uint r = 0; try V(address(this)).g() { r = 1; } catch { r = 2; } return 10 * x + r; }
  function direct() external returns (uint) {
    x = 0; uint r = 0; try this.g() { r = 1; } catch { r = 2; } return 10 * x + r; }
}"

open Solidity.Examples.RedTeam.Source in
/-- The source semantics returns `2` (caught, `x == 0`) and `11`, as the EVM does. -/
def source_runs (p : Solidity.Roadmap.Pipeline) : Bool :=
  run p src "C" [⟨"viaView()", 0, []⟩, ⟨"direct()", 0, []⟩] == some [.success [], ret 2, ret 11]

#guard source_runs .legacy
#guard source_runs .viaIR

end Static

/-! ## (1) Two equal payments -/
namespace Twice

def claim : Fml P [] := dl!{ address(this).balance >= 2 →
    [ bool p = (187).send(1); bool q = (187).send(1); ] p == q }

/-- The state after one `send(1)`, without its local. -/
def sent (σ : State P []) : State P [] :=
  { σ with
    net := if σ.canPay payee one then (σ.pay payee 1).net else σ.net
    selfBalance := if σ.canPay payee one then (σ.pay payee 1).selfBalance else σ.selfBalance }

theorem same_answer (σ : State P []) (funds : 2 ≤ σ.selfBalance.1) :
    (sent σ).canPay payee one = σ.canPay payee one := by
  have range := σ.selfBalance.2
  simp only [PrimTy.inRange, decide_eq_true_eq] at range
  have left : one.1 ≤ (sent σ).selfBalance.1 := by
    show (1 : Int) ≤ _
    simp only [sent, State.pay]
    split
    · split
      · omega
      · rw [uintOfNat_val (by omega)]
        omega
    · omega
  have right : one.1 ≤ σ.selfBalance.1 := Int.le_trans (by decide) funds
  simp only [State.canPay, left, right]
  rfl

/-- Actual: the second payment is answered as the first. -/
theorem same_answer_valid : Fml.Valid claim := by
  intro σ funds
  have h : (some (decide ((2 : Int) ≤ σ.selfBalance.1)) : Option Bool) = some true := funds
  refine ⟨?_, nofun⟩
  show (some (σ.canPay payee one) : Option Bool) = some ((sent σ).canPay payee one)
  rw [same_answer σ (of_decide_eq_true (Option.some.inj h))]

/-- Actual: also under `noCallback`, where a `send` is the plain run. -/
theorem same_answer_noCallback : ValidT .noCallback claim :=
  fun σ => (holdsC_iff_holds claim rfl σ).2 (same_answer_valid σ)

end Twice

/-! ## (1) An ignored result -/
namespace Ignored

/-- Refuted attack: a contract that owns nothing has not paid. -/
theorem paid_refuted : ¬ Fml.Valid dl!{ [ uint b = address(this).balance;
    bool ok = (187).send(1); ] address(this).balance + 1 == b } := by
  intro h
  cases (h (State.init P)).1

/-- The caller goes on after a failed `send`. -/
theorem goes_on : ⊢ dl!{ [ x = 0; bool ok = (187).send(1); x = 3; ] x == 3 } := by sol_prove

end Ignored

/-! ## (2) Failure against success -/
namespace Failed

theorem send_keeps : ⊢ dl!{ [ x = 3; uint b = address(this).balance;
    bool ok = (187).send(1); ] (ok == false → x == 3 && address(this).balance == b) } := by sol_prove

theorem call_keeps : ValidT .noCallback dl!{ [ x = 3; uint b = address(this).balance;
    (bool ok, ) = (187).call{value: 1}(""); ]
    (ok == false → x == 3 && address(this).balance == b) } := by sol_prove

theorem success_debits : ⊢ dl!{ 187 != this → address(this).balance >= 1 →
    [ uint b = address(this).balance; bool ok = (187).send(1); ]
    (ok == true → address(this).balance + 1 == b) } := by sol_prove

end Failed

/-! ## (3) An address without code -/

/-- With no recorded answer, funds alone decide. -/
theorem NoCode.paid_iff_funded {C : Contract} {Γ : Ctx} (σ : State C Γ)
    (a v : PrimTy.uint.Denote) (h : lookupBy (sendKey a v) σ.tx.ext = none) :
    σ.canPay a v = decide (v.1 ≤ σ.selfBalance.1) := by
  simp [State.canPay, h]

/-! ## (4) Returned bytes -/
namespace Returned

open ExternalReturnBytes

/-- Empty or short data reverts, for any non-empty list of return variables. -/
theorem short {C : Contract} {H : HTy} {ρ : Ctx} (rets : Binders ρ) (p : PrimTy) (v : Var)
    (data : List UInt8) (h : data.length < (ρ.length + 1) * 32) :
    decode (C := C) (H := H) (rets.snoc p v) data = .error .revert := by
  simp only [decode, words, List.length_cons, if_neg (Nat.not_le.2 h)]
  rfl

theorem load_append (data extra : List UInt8) (a : Nat) (h : a + 32 ≤ data.length) :
    AbiEntry.load (data ++ extra) a = AbiEntry.load data a := by
  have same : ∀ (l : List Nat), (∀ i ∈ l, i < 32) → ∀ acc,
      l.foldl (fun acc i => acc * 256 + (AbiEntry.byteAt (data ++ extra) (a + i)).toNat) acc =
        l.foldl (fun acc i => acc * 256 + (AbiEntry.byteAt data (a + i)).toNat) acc := by
    intro l
    induction l with
    | nil => intros; rfl
    | cons i l ih =>
      intro small acc
      have hi : a + i < data.length := by have := small i (List.mem_cons_self ..); omega
      have : AbiEntry.byteAt (data ++ extra) (a + i) = AbiEntry.byteAt data (a + i) := by
        simp [AbiEntry.byteAt, List.getElem?_append_left hi]
      simp only [List.foldl_cons, this]
      exact ih (fun j hj => small j (List.mem_cons_of_mem _ hj)) _
  unfold AbiEntry.load
  rw [same _ (fun i hi => List.mem_range.1 hi)]

/-- Bytes after the words that are read change nothing. -/
theorem surplus {C : Contract} {H : HTy} {ρ : Ctx} (rets : Binders ρ) (data extra : List UInt8)
    (h : ρ.length * 32 ≤ data.length) :
    decode (C := C) (H := H) rets (data ++ extra) = decode rets data := by
  have : words ρ.length (data ++ extra) = words ρ.length data := by
    simp only [words, if_pos h, List.length_append, if_pos (Nat.le_trans h (Nat.le_add_right _ _))]
    refine congrArg Except.ok (List.map_congr_left fun i hi => Subtype.ext ?_)
    have := List.mem_range.1 hi
    simp only [wordAt, load_append data extra (i * 32) (by omega)]
  simp only [decode, this]

/-- `x` after `try I(187).f() returns (uint v) { x = v; } catch { x = 2; }` where the callee
succeeds with the words `ws`; `none` for a revert of the caller. -/
def caller (ws : List Word) : Option (SVal .uint) :=
  match Prog.run { State.init P with tx := { ext := [(⟨payee, "f", []⟩, .ok ws)] } }
      (sol{ try I(187).f() returns (uint v) { x = v; } catch { x = 2; } } : Prog P [] _) with
  | .ok o => some (o.st.storage.get (f := "x") rfl)
  | .error _ => none

/-- No word: the caller reverts and its `catch` does not run. A second word is ignored. -/
theorem caller_runs : caller [] = none ∧
    caller [⟨5, rfl⟩, ⟨6, rfl⟩] = some (.prim ⟨5, rfl⟩) := ⟨rfl, rfl⟩

end Returned

/-! ## (7) Reentry before the caller's next write -/
namespace Reentry

def claim : Fml P [] := dl!{ [ x = 1; (bool ok, ) = (187).call{value: 0}("");
    uint y = x; x = 0; ] y == 1 }

theorem unchanged_plain : ⊢ claim := by sol_prove

/-- The caller's state at the call. -/
def atCall : State P [.val .bool] :=
  match Prog.run (State.init P) (sol{ x = 1; bool ok; } : Prog P [] [.val .bool]) with
  | .ok o => o.st
  | .error _ => (State.init P).push (t := .val .bool) false

/-- The callee comes back with `x == 0`, as after calling `z()`. -/
theorem unchanged_refuted : ¬ ValidT .noCallback claim := by
  intro h
  have back := ExecS.sendResume (J := (Fml.tt : Fml P []).stateInv false) (σ := atCall)
    (pv := .here) (r := .simple (.lit 187 rfl)) (a := .simple (.lit 0 rfl)) (full := true)
    (o₁ := ⟨atCall.pay payee 0, List.prefix_refl _⟩)
    (st := Storage.init P) (nt := []) (sb := ⟨0, rfl⟩) rfl rfl trivial trivial
  cases h (State.init P) _
    (.cons (.det rfl) (.cons (.det rfl) (.cons back (.cons (.det rfl) (.cons (.det rfl) .nil))))) _
    .nil

/-- The write after the call is what remains, whatever the callee did. -/
theorem later_write : ValidT .noCallback dl!{ [ x = 1; (bool ok, ) = (187).call{value: 0}("");
    x = 0; ] x == 0 } := by sol_prove

end Reentry

/-! ## (4), (6) Refused forms -/

open Lean Elab Term Command in
/-- Whether the DSL accepts `stmt` as a program of `P`. -/
def accepts (stmt : String) : CommandElabM Bool := do
  match Parser.runParserCategory (← getEnv) `term s!"(sol[P]\{ {stmt} } : Prog P [] _)" with
  | .error _ => return false
  | .ok stx => liftTermElabM do
    try return !(← withoutErrToSorry (elabTermAndSynthesize stx none)).hasSorry
    catch _ => return false

open Lean Elab Command in
/-- The first two forms are the controls. -/
def refusals : CommandElabM Unit := do
  for (stmt, expected) in [
      ("(bool ok, ) = (187).call{value: 1}(\"\");", true),
      ("bool ok = (187).send(1);", true),
      ("(187).send(1);", false),
      ("(187).call{value: 1}(\"\");", false),
      ("(bool ok, bytes memory d) = (187).call{value: 1}(\"\");", false),
      ("(bool ok, ) = (187).call{value: 1}(\"ab\");", false),
      ("(bool ok, ) = (187).call(\"\");", false),
      ("(bool ok, ) = (187).staticcall(\"\");", false),
      ("(bool ok, ) = (187).delegatecall(\"\");", false)] do
    unless (← accepts stmt) == expected do throwError "{stmt}: expected accepted = {expected}"

run_cmd refusals

/-- The source resolver excludes the three members. -/
theorem source_excluded :
    Source.addressMemberStatus "call" = some (.excluded "lowLevelCall") ∧
    Source.addressMemberStatus "staticcall" = some (.excluded "lowLevelStaticcall") ∧
    Source.addressMemberStatus "delegatecall" = some (.excluded "delegatecall") := ⟨rfl, rfl, rfl⟩

open Lean Elab Command in
run_elab do
  let mut seen := 0
  for (target, info) in (← getEnv).constants.map₂.toList do
    if (info matches .thmInfo _) && (`Solidity.HuntLowLevelCalls).isPrefixOf target then
      seen := seen + 1
      let dependencies ← collectAxioms target
      unless dependencies.all (fun name =>
          [``propext, ``Classical.choice, ``Quot.sound].contains name) do
        throwError "unexpected logical dependencies for {target}: {dependencies}"
  unless 17 ≤ seen do throwError "only {seen} theorems checked"

end Solidity.HuntLowLevelCalls

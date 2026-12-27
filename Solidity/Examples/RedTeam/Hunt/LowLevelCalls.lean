import Solidity.Calculus.CallbackDerive
import Solidity.Calculus.Closers
import Solidity.Calculus.PaymentWitness
import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.Surface
import Solidity.Examples.RedTeam.Source.Run
import Solidity.Semantics.ExternalReturnBytes

/-!
# Red-team hunt: low-level calls and returned data

Two false facts of the EVM hold in the model (`Static`, `Twice`). The repository records the cause of
both; new are the derivation, the answer `proved` of the testing API, and the EVM runs. The other
sections refute an attack or record a refusal. The EVM values named below come from runs outside
Lean: solc 0.8.38, legacy and via-IR, optimizer off, on `@ethereumjs/evm` (Osaka). Nothing is
repaired here.

## (5) A static call of the contract itself keeps its callee's write (`Static`, derivable)

**Claim.** `docs/correctness.md`: "The call type does not encode static calls, so view calls
conservatively get callback semantics." **Culprit.** For a self-call that is not conservative:
`TRun.tryCall` (`Semantics/Run.lean`) runs the callee's body and does not read `ExtCall.mode`.
`legacy_static_self_success` (`Examples/Lowering/Total/ExecutionObservation/FrameStatic.lean`)
records this for a run; here the calculus derives the false result.

**Outside source.** For `interface V { function g() external view; }`, solc compiles
`V(address(this)).g()` to a `STATICCALL`; the body `x = 1;` halts there (EIP-214) and the `catch`
runs: the EVM returns `2` from `viaView`, `11` from `direct`.

**Witness.** `kept` and `kept_noCallback`, about a call whose mode is `.static`; `reached` shows that
the claim is not empty. The DSL cannot write that mode, so `claimIn` sets it. The solc import does
not set it either: on 2026-12-25 `scripts/test-solidity.mjs` (solc 0.8.34) answered `proved` for the
body of `viaView` followed by `assert(r == 1 && x == 1)`. The source semantics gives the EVM's
answer (`source_runs`). **Suggested fix.** Set the mode at the import, and refuse a static self-call
whose body is not `Prog.within .view`.

## (1) Two equal funded payments get the same answer (`Twice`, valid, no derivation known)

**Claim.** `[ bool p = (187).send(1); bool q = (187).send(1); ] p == q`, given funds for both.
**Culprit.** `State.canPay` looks both up under one key. The docstring of `TTx`
(`Semantics/State.lean`) says so: "two `send`s of one amount to one address, read the same entry".
**Outside source.** A payee with
`receive() external payable { require(address(this).balance <= 1); }` accepts the first and refuses
the second: the EVM returns `(true, false)`.

**Witness.** `same_answer_valid` and `same_answer_noCallback`: the claim is valid in the plain and in
the `noCallback` reading. The box rule for `send` splits on the answer each time, so the attempts with
`sol_prove` left the claim open. **Suggested fix.** Let the answer depend on the call site or on
the calls made before.

## Attacks refuted, and refusals

* (1) An ignored `false`: that the payment was made is refuted (`Ignored.paid_refuted`); the caller
  goes on whatever the answer (`Ignored.goes_on`, a diamond). The DSL refuses the bare statements
  `(187).send(1);` and `(187).call{value: 1}("");` (`refusals`).
* (2) After a failed payment, `x` and the balance are as before, and the payee's ledger entry is
  still 7 where it was 7, for `send` and, with callbacks, for the value call (`Failed`). A successful `send` to another address
  debits the balance; a successful value call is not covered, except by (7).
* (3) In the plain run a payment to an address with no recorded answer, which is how the model
  reads an address without code, succeeds exactly when it is funded (`NoCode.paid_iff_funded`), as on
  the EVM. The typed call of `Returned.caller`, with one `uint` return variable, reverts in the
  caller there (`Returned.caller_runs`).
* (4) The bytes a low-level call returns cannot be bound (`refusals`). In the byte decoder
  `ExternalReturnBytes.decode`, empty or short data reverts when there is a return variable, and
  surplus bytes are ignored (`Returned.short`, `Returned.surplus`). The typed run reads words, not
  bytes. For one caller, `Returned.caller`, with one `uint` return variable: on no word it reverts
  and its `catch` does not run, and a second word is ignored (`Returned.caller_runs`). The EVM does the same on empty, 1-byte and 96-byte answers to a `uint`.
* (6) `delegatecall`, `staticcall`, a `call` with data or without `{value: …}` are refused by the DSL
  (`refusals`), and `call`, `staticcall` and `delegatecall` by the source resolver (`source_excluded`).
* (7) That the callee cannot change `x` before the caller's next write is refuted with callbacks
  (`Reentry.unchanged_refuted`). The plain calculus derives it (`Reentry.unchanged_plain`), as
  `docs/options.md` O1 says: "Deterministic validity assumes all callbacks away." The write
  after the call remains, also with callbacks (`Reentry.later_write`).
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

/-- `x` after a run, or `none` where it halts. -/
def xAfter {Γ : Ctx} {H : HTy} : TRes (Out P H Γ) → Option (SVal .uint)
  | .ok o => some (o.st.storage.get (f := "x") rfl)
  | .error _ => none

/-! ## (5) A static call whose callee writes -/
namespace Static

/-- `g` writes `1`, the call succeeds and the write is seen; the DSL gives the call the mode `.call`,
for which this is true. -/
def text : Fml P [] := dl!{ [ x = 0; uint r = 0;
    try I(address(this)).g() { r = 1; } catch { r = 2; }; uint y = x; ] (r == 1 && y == 1) }

/-- A statement, its external call made in `mode`. -/
def stmtIn (mode : CallMode) {Γ Γ' : Ctx} : Stmt P Γ Γ' → Stmt P Γ Γ'
  | .tryCall c rets ok err code panic other sargs sbody self =>
    .tryCall { c with mode := mode } rets ok err code panic other sargs sbody self
  | s => s

def progIn (mode : CallMode) {Γ Γ' : Ctx} : Prog P Γ Γ' → Prog P Γ Γ'
  | .nil => .nil
  | .cons s Q => .cons (stmtIn mode s) (progIn mode Q)

/-- `text`, its call made in `mode`. -/
def claimIn (mode : CallMode) : Fml P [] := match text with
  | .modal m Q κ φ => .modal m (progIn mode Q) κ φ
  | φ => φ

/-- Actual: derivable for a `STATICCALL`, which on the EVM cannot write. -/
theorem kept : ⊢ claimIn .static := by sol_prove

/-- Actual: also in the reading that the testing API uses. -/
theorem kept_noCallback : ValidT .noCallback (claimIn .static) := by sol_prove

/-- The run of the static claim's program, deployed at `7`, ends with `x == 1`. -/
theorem reached : (match claimIn .static with
    | .modal _ Q _ _ => xAfter (Prog.runR Q
        { State.init P with tx := { selfAddress := ⟨7, rfl⟩ } })
    | _ => none) = some (.prim ⟨1, rfl⟩) := by decide +kernel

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

/-- Actual: with a balance of at least 2, the second payment is answered as the first. -/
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

/-- The caller goes on, also after a failed `send`: the diamond rules out a revert. -/
theorem goes_on : ⊢ dl!{ ⟨ x = 0; bool ok = (187).send(1); x = 3; ⟩ x == 3 } := by sol_prove

end Ignored

/-! ## (2) Failure against success -/
namespace Failed

theorem send_keeps : ⊢ dl!{ [ x = 3; uint b = address(this).balance;
    bool ok = (187).send(1); ] (ok == false → x == 3 && address(this).balance == b) } := by sol_prove

theorem call_keeps : ValidT .noCallback dl!{ [ x = 3; uint b = address(this).balance;
    (bool ok, ) = (187).call{value: 1}(""); ]
    (ok == false → x == 3 && address(this).balance == b) } := by sol_prove

theorem send_keeps_ledger : ⊢ dl!{ net(187) = 7 → [ bool ok = (187).send(1); ]
    (ok = false → net(187) = 7) } := by sol_prove

theorem call_keeps_ledger : ValidT .noCallback dl!{ net(187) = 7 →
    [ (bool ok, ) = (187).call{value: 1}(""); ] (ok = false → net(187) = 7) } := by sol_prove

theorem success_debits : ⊢ dl!{ 187 != this → address(this).balance >= 1 →
    [ uint b = address(this).balance; bool ok = (187).send(1); ]
    (ok == true → address(this).balance + 1 == b) } := by sol_prove

end Failed

/-! ## (3) An address without code -/

/-- In the plain run, with no recorded answer, funds alone decide. -/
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

/-- What `try I(187).f() returns (uint v) { x = v; } catch { x = 2; }` leaves in `x`, or how it
halts, where the transaction records the answers `ext`. -/
def caller (ext : List (ExtKey × ExtResult)) : Except THalt (SVal .uint) :=
  match Prog.run { State.init P with tx := { ext := ext } }
      (sol{ try I(187).f() returns (uint v) { x = v; } catch { x = 2; } } : Prog P [] _) with
  | .ok o => .ok (o.st.storage.get (f := "x") rfl)
  | .error e => .error e

/-- No recorded answer, and an answer of no word: `caller` reverts and its `catch` does not run.
A second word is ignored, as `caller` binds one `uint`. -/
theorem caller_runs : caller [] = .error .revert ∧
    caller [(⟨payee, "f", []⟩, .ok [])] = .error .revert ∧
    caller [(⟨payee, "f", []⟩, .ok [⟨5, rfl⟩, ⟨6, rfl⟩])] = .ok (.prim ⟨5, rfl⟩) := ⟨rfl, rfl, rfl⟩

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
/- The axioms of every theorem of this file, collected in one traversal. -/
run_elab do
  let env ← getEnv
  let targets := env.constants.map₂.toList.filterMap fun (target, info) =>
    if (info matches .thmInfo _) && (`Solidity.HuntLowLevelCalls).isPrefixOf target then
      some target else none
  for name in [``Static.kept_noCallback, ``Twice.same_answer_noCallback, ``Reentry.later_write] do
    unless targets.contains name do throwError "{name} is not checked"
  let (_, found) := ((targets.forM CollectAxioms.collect).run env).run {}
  for name in found.axioms do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains name do
      throwError "unexpected logical dependency: {name}"

end Solidity.HuntLowLevelCalls

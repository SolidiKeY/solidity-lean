import Solidity.Backend.CompilerEndpoint
import Solidity.Backend.Passes.SourceCallProducerV2Controls
import Solidity.Backend.WorldCalls.SelfControls
import Solidity.Lowering.Readonly.CaptureFailureControls
import Solidity.Lowering.Readonly.ResumeControls
import Solidity.Precompiles.Basic
import Solidity.Syntax.Splice
import Solidity.Yul.World.Adapters

/-!
# Compiled-call hunt: a typed call to a precompile, and eight more points

solc 0.8.38 is the outside source throughout: legacy and via-IR give the same outcomes, optimizer
off, run on `@ethereumjs/evm` (Osaka).

## Finding: a typed call to a precompile reverts (`Precompile`)

**Claim.** A precompile address follows its EVM definition: decision D22 and R33
(`docs/feature-work/roadmap-g03-ledger.md`, `roadmap-g04-restrictions.md`). The ledger records that
`ContractWorld` misses it; neither it nor `docs/solc-alignment.md` records the Source evaluator.

**Culprit.** `Solidity/Source/Eval.lean:846` checks for code before every typed call, whatever the
callee declares; `:1198` does so for `try`. solc leaves the check out when a result is declared,
since the length check on the returned data covers it. Precompiles have no code
(`SessionEnv.Allowed`), so `C(address(2)).g()` reverts in every allowed environment. In solc's code
it returns `sha256` of the calldata. Without the check the result would still be wrong: an allowed
environment answers an account without code with no data (`SessionEnv.CodelessSucceeds`).

**Witness.** `source_reverts` is the Source outcome, `precompile_answers` and `answer_decodes` give
the word that solc's code returned. The checked compiler refuses typed calls (`inFrag`), so no
accepted program has this result, and `compilerEndpointCorrect` is untouched.

**Suggested fix.** Answer a call to a precompile address with `Fixed.precompile`, before the code
check; until then, record the deviation in `docs/solc-alignment.md`.

## The eight points

`Compiler.compile` accepts `transfer` and refuses `try` and `send` (`calls_refused`). For typed
calls, `Emitted` is about the emitter `SourceCallProducerV2`, `Model` about the Source evaluator and
`World` about the Yul world.

| Point | solc's rule | Here |
|---|---|---|
| 1 no code | typed call reverts empty; `transfer` succeeds | `Model.no_code`, `Payment.moved`; with a result it reverts empty too, also at a precompile, where solc decodes the answer: the finding |
| 2 length | under 32 bytes reverts empty; extra bytes are ignored | `Emitted.whole_reply`, `Model.short_result`, `Model.long_result` |
| 3 `bool` | a word other than 0 and 1 reverts empty | `Model.bool_rejects` for the word decoder; `Model.bool_result` for returned data, on four words |
| 4 failure | writes and value undone, reason passed on | `Payment.refused`, `Model.failed_call` |
| 5 balance | `transfer` reverts empty; the callee does not run | `Payment.overspent`, `Emitted.unfunded`, `Model.overspent` |
| 6 self call | a value read before is kept, a later read sees the write | `Payment.own`, `SourceCallPhase.caller_locals` (`Solidity/Lowering/V08/`); limit below |
| 7 second call | the buffer is the last call's | `Emitted.second_reply`, `World.second_data` |
| 8 static | the write fails, the typed call reverts empty | `Model.static_write`; `World.static_child` for the flag; limit below |

**Limits.** The second makes an accepted run differ from solc. The machines run no callee (`Solidity/Evm/Machine.lean`, "the recipient's
code is not run"; R33 in `docs/feature-work/roadmap-g04-restrictions.md`):
* the emitted code of a self call keeps storage (`Emitted.self_call_effect`);
* an accepted `t = 1; to.transfer(1); r = t;` with transient `t` leaves `r = 1`
  (`Payment.stipend_reads_one`), where solc's code left 9 with a recipient that calls back within
  the stipend;
* the emitter gives a `view` call the code of any other (`Emitted.mode_ignored`), which its own list
  of limits does not say;
* `Evm.Out.revert` holds no reason and no state, so `Payment.refused` and `Payment.overspent` show
  the revert alone.

Neighbours: `Model.failed_call` and `Model.kept_call` add the sent value to
`outside_revert_rolls_back` and `reentrant_callback` (`Solidity/Source/SemanticsExamples.lean`);
`Model.no_code` is `CaptureFailureControls.rejected_after_arguments` for a callee without results.
Not repeated here: `RedTeam/Backend/ShortErrorData.lean`, `RedTeam/Backend/TransientSstore.lean`,
`RedTeam/Source/ConstructorSelfPayment.lean`.
-/

namespace Solidity.HuntCompiledCalls

open Solidity.Roadmap (SessionEnv Word Bytes)

namespace Precompile

open Solidity.Source Solidity.Source.SemanticsExamples
open Solidity.Lowering.Readonly

/-- A session environment with any hashes, precompile answers and ledger. -/
def glob (fixed : Solidity.Roadmap.Fixed) (e : SessionEnv) : Glob EB :=
  { GB e.callee with fixed := fixed, balance0 := e.balance, hasCode := e.hasCode }

/-- The caller's local holds the address of the SHA-256 precompile. -/
def before : Locals EB.layout [.address false] × St EB := (.cons (.address (addr 2)) .nil, sB)

/-- Actual: `C(a).g()` at `a = address(2)` reverts with no data, in every allowed environment and
whatever `fixed` answers for the precompile. -/
theorem source_reverts (fixed : Solidity.Roadmap.Fixed) (e : SessionEnv) (allowed : e.Allowed) :
    (evalE (glob fixed e) FC 7 (.extCall ReceiverControls.target ResumeControls.dG
      ResumeControls.signature (lit 0) .nil)).run before = (.error (.revert []), before) :=
  CaptureFailures.code_rejected (glob fixed e) FC 6 ResumeControls.dG ResumeControls.signature
    ReceiverControls.target (lit 0) .nil (addr 2) 0 (by decide) .nil [] none
    before before before before before before (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
    (by
      show (!e.hasCode before.2.events (addr 2)) = true
      rw [allowed.2.1 _ (addr 2) 
        (show (Solidity.Roadmap.Evm.Precompile.ofAddress? 2).isSome = true by decide)]
      rfl)

/-- `g()`'s selector, the calldata of the solc run. -/
def input : Bytes := [0xe2, 0x17, 0x9b, 0x8e]

/-- The word solc's code returned for `C(address(2)).g()`. -/
def digest : Word :=
  ⟨0x5515f5be1146caca6cfd2ce63e05672e8e60094cf6b58dd585f92d3b48c79d33, by decide⟩

/-- Expected: SHA-256 of the calldata is one word, the one solc's code returned. -/
theorem precompile_answers :
    Solidity.Precompiles.sha256 input = some (wordBytes digest) := by decide +kernel

/-- Expected: the Source decoder takes that answer for the declared `uint256`. -/
theorem answer_decodes :
    (extReturn [uint] (.success (wordBytes digest)) : EM EB _ _).run before =
      (.ok (.val (.int digest.val (by decide))), before) := by rfl

end Precompile

namespace Payment

open Solidity.Evm

def C : Contract := contract!{ uint s; uint r; }

/-- `s` read before and after a payment of `5` to account `9`. -/
def P := (sol[C]{ uint to = 9; s = 1; uint x = s; to.transfer(5); r = x + s; } : Prog C [] _)

/-- The same with the contract's own address, `1`. -/
def Own := (sol[C]{ uint to = 1; s = 1; uint x = s; to.transfer(5); r = x + s; } : Prog C [] _)

/-- The contract at `1` holds `funds`. -/
def world (funds : Nat) : Machine :=
  Machine.init (fun a => if a = wmod 1 then funds else 0) (wmod 1)

/-- `s`, `r`, the contract's and account `9`'s balance after a success. -/
def left : Evm.Out → Option (Nat × Nat × Nat × Nat)
  | .ok m _ => match m.store (.root 0), m.store (.root 1) with
    | s, r => some (s, r, m.bal (wmod 1), m.bal (wmod 9))
  | _ => none

/-- The run of the code the checked compiler emits for `P`; `none` where it refuses `P`. -/
def compiled {C : Contract} {Γ : Ctx} (P : Prog C [] Γ) (m : Machine) : Option Evm.Out :=
  (Compiler.compile 0 (Frag.init []) P).map fun result => run result.code m

/-- (1) An account without code accepts: the value moves and the run goes on. -/
theorem moved : (compiled P (world 7)).bind left = some (1, 2, 2, 5) := by decide +kernel

/-- (4) A recipient that refuses reverts the whole run. -/
theorem refused : (compiled P { world 7 with accepts := fun _ _ => false }).map (·.isRevert) =
    some true := by
  decide +kernel

/-- (5) A payment above the balance reverts, though the recipient would accept it. -/
theorem overspent : (compiled P (world 4)).map (·.isRevert) = some true := by
  decide +kernel

/-- (6) A payment to the contract itself moves nothing and keeps storage. -/
theorem own : (compiled Own (world 7)).bind left = some (1, 2, 7, 0) := by decide +kernel

def Try := (sol[C]{ try I(7).get() returns (uint v) { r = v; } catch { r = 0; }; } : Prog C [] _)
def Send := (sol[C]{ uint to = 9; bool ok; ok = to.send(5); } : Prog C [] _)

/-- The compiler refuses a typed external call under `try`, and `send`. -/
theorem calls_refused : (Compiler.compile 0 (Frag.init []) Try).isNone = true ∧
    (Compiler.compile 0 (Frag.init []) Send).isNone = true := by decide +kernel

/-- `uint transient t; uint r;` -/
def T : Contract := { vars := [("t", .prim .uint), ("r", .prim .uint)], transientRoots := ["t"] }

def Stipend := (sol[T]{ uint to = 9; t = 1; to.transfer(1); r = t; } : Prog T [] _)

/-- The compiled run reads `t` back as `1`; solc's code read `9` when the recipient called back. -/
theorem stipend_reads_one : (compiled Stipend (world 7)).bind left = some (1, 1, 6, 1) := by
  decide +kernel

end Payment

namespace Emitted

open Solidity.Source Solidity.Source.SemanticsExamples Solidity.Evm
open Solidity.Lowering.Readonly Solidity.Backend.WorldCalls
open Solidity.Backend.Passes.SourceCallProducerV2

variable {E : Env} {Γ Γ' : RCtx} {dn dn' : DeclName} {ps rs ps' rs' : List STy}

/-- (2), (3) When the emitted call ends, the buffer holds the whole reply, of any length and content:
nothing is cut, padded or cleaned up to that point. -/
theorem whole_reply (i : InvocationFrame.Invocation E Γ dn ps rs) (o : Fin W) (m : MachineV2)
    (small : (input i).length < W) (funded : (amount i).1 ≤ m.base.bal m.base.self) :
    ∃ m', runV2 (code i o) m = .ok m' 0 ∧
      m'.returndata = m.reply (receiver i) (amount i) (input i) := by
  obtain ⟨m', run, _, _, _, ⟨_, data, _⟩ | ⟨poor, _⟩⟩ := call_run i o m small
  · exact ⟨m', run, data⟩
  · exact absurd funded (Nat.not_le_of_lt poor)

/-- (5) A call that sends more than the balance is not made: the buffer is empty, no call is
recorded and storage is kept. -/
theorem unfunded (i : InvocationFrame.Invocation E Γ dn ps rs) (o : Fin W) (m : MachineV2)
    (small : (input i).length < W) (poor : m.base.bal m.base.self < (amount i).1) :
    ∃ m', runV2 (code i o) m = .ok m' 0 ∧ m'.returndata = [] ∧ m'.calls = m.calls ∧
      m'.base.store = m.base.store := by
  obtain ⟨m', run, _, store, _, ⟨funded, _⟩ | ⟨_, data, calls⟩⟩ := call_run i o m small
  · exact absurd funded (Nat.not_le_of_lt poor)
  · exact ⟨m', run, data, calls, store⟩

/-- (7) After a second call, made without value, the buffer holds that call's reply only. -/
theorem second_reply (i : InvocationFrame.Invocation E Γ dn ps rs)
    (j : InvocationFrame.Invocation E Γ' dn' ps' rs') (o o' : Fin W) (m : MachineV2)
    (smallI : (input i).length < W) (smallJ : (input j).length < W) (free : (amount j).1 = 0) :
    ∃ m', runV2 (code i o ++ code j o') m = .ok m' 0 ∧
      m'.returndata = m.reply (receiver j) (amount j) (input j) := by
  obtain ⟨m₁, run₁, _, _, reply, _⟩ := call_run i o m smallI
  obtain ⟨m₂, run₂, data⟩ := whole_reply j o' m₁ smallJ (by rw [free]; exact Nat.zero_le _)
  exact ⟨m₂, by rw [runV2_append_ok run₁, run₂], by rw [data, reply]⟩

/-- (6) Limit: the Source self-call `cb()` changes `x` from `3` to `4`, and the emitted code keeps
storage on every machine, since the machine runs no callee. -/
theorem self_call_effect (o : Fin W) (m : MachineV2) :
    readX SelfControls.origin.after.2 = some 3 ∧ SelfControls.observed = some ([], some 4) ∧
      ∃ m', runV2 (code SelfControls.origin o) m = .ok m' 0 ∧ m'.base.store = m.base.store := by
  obtain ⟨m', run, _, store, _⟩ := call_run SelfControls.origin o m (by decide +kernel)
  exact ⟨by decide +kernel, SelfControls.ordinary_self_mutation, m', run, store⟩

/-- (8) Limit: the emitted model instructions do not depend on the call's mode. A `view` callee gets
the same `CALLIN` of `MachineV2` as any other, where solc emits `STATICCALL`; the emitter claims no
correspondence for a static refusal. -/
theorem mode_ignored (i j : InvocationFrame.Invocation E Γ dn ps rs) (o : Fin W)
    (same : i.captured = j.captured) : code i o = code j o := by
  simp only [code, operands, input, receiver, amount, same]

end Emitted

namespace Model

open Solidity.Source Solidity.Source.SemanticsExamples
open Solidity.Lowering.Readonly

/-- (1) `I(a).ping()`, with no declared result, at an address without code reverts with no data. -/
theorem no_code : (evalE CaptureFailureControls.noCode FC 7 (.extCall
      Solidity.Backend.Passes.SourceCallControls.target dPing dPing_sig (lit 0) .nil)).run
      Solidity.Backend.Passes.SourceCallControls.before =
    (.error (.revert []), Solidity.Backend.Passes.SourceCallControls.before) := by rfl

/-- (2) Less data than one declared word reverts with no data, for every type and state. -/
theorem short_result {E : Env} {Γ : RCtx} (τ : STy) (data : Bytes) (short : data.length < 32)
    (s : Locals E.layout Γ × St E) :
    (extReturn [τ] (.success data) : EM E Γ _).run s = (.error (.revert []), s) := by
  have cut : data.length < 32 * [τ].length := by simpa using short
  show (if data.length < 32 * [τ].length then _ else _ : EM E Γ _).run s = _
  rw [if_pos cut]
  rfl

def state : Locals EB.layout [] × St EB := (L0 EB, sB)

/-- (2) Of two returned words the first is the result. -/
theorem long_result : (extReturn [uint] (.success (wordBytes (word 1) ++ wordBytes (word 2))) :
    EM EB [] _).run state = (.ok (.val (.int 1 (by decide))), state) := by rfl

/-- The declared `bool` read from a returned word: its value, or the revert data. -/
def boolOf (w : Word) : Option (Bool ⊕ Bytes) :=
  match ((extReturn [.bool] (.success (wordBytes w)) : EM EB [] _).run state).1 with
  | .ok (.val (.bool b)) => some (.inl b)
  | .error (.revert data) => some (.inr data)
  | _ => none

/-- (3) The word decoder refuses every word but `0` and `1` for a `bool`, with no data. -/
theorem bool_rejects (D : Layout) (w : Nat) (h₀ : w ≠ 0) (h₁ : w ≠ 1) :
    decodeElemWord D w .bool = .error (.revert []) := by
  simp only [decodeElemWord, if_neg h₀, if_neg h₁]

/-- (3) Through the return data, on four words: `0` and `1` are read, `2` and `2^255` revert with no
data. -/
theorem bool_result : boolOf (word 0) = some (.inl false) ∧ boolOf (word 1) = some (.inl true) ∧
    boolOf (word 2) = some (.inr []) ∧ boolOf (word (2 ^ 255)) = some (.inr []) := by
  decide +kernel

/-- `C` holding `5`. -/
def funded : St EB :=
  { sB with ex := ⟨sB.ex.world.set thisC { acctC with balance := word 5 }, sB.ex.transient, []⟩ }

def balance (s : St EB) : Nat := (s.ex.world.accounts thisC).balance

/-- (4) A callee that calls back `cb()`, which writes `x`, then reverts with `[7]`: the reason is
the outcome, `x` and the sent value are back. -/
theorem failed_call :
    let r := runAt (fun n => callAddr (GB reenterThenRevert) FC n ext (word 3) (selOf "ping()") false)
      funded 30
    outcomeOf r = some (.revert [7]) ∧ readX r.2 = some 3 ∧ balance r.2 = 5 := by decide +kernel

/-- (4) Control: the same callee without the revert keeps the write and the value. -/
theorem kept_call :
    let r := runAt (fun n => callAddr (GB reenterOnce) FC n ext (word 3) (selOf "ping()") false)
      funded 30
    outcomeOf r = some (.success []) ∧ readX r.2 = some 4 ∧ balance r.2 = 2 := by decide +kernel

/-- (5) More value than the balance: the call fails with no data, and the callee is not asked. -/
theorem overspent :
    let r := runAt (fun n => callAddr (GB reenterOnce) FC n ext (word 6) (selOf "ping()") false)
      funded 30
    outcomeOf r = some (.revert []) ∧ readX r.2 = some 3 ∧ balance r.2 = 5 ∧ r.2.events = [] := by
  decide +kernel

/-- (8) `cb()` called statically reverts with no data at its write, and `x` is kept. -/
theorem static_write :
    let r := runAt (fun n => callAddr (GB answerOnly) FC n thisC (word 0) (selOf "cb()") true) sB 30
    outcomeOf r = some (.revert []) ∧ readX r.2 = some 3 := by decide +kernel

end Model

namespace World

open Solidity.Yul.World Solidity.Source
open Solidity.Roadmap (Address)

variable {D : Layout} {L T : Address → Source.SPath → STy}

/-- (7) After two calls the Yul world's return buffer is the second one's data. -/
theorem second_data (entry : ObservedEffects D L T) (f g : CallFrame) (a b : FrameAnswer D L T) :
    (finishObserved (finishObserved entry f a) g b).effects.returndata = returnData b.outcome :=
  complete_data _ _ _ _ _ _ _ _ _

/-- (8) A `STATICCALL` child is static whatever its parent, and carries no value. -/
theorem static_child (s : ExecState D L T) (p : CallFrame) (a : Address) (v : Word) (i : Bytes) :
    (childContext s p .staticcall a v i).static = true ∧
      (childContext s p .staticcall a v i).value.val = 0 := ⟨rfl, rfl⟩

end World

open Lean Elab Command in
run_elab do
  for target in [``Precompile.source_reverts, ``Precompile.precompile_answers,
      ``Precompile.answer_decodes, ``Payment.moved, ``Payment.refused,
      ``Payment.overspent, ``Payment.own, ``Payment.calls_refused, ``Payment.stipend_reads_one, ``Emitted.whole_reply, ``Emitted.unfunded,
      ``Emitted.second_reply, ``Emitted.self_call_effect,
      ``Emitted.mode_ignored, ``Model.no_code, ``Model.short_result, ``Model.long_result,
      ``Model.bool_rejects, ``Model.bool_result, ``Model.failed_call, ``Model.kept_call, ``Model.overspent,
      ``Model.static_write, ``World.second_data, ``World.static_child] do
    let dependencies ← collectAxioms target
    unless dependencies.all (fun name => [``propext, ``Classical.choice, ``Quot.sound].contains name) do
      throwError "unexpected logical dependencies for {target}: {dependencies}"

end Solidity.HuntCompiledCalls

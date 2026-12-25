import Solidity.Yul.World.AdapterChecks
import Solidity.Yul.World.CallBuiltin
import Solidity.Yul.World.CreationAddressing
import Solidity.Yul.World.LogBuiltin
import Solidity.Yul.World.ReturndataBuiltin
import Solidity.Yul.World.SelfDestructBuiltin

/-!
# Yul world hunt: calls, balances, return data, static frames, accounts without code

Five attacks on `Solidity/Yul/World/`. The call boundary is `callBuiltin`: it hands a `WorldPort`
(the callee, an input of the model) the caller's state and a frame, and completes the call with the
operations, trace and outcome that the port answers.

| Attack | Result |
|---|---|
| State kept after a reverted call | refuted for every port: `reverted_call_restores` |
| Balance changed by a self-transfer | refuted: `self_transfer_identity`, `destruct_twice` |
| Call value created or lost | **defect**: `call_value_not_moved`, `overdraft_succeeds` |
| Creation value lost | **defect**: `creation_value_not_moved` |
| Return data left over, seen by the caller | refuted for every port: `empty_answer_clears_buffer` |
| Return data left over, seen by the callee | **defect**: `callee_reads_caller_buffer` |
| Static frame, the opcode leaves | refuted: `static_leaves_refuse` |
| Static frame, the answer of a port | **defect**: `static_call_writes` |
| Account without code | **defect**: `codeless_call_reverts`, `codeless_call_writes` |

**What the defects are.** `callAdapter` commits what the port answers and checks none of the EVM's
rules about it. For value, static frames and code this is declared: `CallBuiltin.lean` says that
"the producer owes reachable code/account/context/static/world adequacy", so no theorem there is
false. `static_call_of_law` and `codeless_call_of_law` give producer laws that suffice.

The callee's buffer is not among the declared debts. `Frames.lean` says that "a fresh child starts
empty" and defines `freshChild` for it, but `callAdapter` passes `entry`, with the caller's buffer,
to the port, which must know to clear it. **Suggested fix.** Pass `freshChild` effects to `invoke`
in `callAdapter`; `prepareCreation` already clears the buffer (`creation_callee_buffer_empty`).
-/

namespace Solidity.HuntYulWorld
open Solidity.Source Solidity.Source.StateExamples Solidity.Yul.World
open Solidity.Roadmap (Address Word Bytes Outcome)
open Solidity.Yul.World.Checks Solidity.Yul.World.AdapterChecks
open Solidity.Backend.Environment (Memory readMemory)

variable {D : Layout} {L T : Address → Solidity.Source.SPath → STy} {Mem : Type}

/-! ## The attacked runs

`observed` is a state with a nonempty journal, two committed logs and the return data `[9, 8, 7]`;
account 1 holds 100, and account 3 has code. Account `0x30` is empty and
is no precompile. -/

def before : AdapterRules.Configuration Memory D₀ LW LW := ⟨observed, memory⟩

/-- `call(gas, target, value, 7, 3, 31, 2)`, run by account 1. -/
def callArgs (target value : Nat) : Fin 7 → Word := fun i =>
  (#v[toWord 100000, toWord target, toWord value, toWord 7, toWord 3, toWord 31, toWord 2]).get i

/-- `staticcall(gas, target, 7, 3, 31, 2)`. -/
def staticArgs (target : Nat) : Fin 6 → Word := fun i =>
  (#v[toWord 100000, toWord target, toWord 7, toWord 3, toWord 31, toWord 2]).get i

def call (port : WorldPort D₀ LW LW) (target value : Nat) :=
  callBuiltin .call TargetMemory.port port before parent (callArgs target value)

def balance (s : ExecState D₀ LW LW) (a : Address) : Nat := (s.world.accounts a).balance

theorem empty_account : (observed.effects.execution.world.accounts (addr 0x30)).code = none ∧
    balance observed.effects.execution (addr 0x30) = 0 ∧
    balance observed.effects.execution (addr 1) = 100 := by decide

/-! ## State kept after a reverted call -/

/-- A completed call is the completion of what the port answered for the child frame. -/
theorem completed_adapter (port : BytePort Mem) (invoke : WorldPort D L T)
    (entry : ObservedEffects D L T) (memory : Mem) (parent : CallFrame) (kind : CallKind)
    (callee : Address) (gas value inOff inSize outOff outSize : Word)
    (result : CompletedCall Mem D L T)
    (completed : callAdapter port invoke entry memory parent kind callee gas value
      inOff inSize outOff outSize = some result) :
    ∃ input answer,
      let frame := childContext entry.effects.execution parent kind callee value input
      invoke entry kind callee gas frame input = some answer ∧
      result.outcome = answer.outcome ∧ result.observed = finishObserved entry frame answer := by
  unfold callAdapter at completed
  split at completed
  · obtain ⟨input, _, completed⟩ := Option.bind_eq_some_iff.mp completed
    obtain ⟨answer, answered, completed⟩ := Option.bind_eq_some_iff.mp completed
    cases completed
    exact ⟨input, answer, answered, rfl, rfl⟩
  · cases completed

theorem completed_call {a : Nat} (builtin : Yul.Builtin a 1) (port : BytePort Mem)
    (invoke : WorldPort D L T) (start : AdapterRules.Configuration Mem D L T) (parent : CallFrame)
    (args : Fin a → Word) (result : CompletedCall Mem D L T)
    (completed : callBuiltin builtin port invoke start parent args = some result) :
    ∃ kind callee gas value input answer,
      let frame := childContext start.observed.effects.execution parent kind callee value input
      invoke start.observed kind callee gas frame input = some answer ∧
      result.outcome = answer.outcome ∧
      result.observed = finishObserved start.observed frame answer := by
  cases builtin <;> first
    | exact ⟨_, _, _, _, completed_adapter _ _ _ _ _ _ _ _ _ _ _ _ _ _ completed⟩
    | cases completed

/-- Refuted for each call opcode and every port: after a revert the accounts, transient storage,
journal and logs are the caller's own, and only interaction events join the trace. -/
theorem reverted_call_restores {a : Nat} (builtin : Yul.Builtin a 1) (port : BytePort Mem)
    (invoke : WorldPort D L T) (start : AdapterRules.Configuration Mem D L T) (parent : CallFrame)
    (args : Fin a → Word) (result : CompletedCall Mem D L T) (data : Bytes)
    (completed : callBuiltin builtin port invoke start parent args = some result)
    (reverted : result.outcome = .revert data) :
    result.observed.effects =
      ⟨start.observed.effects.execution, start.observed.effects.logs, data⟩ ∧
    ∃ suffix, result.observed.trace = rollbackTrace start.observed.trace suffix := by
  obtain ⟨_, _, _, _, _, ⟨operations, trace, outcome⟩, _, same, done⟩ :=
    completed_call builtin port invoke start parent args result completed
  cases same.symm.trans reverted
  rw [done]
  exact ⟨(finishObserved_revert _ _ operations trace data).1, trace, rfl⟩

/-- The premises hold for a callee that writes account 1, logs and reverts. -/
theorem reverted_call_run : (call (producer true) 3 0).map (fun r =>
    (r.outcome, r.observed.effects.logs, r.observed.effects.execution.journal.length)) =
      some (.revert [17, 34, 51], [l0, l4], 2) := by decide

/-! ## Balance created or lost -/

/-- Refuted: a transfer from an account to itself changes nothing. -/
theorem self_transfer_identity (s out : ExecState D L T) (a : Address) (amount : Monetary.Balance)
    (h : s.transferNat a a amount = some out) : out = s := by
  simp only [ExecState.transferNat, ↓reduceIte] at h
  split at h
  · exact (Option.some.inj h).symm
  · cases h

/-- Refuted: SELFDESTRUCT to another account moves the whole balance, no more and no less. To
itself, `selfBeneficiary_old` keeps it and `selfBeneficiary_fresh_account` burns it (EIP-6780). -/
theorem destruct_moves_all (s out : ExecState D L T) (created : Bool) {a b : Address} (ne : a ≠ b)
    (h : destructTransfer s created a b = some out) :
    (out.world.accounts a).balance = 0 ∧
    (out.world.accounts b).balance =
      (s.world.accounts b).balance + (s.world.accounts a).balance := by
  simp only [destructTransfer, ExecState.transferNat, ne, ↓reduceIte] at h
  split at h
  · cases h
    simp only [ExecState.apply, World.set_get, World.set_other _ ne, Account.withBalance,
      Nat.sub_self, and_self]
  · cases h

/-- Refuted: a second SELFDESTRUCT of the same account pays nothing more. -/
theorem destruct_twice (s mid out : ExecState D L T) (c c' : Bool) {a b : Address} (ne : a ≠ b)
    (first : destructTransfer s c a b = some mid)
    (second : destructTransfer mid c' a b = some out) :
    (out.world.accounts b).balance = (mid.world.accounts b).balance := by
  rw [(destruct_moves_all mid out c' ne second).2, (destruct_moves_all s mid c ne first).1]
  rfl

theorem destruct_twice_run : ((destructTransfer fundedPrefix false (addr 1) (addr 2)).bind
    (destructTransfer · false (addr 1) (addr 2))).map
      (fun s => (balance s (addr 1), balance s (addr 2))) = some (0, 123) := by decide

/-- A callee that does nothing and returns, as its only data, the call value it is told. -/
def valueReader : WorldPort D₀ LW LW := fun _ _ _ _ frame _ =>
  some ⟨[], [], .success [UInt8.ofNat frame.value.val]⟩

/-- Flag, return data, and the balances of account 1 and account `0x30`. -/
def paid (r : CompletedCall Memory D₀ LW LW) : Word × Bytes × Nat × Nat :=
  (callFlag r.outcome, r.observed.effects.returndata,
    balance r.observed.effects.execution (addr 1), balance r.observed.effects.execution (addr 0x30))

/-- Defect: a call with value 5 succeeds and the callee reads `callvalue() = 5`, but nobody paid.
On the EVM the balances are 95 and 5. -/
theorem call_value_not_moved : (call valueReader 0x30 5).map paid =
    some (toWord 1, [5], 100, 0) := by decide

/-- Defect: account 1 holds 100 and sends 101, to another account or to itself, with success. On
the EVM the flag is 0 and the return data is empty; `transfer` does refuse the amount. -/
theorem overdraft_succeeds :
    (call valueReader 0x30 101).map paid = some (toWord 1, [101], 100, 0) ∧
    (call valueReader 1 101).map paid = some (toWord 1, [101], 100, 0) ∧
    (fundedPrefix.transfer (addr 1) (addr 0x30) (toWord 101)).isNone = true ∧
    (fundedPrefix.transfer (addr 1) (addr 1) (toWord 101)).isNone = true := by decide

/-- Defect: creation has the same gap. The constructor is told 5, and nobody paid. -/
theorem creation_value_not_moved :
    (initcodeAdapter TargetMemory.port
      (fun _ _ frame _ => some ⟨[], [], .success [UInt8.ofNat frame.value.val]⟩)
      observed memory parent (addr 0x30) (toWord 100000) (toWord 5) (toWord 7) (toWord 3)).map
      (fun r => (r.initialization, balance r.observed.effects.execution (addr 1),
        balance r.observed.effects.execution (addr 0x30))) =
      some (.success [5], 100, 0) := by decide

/-! ## Return data left over from an earlier call -/

/-- Refuted for each call opcode and every port: after a call that returns no data,
`returndatasize()` is 0 and a nonempty `returndatacopy` has no result, whatever was there before. -/
theorem empty_answer_clears_buffer {a : Nat} (builtin : Yul.Builtin a 1) (port : BytePort Mem)
    (invoke : WorldPort D L T) (start : AdapterRules.Configuration Mem D L T) (parent : CallFrame)
    (args : Fin a → Word) (result : CompletedCall Mem D L T) (next : Mem)
    (_completed : callBuiltin builtin port invoke start parent args = some result)
    (empty : returnData result.outcome = []) (copy : Fin 3 → Word)
    (some_bytes : 0 < (copy 2).val) :
    returndataBuiltin .returndatasize port ⟨result.observed, next⟩ (fun i => i.elim0) =
      some (#v[toWord 0], ⟨result.observed, next⟩) ∧
    returndataBuiltin .returndatacopy port ⟨result.observed, next⟩ copy = none := by
  have none_left : result.observed.effects.returndata = [] := result.returndata_eq.trans empty
  refine ⟨by rw [returndatasize_binding, none_left]; rfl, returndatacopy_out_of_bounds _ _ _ ?_⟩
  simp only [none_left, List.length_nil]
  omega

/-- A callee whose code is `returndatasize()`, run by the model's own leaf, and returns it. -/
def sizeReader : WorldPort D₀ LW LW := fun entry _ _ _ _ _ =>
  (returndataBuiltin .returndatasize TargetMemory.port ⟨entry, memory⟩ (fun i => i.elim0)).map
    fun out => ⟨[], [], .success [UInt8.ofNat (out.1.get 0).val]⟩

/-- The state that `Frames.lean` says a child starts from. -/
def freshEntry (entry : ObservedEffects D L T) : ObservedEffects D L T :=
  ⟨freshChild entry.effects, entry.trace, entry.logs_eq⟩

/-- Defect: the callee starts with the caller's buffer `[9, 8, 7]` and reads size 3. On the EVM a
frame starts with an empty buffer (EIP-211), so the answer is 0, as it is from `freshEntry`. -/
theorem callee_reads_caller_buffer :
    (call sizeReader 3 0).map (·.outcome) = some (.success [3]) ∧
    (call (fun entry => sizeReader (freshEntry entry)) 3 0).map (·.outcome) =
      some (.success [0]) := by
  decide

/-- Refuted for creation: the constructor's port is given an empty buffer. -/
theorem creation_callee_buffer_empty (entry prepared : ObservedEffects D L T) (creator : Address)
    (h : prepareCreation entry creator = some prepared) : prepared.effects.returndata = [] := by
  unfold prepareCreation at h
  split at h <;> cases h
  rfl

/-! ## A static call that writes -/

/-- Refuted at the opcode leaves: in the child of a STATICCALL, and in any child of a static
frame, logging, SELFDESTRUCT, creation and a call with value have no result. -/
theorem static_leaves_refuse (s : ExecState D L T) (p : CallFrame) (kind : CallKind)
    (callee : Address) (value : Word) (input : Bytes)
    (static : p.static = true ∨ kind = .staticcall) :
    let frame := childContext s p kind callee value input
    (∀ {a} (builtin : Yul.Builtin a 0) (port : BytePort Mem) entry memory args,
      logBuiltin (D := D) (L := L) (T := T) builtin port entry memory frame args = none) ∧
    (∀ (entry : Lifecycle D L T) args,
      selfDestructBuiltin .selfdestruct entry frame args = none) ∧
    (∀ F salt (port : BytePort Mem) (invoke : InitcodePort D L T) entry memory gas v offset size,
      addressedCreation F salt port invoke entry memory frame gas v offset size = none) ∧
    (∀ (port : BytePort Mem) (invoke : WorldPort D L T) start (args : Fin 7 → Word),
      (args 2).val ≠ 0 → callBuiltin .call port invoke start frame args = none) := by
  intro frame
  have h : frame.static = true := by
    rcases static with h | rfl
    · exact child_static s p kind callee value input h
    · rfl
  refine ⟨fun builtin port entry memory args => ?_,
    fun entry args => selfDestructBuiltin_static entry frame args h,
    fun F salt port invoke entry memory gas v offset size =>
      addressedCreation_static F salt port invoke entry memory frame gas v offset size h,
    fun port invoke start args nonzero =>
      callBuiltin_static_value port invoke start frame args h nonzero⟩
  have same : { frame with static := true } = frame := by rw [← h]
  rw [← same]
  exact logBuiltin_static builtin port entry memory frame args

/-- A callee that writes its own storage and logs, and does so only in a static frame. -/
def staticWriter : WorldPort D₀ LW LW := fun _ _ _ _ frame _ =>
  if frame.static then
    some ⟨[.account frame.this fun x => { x with storage := x.storage.write countPath eight }],
      [.log l0], .success []⟩
  else none

/-- Defect: STATICCALL of account 3 succeeds, its storage goes from 7 to 8 and a log is committed;
so does a CALL without value from a static frame. On the EVM both writes halt the callee. -/
theorem static_call_writes :
    (observed.effects.execution.world.accounts (addr 3)).storage.read countPath = some seven ∧
    (callBuiltin .staticcall TargetMemory.port staticWriter before parent (staticArgs 3)).map
      (fun r => (callFlag r.outcome, r.observed.effects.logs,
        (r.observed.effects.execution.world.accounts (addr 3)).storage.read countPath)) =
      some (toWord 1, [l0, l4, l0], some eight) ∧
    (callBuiltin .call TargetMemory.port staticWriter before { parent with static := true }
      (callArgs 3 0)).map (fun r => (callFlag r.outcome, r.observed.effects.logs,
        (r.observed.effects.execution.world.accounts (addr 3)).storage.read countPath)) =
      some (toWord 1, [l0, l4, l0], some eight) := ⟨rfl, rfl, rfl⟩

/-- A producer law that suffices: if the port answers a static frame with no operation and no log,
STATICCALL keeps the state and the logs. -/
theorem static_call_of_law (port : BytePort Mem) (invoke : WorldPort D L T)
    (start : AdapterRules.Configuration Mem D L T) (parent : CallFrame) (args : Fin 6 → Word)
    (result : CompletedCall Mem D L T)
    (law : ∀ entry kind callee gas frame input answer, frame.static = true →
      invoke entry kind callee gas frame input = some answer →
      answer.operations = [] ∧ committedLogs answer.trace = [])
    (completed : callBuiltin .staticcall port invoke start parent args = some result) :
    result.observed.effects.execution = start.observed.effects.execution ∧
    result.observed.effects.logs = start.observed.effects.logs := by
  obtain ⟨_, ⟨operations, trace, outcome⟩, answered, _, done⟩ :=
    completed_adapter _ _ _ _ _ _ _ _ _ _ _ _ _ _ completed
  obtain ⟨rfl, quiet⟩ := law _ _ _ _ _ _ _ rfl answered
  rw [done]
  cases outcome with
  | success data =>
    exact ⟨rfl, by simp only [finishObserved, complete, quiet, List.append_nil]⟩
  | revert data => simp only [finishObserved, complete_revert, and_self]

/-! ## Calls to an address with no code -/

/-- A callee that reverts with one byte. -/
def loud : WorldPort D₀ LW LW := fun _ _ _ _ _ _ => some ⟨[], [], .revert [1]⟩

/-- The EVM's answer for an account without code: success, no data, no effect (value aside). -/
def silent : FrameAnswer D L T := ⟨[], [], .success []⟩

/-- Defect: `empty_account` has no code, yet the call reverts with data. -/
theorem codeless_call_reverts : (call loud 0x30 0).map (fun r =>
    (callFlag r.outcome, r.observed.effects.returndata)) = some (toWord 0, [1]) := by decide

/-- Defect: the same call succeeds and writes the storage of account 1, the caller. -/
theorem codeless_call_writes :
    (observed.effects.execution.world.accounts (addr 1)).storage.read countPath = some eight ∧
    (call (producer false) 0x30 0).map (fun r => (callFlag r.outcome,
      (r.observed.effects.execution.world.accounts (addr 1)).storage.read countPath)) =
      some (toWord 1, some seven) := ⟨rfl, rfl⟩

/-- A producer law that suffices, for a call without value: if the port answers `silent` for each
account without code, a call of one, of any kind, succeeds, keeps the state, logs and trace, and
empties the caller's buffer. -/
theorem codeless_call_of_law (port : BytePort Mem) (invoke : WorldPort D L T)
    (entry : ObservedEffects D L T) (memory : Mem) (parent : CallFrame) (kind : CallKind)
    (callee : Address) (gas value inOff inSize outOff outSize : Word)
    (result : CompletedCall Mem D L T)
    (law : ∀ entry kind callee gas frame input answer,
      (entry.effects.execution.world.accounts callee).code = none →
      invoke entry kind callee gas frame input = some answer → answer = silent)
    (codeless : (entry.effects.execution.world.accounts callee).code = none)
    (completed : callAdapter port invoke entry memory parent kind callee gas value
      inOff inSize outOff outSize = some result) :
    result.outcome = .success [] ∧ result.observed.effects = freshChild entry.effects ∧
    result.observed.trace = entry.trace := by
  obtain ⟨_, _, answered, same, done⟩ :=
    completed_adapter _ _ _ _ _ _ _ _ _ _ _ _ _ _ completed
  cases law _ _ _ _ _ _ _ codeless answered
  rw [done]
  refine ⟨same, ?_, List.append_nil _⟩
  simp only [finishObserved, silent, complete, ExecState.run, committedLogs, List.append_nil,
    freshChild]

/-- A run with the `silent` answer: the requested output window (31 and 32) keeps its old bytes,
as on the EVM: a caller that skips the code check reads them as the result. -/
theorem codeless_call_run : (call (fun _ _ _ _ _ _ => some silent) 0x30 0).map (fun r =>
    (callFlag r.outcome, r.observed.effects.returndata,
      r.copiedMemory.map (readMemory · 31 2))) = some (toWord 1, [], some [255, 255]) := by decide

open Lean Elab Command in
run_elab do
  for target in [``empty_account, ``completed_adapter, ``completed_call, ``reverted_call_restores,
      ``reverted_call_run, ``self_transfer_identity,
      ``destruct_moves_all, ``destruct_twice, ``destruct_twice_run, ``call_value_not_moved,
      ``overdraft_succeeds, ``creation_value_not_moved, ``empty_answer_clears_buffer,
      ``callee_reads_caller_buffer, ``creation_callee_buffer_empty, ``static_leaves_refuse,
      ``static_call_writes, ``static_call_of_law, ``codeless_call_reverts,
      ``codeless_call_writes, ``codeless_call_of_law, ``codeless_call_run] do
    let dependencies ← collectAxioms target
    unless dependencies.all (fun name =>
        [``propext, ``Classical.choice, ``Quot.sound].contains name) do
      throwError "unexpected logical dependencies for {target}: {dependencies}"

end Solidity.HuntYulWorld

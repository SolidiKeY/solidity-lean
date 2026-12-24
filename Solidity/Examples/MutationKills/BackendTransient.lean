import Solidity.Backend.Transient.CallbackObservation
import Solidity.Backend.Transient.PayloadV2
import Solidity.Backend.Transient.SourceCallback

/-!
# Mutation kills: transient storage in the backend

Each theorem is a law of a definition of `Backend/Transient/` that one small change of the
definition breaks, where every module importing the definition still checked.  The docstrings
name the change, and the clause of EIP-1153 where the law is an instance of one.
-/

namespace Solidity.MutationKillsBackendTransient

open Solidity.Backend.Transient

/-! ## State and frames -/

/-- With nothing recorded there is nothing to undo.
Mutant: `undo` clears the store on an empty journal. -/
theorem undo_empty_journal (s : State) (h : s.journal = []) : undo s = s := by
  simp only [undo, h]

/-- EIP-1153: a frame that halts exceptionally undoes its transient writes.  Here the halt is
the stack underflow of a second `TSTORE`.
Mutant: `finish` keeps the write on an underflow. -/
theorem callback_underflow_undoes_write (owner : Roadmap.Address) (k v : Word) (entry : State) :
    callback owner false (storeCode k v ++ [.op .TSTORE]) entry = .error .underflow entry := by
  have restored := rollback_write
    {entry with machine := {entry.machine with stack := []}} owner k v
  simp only [callback, run_append, store_code, run, step, write, finish] at restored ⊢
  rw [restored]

/-- A symbolic operand is a failure of the model, not a halt of the EVM: the reached state is
reported as it is.  Mutant: `finish` rolls it back. -/
theorem finish_symbolic (entry dirty : State) :
    finish entry (.error .symbolic dirty) = .error .symbolic dirty := rfl

/-- The word of an address has the address's value, so distinct addresses have distinct words.
Mutant: `addressWord` is `0`. -/
theorem addressWord_val (a : Roadmap.Address) : (addressWord a).val = a.val := rfl

/-- A framed call starts on an empty operand stack: `TLOAD` underflows whatever the caller's
stack holds.  Mutant: `frameMachine` keeps the caller's stack. -/
theorem framed_load_underflow (F : Source.Fr) (entry : State) :
    callbackInFrame F [.op .TLOAD] entry = .error .underflow entry := by
  simp only [callbackInFrame, run, step, frameMachine, finish, rollback, Nat.sub_self, undoN]

/-! ## Instructions -/

/-- EIP-1153: `TLOAD` pops one word.  Mutant: on an empty stack it succeeds. -/
theorem tload_underflow (a : Roadmap.Address) (static : Bool) (s : State)
    (h : s.machine.stack = []) : step a static (.op .TLOAD) s = .error .underflow s := by
  simp only [step, h]

/-- `TLOAD` of a symbolic key is refused.  Mutant: it succeeds and leaves the key. -/
theorem tload_symbolic (a : Roadmap.Address) (static : Bool) (s : State) (k : Evm.Slot)
    (tail : List Evm.Word) (h : s.machine.stack = .slot k :: tail) :
    step a static (.op .TLOAD) s = .error .symbolic s := by
  simp only [step, h]

/-- EIP-1153: `TSTORE` pops two words.  Mutant: with fewer it succeeds. -/
theorem tstore_underflow (a : Roadmap.Address) (static : Bool) (s : State)
    (h : s.machine.stack.length < 2) : step a static (.op .TSTORE) s = .error .underflow s := by
  match hs : s.machine.stack, h with
  | [], _ => simp only [step, hs]
  | [_], _ => simp only [step, hs]

/-- `TSTORE` at a symbolic key is refused.  Mutant: it succeeds without writing. -/
theorem tstore_symbolic (a : Roadmap.Address) (static : Bool) (s : State) (k : Evm.Slot)
    (v : Evm.Word) (tail : List Evm.Word) (h : s.machine.stack = .slot k :: v :: tail) :
    step a static (.op .TSTORE) s = .error .symbolic s := by
  simp only [step, h]

/-- `REVERT` with fewer than two operands is an underflow.  Mutant: it is a revert. -/
theorem revert_underflow (a : Roadmap.Address) (static : Bool) (s : State)
    (h : s.machine.stack.length < 2) : step a static (.op .REVERT) s = .error .underflow s := by
  match hs : s.machine.stack, h with
  | [], _ => simp only [step, hs]
  | [_], _ => simp only [step, hs]

/-- `REVERT` at a symbolic offset is refused.  Mutant: it is a revert. -/
theorem revert_symbolic (a : Roadmap.Address) (static : Bool) (s : State) (k : Evm.Slot)
    (v : Evm.Word) (tail : List Evm.Word) (h : s.machine.stack = .slot k :: v :: tail) :
    step a static (.op .REVERT) s = .error .symbolic s := by
  simp only [step, h]

/-- An ordinary run that still has code to skip is not resumed.
Mutant: `resumeOrdinary` accepts every skip count. -/
theorem resumeOrdinary_skip (s : State) (m : Evm.Machine) (n : Nat) :
    resumeOrdinary s (.ok m (n + 1)) = none := rfl

/-- An ordinary run that reverts or faults is not resumed.
Mutant: `resumeOrdinary` goes on from the state before it. -/
theorem resumeOrdinary_failed (s : State) :
    resumeOrdinary s .revert = none ∧ resumeOrdinary s .fault = none := ⟨rfl, rfl⟩

/-! ## The payload evaluator -/

/-- The byte instructions pop two words.  Mutant: with fewer, `byteStep` succeeds. -/
theorem byteStep_underflow (i : Backend.Instr) (s : State) (m : PayloadV2.Memory)
    (h : s.machine.stack.length < 2) : PayloadV2.byteStep i s m = .error .underflow s m := by
  match hs : s.machine.stack, h with
  | [], _ => simp only [PayloadV2.byteStep, hs]
  | [_], _ => simp only [PayloadV2.byteStep, hs]

/-- A byte instruction at a symbolic offset is refused.  Mutant: `byteStep` succeeds. -/
theorem byteStep_symbolic (i : Backend.Instr) (s : State) (m : PayloadV2.Memory) (k : Evm.Slot)
    (v : Evm.Word) (tail : List Evm.Word) (h : s.machine.stack = .slot k :: v :: tail) :
    PayloadV2.byteStep i s m = .error .symbolic s m := by
  simp only [PayloadV2.byteStep, h]

/-- `TLOAD` is not a byte instruction.  Mutant: `byteStep` skips what it does not know. -/
theorem byteStep_unsupported (s : State) (m : PayloadV2.Memory) (a b : Word)
    (tail : List Evm.Word) (h : s.machine.stack = .val a :: .val b :: tail) :
    PayloadV2.byteStep (.op .TLOAD) s m = .error .unsupported s m := by
  simp only [PayloadV2.byteStep, h, Backend.Failure.Slice.step]

/-- EIP-1153: a transient write of a call that succeeds is there for the rest of the
transaction.  Mutant: `PayloadV2.finish` clears the store when the call returns. -/
theorem payload_callback_keeps_write (owner : Roadmap.Address) (k v : Word) (entry : State)
    (m : PayloadV2.Memory) :
    PayloadV2.callback owner false (storeCode k v) entry m = .ok (write entry owner k v) m := by
  simp only [PayloadV2.callback, PayloadV2.store_code, PayloadV2.finish, write]

/-- Memory belongs to the frame: a byte the callee stores is not in the caller's memory.
Mutant: `PayloadV2.finish` returns the callee's memory. -/
theorem payload_callback_memory (owner : Roadmap.Address) (static : Bool) (offset value : Word)
    (entry : State) (m : PayloadV2.Memory) :
    PayloadV2.callback owner static [pushWord value, pushWord offset, .op .MSTORE8] entry m =
      .ok entry m := by
  have body (s : State) : PayloadV2.run owner static
      [pushWord value, pushWord offset, .op .MSTORE8] s m =
        .ok s (Backend.Failure.Slice.putByte m offset.val (UInt8.ofNat value.val)) := by
    simp only [PayloadV2.run, PayloadV2.push_actual]
    rw [PayloadV2.byte_store_pushed]
  simp only [PayloadV2.callback, body, PayloadV2.finish]

/-- EIP-1153, for a call that ends by returning `data`: its transient writes stay.
Mutant: `PayloadV2.finish` rolls them back. -/
theorem payload_finish_success (entry : State) (ops : List Write) (data : Roadmap.Bytes)
    (m dirty : PayloadV2.Memory) :
    PayloadV2.finish entry m (.exit (.success data) (writes entry ops) dirty) =
      .exit (.success data) {writes entry ops with machine := entry.machine} m := rfl

/-- EIP-1153: a frame that halts exceptionally undoes its transient writes, in the payload
evaluator too.  Mutant: `PayloadV2.finish` keeps them. -/
theorem payload_underflow_undoes_write (owner : Roadmap.Address) (k v : Word) (entry : State)
    (m : PayloadV2.Memory) :
    PayloadV2.callback owner false (storeCode k v ++ [.op .TSTORE]) entry m =
      .error .underflow entry m := by
  have restored := rollback_write
    {entry with machine := {entry.machine with stack := []}} owner k v
  simp only [PayloadV2.callback, PayloadV2.run_append, PayloadV2.store_code, PayloadV2.run,
    PayloadV2.step, PayloadV2.lift, step, write, PayloadV2.finish] at restored ⊢
  rw [restored]

/-- An opcode the evaluator does not have is a failure of the model, not a halt of the EVM:
the write before it is reported.  Mutant: `PayloadV2.finish` rolls it back. -/
theorem payload_unsupported_keeps_write (owner : Roadmap.Address) (k v : Word) (entry : State)
    (m : PayloadV2.Memory) :
    PayloadV2.callback owner false (storeCode k v ++ [.op .ADD]) entry m =
      .error .unsupported
        (write {entry with machine := {entry.machine with stack := []}} owner k v) m := by
  simp only [PayloadV2.callback, PayloadV2.run_append, PayloadV2.store_code, PayloadV2.run,
    PayloadV2.step, PayloadV2.lift, step, PayloadV2.finish]

/-! ## Observing a call -/

/-- The observed word is the top of the callee's stack.  Mutant: it is the bottom. -/
theorem observed_top (owner : Roadmap.Address) (static : Bool) (a b : Word) (entry : State) :
    (callbackObserved owner static [pushWord a, pushWord b] entry).2 = some (.val b) := by
  simp only [callbackObserved, run, push_exact, Evm.Machine.push, List.head?_cons]

/-- A call that fails shows no word, though its stack held one.
Mutant: the top of the stack at the failure is shown. -/
theorem observed_failure (owner : Roadmap.Address) (static : Bool) (a : Word) (entry : State) :
    (callbackObserved owner static [pushWord a, .op .TSTORE] entry).2 = none := by
  simp only [callbackObserved, run, push_exact]
  simp only [step, Evm.Machine.push]

/-! ## The Source callback fixture -/

/-- The fallback's declaration and its resolved body assign the same value.
Mutant: the declaration assigns `false`. -/
theorem fallback_same_value : ∃ v : Bool,
    SourceCallback.fallbackDecl.node =
      .fallback .fbNoParams true (some .payable) .nil false none
        (.some (.block (.cons (.stmtItem (.simpleStmt (.exprStmt
          (.assign .assign (.ident "scratch") (.lit (.bool v)))))) .nil))) ∧
    SourceCallback.body.items =
      .stmt (.expr (.assign (.state (Controls.declaration "scratch" true) rfl rfl)
        (.bool v))) .nil :=
  ⟨true, rfl, rfl⟩

/-- EIP-1153: transient storage is private to its address.  The other address's cell is `true`
before the callback and after it.  Mutant: the cell starts at the default `false`. -/
theorem other_address_kept (bytes : Roadmap.Bytes) :
    (SourceCallback.before.2.ex.transient.cells Controls.other).read Controls.path =
      some (.bool true) ∧
    ((SourceCallback.after (.success bytes) false).2.ex.transient.cells Controls.other).read
      Controls.path = some (.bool true) := ⟨rfl, rfl⟩

/-- The callback fixture and the target fixture use one key.  Mutant: another key. -/
theorem slot_key : SourceCallback.slot.key = Controls.slot.key := rfl

/-- The reentered frame is two calls below the first one.  Mutant: it has depth `0`. -/
theorem child_depth (static : Bool) :
    (SourceCallback.child static).depth = Controls.frame.depth + 2 := rfl

end Solidity.MutationKillsBackendTransient

/-- info: 'Solidity.MutationKillsBackendTransient.undo_empty_journal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Solidity.MutationKillsBackendTransient.undo_empty_journal
/-- info: 'Solidity.MutationKillsBackendTransient.callback_underflow_undoes_write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Solidity.MutationKillsBackendTransient.callback_underflow_undoes_write
/-- info: 'Solidity.MutationKillsBackendTransient.finish_symbolic' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Solidity.MutationKillsBackendTransient.finish_symbolic
/-- info: 'Solidity.MutationKillsBackendTransient.addressWord_val' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Solidity.MutationKillsBackendTransient.addressWord_val
/-- info: 'Solidity.MutationKillsBackendTransient.framed_load_underflow' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Solidity.MutationKillsBackendTransient.framed_load_underflow
/-- info: 'Solidity.MutationKillsBackendTransient.tload_underflow' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Solidity.MutationKillsBackendTransient.tload_underflow
/-- info: 'Solidity.MutationKillsBackendTransient.tload_symbolic' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Solidity.MutationKillsBackendTransient.tload_symbolic
/-- info: 'Solidity.MutationKillsBackendTransient.tstore_underflow' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Solidity.MutationKillsBackendTransient.tstore_underflow
/-- info: 'Solidity.MutationKillsBackendTransient.tstore_symbolic' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Solidity.MutationKillsBackendTransient.tstore_symbolic
/-- info: 'Solidity.MutationKillsBackendTransient.revert_underflow' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Solidity.MutationKillsBackendTransient.revert_underflow
/-- info: 'Solidity.MutationKillsBackendTransient.revert_symbolic' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Solidity.MutationKillsBackendTransient.revert_symbolic
/-- info: 'Solidity.MutationKillsBackendTransient.resumeOrdinary_skip' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Solidity.MutationKillsBackendTransient.resumeOrdinary_skip
/-- info: 'Solidity.MutationKillsBackendTransient.resumeOrdinary_failed' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Solidity.MutationKillsBackendTransient.resumeOrdinary_failed
/-- info: 'Solidity.MutationKillsBackendTransient.byteStep_underflow' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Solidity.MutationKillsBackendTransient.byteStep_underflow
/-- info: 'Solidity.MutationKillsBackendTransient.byteStep_symbolic' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Solidity.MutationKillsBackendTransient.byteStep_symbolic
/-- info: 'Solidity.MutationKillsBackendTransient.byteStep_unsupported' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Solidity.MutationKillsBackendTransient.byteStep_unsupported
/-- info: 'Solidity.MutationKillsBackendTransient.payload_callback_keeps_write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Solidity.MutationKillsBackendTransient.payload_callback_keeps_write
/-- info: 'Solidity.MutationKillsBackendTransient.payload_callback_memory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Solidity.MutationKillsBackendTransient.payload_callback_memory
/-- info: 'Solidity.MutationKillsBackendTransient.payload_finish_success' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Solidity.MutationKillsBackendTransient.payload_finish_success
/-- info: 'Solidity.MutationKillsBackendTransient.payload_underflow_undoes_write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Solidity.MutationKillsBackendTransient.payload_underflow_undoes_write
/-- info: 'Solidity.MutationKillsBackendTransient.payload_unsupported_keeps_write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Solidity.MutationKillsBackendTransient.payload_unsupported_keeps_write
/-- info: 'Solidity.MutationKillsBackendTransient.observed_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Solidity.MutationKillsBackendTransient.observed_top
/-- info: 'Solidity.MutationKillsBackendTransient.observed_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Solidity.MutationKillsBackendTransient.observed_failure
/-- info: 'Solidity.MutationKillsBackendTransient.fallback_same_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Solidity.MutationKillsBackendTransient.fallback_same_value
/-- info: 'Solidity.MutationKillsBackendTransient.other_address_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Solidity.MutationKillsBackendTransient.other_address_kept
/-- info: 'Solidity.MutationKillsBackendTransient.slot_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Solidity.MutationKillsBackendTransient.slot_key
/-- info: 'Solidity.MutationKillsBackendTransient.child_depth' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Solidity.MutationKillsBackendTransient.child_depth

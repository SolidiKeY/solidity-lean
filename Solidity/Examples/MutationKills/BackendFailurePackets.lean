import Solidity.Backend.AbiWorld.P1RevertBridgeControls
import Solidity.Backend.FailurePaths.BooleanReturn
import Solidity.Backend.FailurePaths.Controls
import Solidity.Backend.FailurePaths.TransientSharing
import Solidity.Backend.TryCall.PanicEmitter

/-!
# Mutation kills: revert data, panic packets and `try`/`catch`

Each theorem is about a definition of `Backend/FailurePaths/`, `Backend/TryCall/` or
`Backend/AbiWorld/P1RevertBridge.lean` that one small change of the definition breaks,
where the modules depending on the definition still checked: as they are, or, where the
docstring says "repaired", after a repair of their proofs.  `emits_runs` alone is about
a mutant that existing proofs reject.  The docstrings name the change.
-/

namespace Solidity.MutationKillsBackendFailurePackets
open Solidity.Source Solidity.Backend Solidity.Backend.FailurePaths

/-! ## `Backend/FailurePaths/` -/

/-- A view of a return statement proves that the statement keeps its context.
Mutant: `View.contexts` compares only the lengths of the contexts. -/
theorem view_contexts {E : Source.Env} {Γ Δ : RCtx} {stmt : RStmt E [.bool] false .body Γ Δ}
    (v : BooleanReturn.View stmt) : Δ = Γ := v.contexts

/-- `Emits`, unfolded: it promises that the code, if its bytes fit, runs to its observation, before
any suffix and up to stack height 1022. This pins the definition; no code is run.  Mutant, already rejected by the proof of `literal_statement`: `Emits` admits
one stack slot fewer. -/
theorem emits_runs {code : Backend.Program} {offset : Nat} {input : Failure.Input}
    (h : Emits code offset input) (suffix : Backend.Program) (machine : Failure.Slice.Machine)
    (fits : Failure.Fits offset input.bytes) (stack : machine.stack.length + 2 ≤ 1024) :
    Failure.Slice.checkedRun (code ++ suffix) machine =
      some ({machine with memory := Failure.Slice.putBytes machine.memory offset input.bytes},
        some input.observation) := h suffix machine fits stack

/-- A revert payload that fits unwinds, up to stack height 1022: the checkpoint is restored and the outcome is a
revert with that payload.  Mutants: `Unwinds` keeps the live state; `Unwinds` is about
returned data and reports success. -/
theorem failure_unwinds {P T : Type} (checkpoint : Failure.Local.Checkpoint P T)
    (live : Failure.Local.Journal P T) (offset : Nat) (payload : Roadmap.Bytes)
    (fits : Failure.Fits offset payload) (stack : live.machine.stack.length + 2 ≤ 1024) :
    Unwinds checkpoint live offset payload :=
  Failure.Local.execute_failure checkpoint offset payload live fits stack

/-- `EncodingAt` fixes the state the encoder reaches.
Mutant: it says the encoder ends in the initial state. -/
theorem encoding_reaches {E : Source.Env} {types : List STy} {frame : Fr} {fuel : Nat}
    {values : RVals E.layout types} {initial reached : St E} {payload : Roadmap.Bytes}
    (h : Premises.EncodingAt frame fuel values initial reached payload) :
    ((encodeVals frame fuel false values : EM E [] _).run (Source.L0 E, initial)).2.2 =
      reached := by
  rw [h]

/-- `InternalBareRevert`, unfolded: it promises that the plan's code reverts from every entry whose
source run is a bare revert. This pins the definition; no code is run.  Mutant: `InternalBareRevert` is the claim about returns. -/
theorem bare_revert_runs {C : Contract} {Γ Δ : Ctx} {b : Nat} {F : Evm.Frag Γ}
    {s : Solidity.Stmt C Γ Δ} {plan : TryCall.RF.Emission C Γ Δ}
    (h : Premises.InternalBareRevert b F s plan) {L frame : Nat} {caller : State C Γ}
    {base : Nat → Fin Evm.W} {machine : Evm.Machine} {start : Nat}
    (entry : TryCall.RF.Entry plan L b frame F caller base machine start)
    (reverts : s.run caller = .error .revert) : Evm.run plan.code machine = .revert :=
  h L frame caller base machine start entry reverts

section
open Lowering.V08.SourceCustomErrorControls

/-- Clearing the transient storage of the control state `populated` keeps its world and does
not restore it.  Mutant: `TransientRestored` compares the worlds. -/
theorem cleared_not_restored :
    populated.ex.endTx.world = populated.ex.world ∧
      ¬ Premises.TransientRestored populated.ex populated.ex.endTx := by
  refine ⟨rfl, fun h => ?_⟩
  have read := congrArg (fun t => (t.cells self).read scratch) h
  cases read

end

/-- The code of `TransientPayloadAt` reverts with its payload.
Mutant: it reverts with no data. -/
theorem payload_reverts {frame : Fr} {code : Backend.Program} {entry : Transient.State}
    {bytes : Failure.Slice.Machine} {cells : List Nat} {offset : Nat} {payload : Roadmap.Bytes}
    (h : Premises.TransientPayloadAt frame code entry bytes cells offset payload) :
    (Failure.Slice.checkedRun code bytes).map (·.2) = some (some (.revert payload)) := by
  rw [h.2.1]
  rfl

/-- Up to stack height 1022, the empty revert satisfies `TransientPayloadAt` with the empty
payload and no framed cell.
Mutants: the framed cells are those outside the list; the target callback succeeds. -/
theorem empty_payload (frame : Fr) (entry : Transient.State) (bytes : Failure.Slice.Machine)
    (stack : bytes.stack.length + 2 ≤ 1024) :
    Premises.TransientPayloadAt frame Transient.emptyRevert entry bytes [] 0 [] := by
  refine ⟨⟨nofun, nofun⟩, ?_, ?_⟩
  · have zero : Failure.Slice.pushed (toBytesBE 32 0).toList = ⟨0, by decide⟩ := by decide
    have safe : Failure.Slice.stackSafe Transient.emptyRevert bytes = true := by
      simp only [Transient.emptyRevert, Transient.pushWord, Failure.Slice.stackSafe,
        Failure.Slice.step, List.length_cons, Bool.and_eq_true, decide_eq_true_eq]
      omega
    rw [Failure.Slice.checkedRun, if_pos safe]
    simp only [Transient.emptyRevert, Transient.pushWord, Failure.Slice.run, Failure.Slice.step,
      bind, Option.bind, zero, Failure.Slice.getBytes, Failure.Slice.putBytes]
  · simp only [Transient.callbackInFrame, Transient.empty_revert_run, Transient.finish,
      Transient.rollback, Nat.sub_self, Transient.undoN]

/-- The observed body has the result of the framed callback, whatever the frame.
Mutant: `observed` ignores the frame's static flag. -/
theorem observed_result (frame : Fr) (code : Backend.Program) (entry : Transient.State) :
    (TransientSharing.observed frame code entry).1 = Transient.callbackInFrame frame code entry :=
  rfl

/-- The source reads the slot in the child frame after the parent's write.
Mutant: `source` reads in the parent frame (`self_share`, with equal owners, repaired). -/
theorem source_child_owner {E : Source.Env} {Γ : RCtx} (slot : Transient.BoolSlot E)
    (parent child : Fr) (normal : parent.static = false) (value : Bool)
    (state : Source.EMState E Γ) :
    (TransientSharing.source slot parent child value).run state =
      (Source.readAt child slot.path .bool).run
        (state.1, Transient.sourceWrite slot parent.this value state.2) := by
  rw [TransientSharing.source, Source.Hoare.run_bind,
    Transient.write_actual slot parent normal value state]

/-- The target reads the child owner's bank after the parent's write.
Mutant: `execute` reads in the parent frame. -/
theorem execute_child_owner (parent child : Fr) (normal : parent.static = false)
    (key value : Transient.Word) (entry : Transient.State) :
    TransientSharing.execute parent child key value entry =
      (.ok (Transient.write entry parent.this key value),
        some (.val ((Transient.write entry parent.this key value).bank child.this key))) := by
  simp only [TransientSharing.execute, Transient.framed_store parent normal,
    TransientSharing.load_observed]

/-- A write refused in a static frame gives no reset state.
Mutant: `writeReset` resets the state the failed write left. -/
theorem static_write_no_reset (frame : Fr) (static : frame.static = true)
    (key value : Transient.Word) (entry : Transient.State) :
    TransientSharing.writeReset frame key value entry = none := by
  rw [TransientSharing.writeReset, Transient.framed_static_store frame static]

/-! ## `Backend/TryCall/` -/

/-- The site is the caller of the panic source, with its own binder name.
Mutant: `site` names the panic code `d`, not `c`. -/
theorem site_is_caller {C : Contract} :
    (TryCall.PanicEmitter.site (C := C)).statement =
      Evm.TryPanicSourceControl.caller Evm.TryPanicSourceBody.body := rfl

/-- The plan reports the workspace of the checked code and the two cells it was given.
Mutants, all repaired: `plan` needs no workspace; one cell too many; the local limit and
the pointer cell are swapped. -/
theorem plan_fields {C : Contract} (b lo pointer : Nat) (F : Evm.Frag TryCall.PanicEmitter.Γ) :
    let plan := TryCall.PanicEmitter.plan (C := C) b lo pointer F
    plan.need = (TryCall.PanicEmitter.checked (C := C) b F).checked.need ∧
      plan.localLimit = lo ∧ plan.pointerCell = pointer := ⟨rfl, rfl, rfl⟩

/-- A site's statement keeps every clause in its own place.
Mutant: `Site.statement` swaps the `Error` clause and the catch-all. -/
theorem statement_clauses {C : Contract} {Γ : Ctx} (site : TryCall.Site C Γ) :
    site.statement = .tryCall site.call site.returnBinders site.ok site.error site.code
      site.panic site.other site.arguments site.callee site.self := rfl

/-! ## `Backend/AbiWorld/P1RevertBridge.lean` -/

/-- `require(address(this).balance == 0);`, which the public compiler refuses here. -/
def refused : Solidity.Stmt AbiWorld.P1RevertBridgeControls.C [] [] :=
  .require (.binop .eqB rfl rfl (.simple (.env .selfBalance rfl)) (.simple (.lit 0 rfl)))

/-- A refused statement has no code.  Mutant: `code` is a `REVERT` for a refused statement. -/
theorem refused_no_code :
    (Evm.Compiler.compile 0 (Evm.Frag.init []) (AbiWorld.P1RevertBridge.prog refused)).isNone =
        true ∧
      (AbiWorld.P1RevertBridge.code 0 (Evm.Frag.init []) refused).isEmpty = true := by
  decide +kernel

/-- A represented input at the memory bound `Lmax` is admitted.
Mutant: `admitted` excludes `L = Lmax` (`agree` and `bare_revert` repaired). -/
theorem admitted_at_limit {C : Contract} {Γ : Ctx} (b : Nat) (F : Evm.Frag Γ)
    (e : InternalFlow.RuntimeFrame.P1LangV2.Input C Γ)
    (sim : Evm.Sim C e.L b F e.caller e.machine.base) (limit : e.L = Evm.Lmax) :
    AbiWorld.P1RevertBridge.admitted b F e := ⟨sim, Nat.le_of_eq limit⟩

end Solidity.MutationKillsBackendFailurePackets

/-- info: 'Solidity.MutationKillsBackendFailurePackets.view_contexts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.MutationKillsBackendFailurePackets.view_contexts
/-- info: 'Solidity.MutationKillsBackendFailurePackets.emits_runs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.MutationKillsBackendFailurePackets.emits_runs
/-- info: 'Solidity.MutationKillsBackendFailurePackets.failure_unwinds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.MutationKillsBackendFailurePackets.failure_unwinds
/-- info: 'Solidity.MutationKillsBackendFailurePackets.encoding_reaches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.MutationKillsBackendFailurePackets.encoding_reaches
/-- info: 'Solidity.MutationKillsBackendFailurePackets.bare_revert_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.MutationKillsBackendFailurePackets.bare_revert_runs
/-- info: 'Solidity.MutationKillsBackendFailurePackets.cleared_not_restored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.MutationKillsBackendFailurePackets.cleared_not_restored
/-- info: 'Solidity.MutationKillsBackendFailurePackets.payload_reverts' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.MutationKillsBackendFailurePackets.payload_reverts
/-- info: 'Solidity.MutationKillsBackendFailurePackets.empty_payload' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.MutationKillsBackendFailurePackets.empty_payload
/-- info: 'Solidity.MutationKillsBackendFailurePackets.observed_result' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.MutationKillsBackendFailurePackets.observed_result
/-- info: 'Solidity.MutationKillsBackendFailurePackets.source_child_owner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.MutationKillsBackendFailurePackets.source_child_owner
/-- info: 'Solidity.MutationKillsBackendFailurePackets.execute_child_owner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.MutationKillsBackendFailurePackets.execute_child_owner
/-- info: 'Solidity.MutationKillsBackendFailurePackets.static_write_no_reset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.MutationKillsBackendFailurePackets.static_write_no_reset
/-- info: 'Solidity.MutationKillsBackendFailurePackets.site_is_caller' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.MutationKillsBackendFailurePackets.site_is_caller
/-- info: 'Solidity.MutationKillsBackendFailurePackets.plan_fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.MutationKillsBackendFailurePackets.plan_fields
/-- info: 'Solidity.MutationKillsBackendFailurePackets.statement_clauses' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.MutationKillsBackendFailurePackets.statement_clauses
/-- info: 'Solidity.MutationKillsBackendFailurePackets.refused_no_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.MutationKillsBackendFailurePackets.refused_no_code
/-- info: 'Solidity.MutationKillsBackendFailurePackets.admitted_at_limit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.MutationKillsBackendFailurePackets.admitted_at_limit

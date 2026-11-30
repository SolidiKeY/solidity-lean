import Solidity.Correctness.IntrinsicSession.Storage.Control
import Solidity.Semantics.IntrinsicStorage.Preimages.Calls

/-! Finite observations recover terminating typed programs, including nested loops. -/
namespace Solidity.Semantics.IntrinsicSession.StorageFuel

variable {C : Contract}

mutual

/-- Every terminating typed statement is recovered at all sufficiently large fuels. -/
theorem stmt_converges : {Γ Γ' : Ctx} → (s : Stmt C Γ Γ') →
    StepConverges (fun n => Stmt.runF n s) (Stmt.runR s)
  | _, _, .ite c thn els =>
    StepConverges.ite c thn.ext els.ext (prog_converges thn) (prog_converges els)
  | _, _, .call _ args ret body => StepConverges.call args ret body.ext (prog_converges body)
  | _, _, .callRec _ _ args ret body =>
    StepConverges.call args ret (body ()).ext (prog_converges (body ()))
  | _, _, .callReceiver _ args r body op => by
    intro σ
    exact (StepConverges.call args (.storage _ r) body.ext (prog_converges body) σ).bind
      fun _ => .refl _
  | _, _, .callReceiverPush _ args r body code value => by
    intro σ
    change Converges (fun n => TRun.callReceiverPush args r body.ext (body.runF n)
      code.ext (code.runF n) value σ) (TRun.callReceiverPush args r body.ext body.runR
      code.ext code.runR value σ)
    unfold TRun.callReceiverPush
    apply (StepConverges.call args (.storage _ r) body.ext (prog_converges body) σ).bind
    intro a
    apply Converges.map
    unfold TRun.afterReceiverPrefix TRun.pushAfterPrefix
    exact (Converges.refl _).bind fun _ => (prog_converges code _).bind fun _ => .refl _
  | _, _, .tryCall call rets ok err code pnc other sargs sbody self =>
    StepConverges.tryCall call rets ok.ext err.ext code pnc.ext other.ext sargs sbody.ext self
      (prog_converges ok) (prog_converges err) (prog_converges pnc)
      (prog_converges other) (prog_converges sbody)
  | _, _, .loop _ c body => StepConverges.loop c body.ext (prog_converges body)
  | _, _, .block body => StepConverges.block body.ext (prog_converges body)
  | _, _, .catchData c rets sargs sbody self kind _ body =>
    StepConverges.catchData c rets sargs sbody.ext self kind body.ext (prog_converges sbody)
      (prog_converges body)
  | _, _, .assign .. | _, _, .rebind .. | _, _, .assignLocal .. | _, _, .declLocal ..
  | _, _, .declStorage .. | _, _, .opAssign .. | _, _, .incDec .. | _, _, .assignIncDec ..
  | _, _, .pushOpAssign .. | _, _, .pushIncDec ..
  | _, _, .assignLocalPush .. | _, _, .push .. | _, _, .pop .. | _, _, .transfer ..
  | _, _, .send .. | _, _, .declMem ..
  | _, _, .rebindMem .. | _, _, .assignFromMem .. | _, _, .assignMem .. | _, _, .delete ..
  | _, _, .deleteMem .. | _, _, .assignNew .. | _, _, .require .. | _, _, .assert ..
  | _, _, .revert | _, _, .assumeFalse | _, _, .revertData _ => fun _ => .refl _

theorem prog_converges : {Γ Γ' : Ctx} → (P : Prog C Γ Γ') →
    StepConverges (fun n => Prog.runF n P) (Prog.runR P)
  | _, _, .nil => fun _ => .refl _
  | _, _, .cons s P => StepConverges.seq (stmt_converges s) (prog_converges P)

end

/-- The concrete preimage observer eventually returns the actual program result. -/
theorem observe_converges {Γ Δ : Ctx} (p : Prog C Γ Δ) (σ : State C Γ) :
    Converges (fun n => (IntrinsicStorage.Observe.program n p σ).result) (p.run σ) := by
  simpa only [IntrinsicStorage.Observe.program_result, ← Prog.runF_eq] using
    prog_converges p σ

end Solidity.Semantics.IntrinsicSession.StorageFuel

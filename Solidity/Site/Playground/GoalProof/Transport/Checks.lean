import Solidity.Site.Playground.GoalProof.Transport.Program
import Solidity.Site.Playground.GoalProof.Transport.Term

/-! # Controls for the transport between contracts

The map keeps every constructor and drops a loop's annotation, and the results of
`GoalProof/Transport/` by name. -/

namespace Solidity.Site.Playground.GoalProof.Transport.Checks

open Solidity

variable {C : Contract} (fs : List (Name × FunDecl)) {Γ Γ₁ Γ₂ Γ₀ : Ctx}

/-- Whatever a loop's annotation, the mapped loop has none; its guard and body are mapped. -/
example (a : LoopAnn C Γ) (c : Val C Γ .bool) (P : Prog C Γ Γ₁) :
    stmt fs (.loop a c P) = .loop .auto (val fs c) (prog fs P) := rfl

example (m : Modality) (P : Prog C Γ Γ₁) (κ : Frames C Γ₁ Γ₀) (φ : Fml C Γ₀) :
    fml fs (.modal m P κ φ) = .modal m (prog fs P) (frames fs κ) (fml fs φ) := rfl

/-- Only the functions change. -/
example : (withFuns C fs).funs = fs ∧ (withFuns C fs).vars = C.vars := ⟨rfl, rfl⟩

/-! ## The results, by name -/

example := @val_evalT
example := @loc_resolveT
example := @src_valueT
example := @args_evalT
example := @setLocal_state
example := @append_env
example := @drop_state
example := @grow_state
example := @assign_run
example := @rebind_run
example := @assignLocal_run
example := @declLocal_run
example := @declStorage_run
example := @opAssign_run
example := @incDec_run
example := @assignIncDec_run
example := @push_run
example := @assignLocalPush_run
example := @pushOpAssign_run
example := @pushIncDec_run
example := @pop_run
example := @transfer_run
example := @send_run
example := @declMem_run
example := @rebindMem_run
example := @assignFromMem_run
example := @assignMem_run
example := @delete_run
example := @deleteMem_run
example := @assignNew_run
example := @require_run
example := @assert_run
example := @revertData_run
example := @receiverOp_run
example := @stmt_run
example := @prog_run
example := @tm_eval
example := @tm_denote
example := @tm_exhB

end Solidity.Site.Playground.GoalProof.Transport.Checks

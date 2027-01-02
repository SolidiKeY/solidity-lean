import Solidity.Correctness.Panic.Preimages.Checks
import Solidity.Correctness.Panic.Preimages.Success

/-! The storages a run passes through, also in a part that fails. A completed body passes through
its final storage (`passes_last`). Nonterminating loops contribute no turns. `good_program`
lists changes between the initial and final storage of a completed body. Listing changes in
intermediate storage remains open, even on success. See `Solidity/Correctness/Panic/Preimages.lean`. -/

namespace Solidity.Correctness.Panic.Preimages

open Solidity.Semantics.Panic
open Solidity.Semantics.IntrinsicStorage

variable {C : Contract} {Γ Δ : Ctx} {α β : Type}

/-- `p` of the state a call starts its callee in. -/
def entered {ps rs : Ctx} (σ : State C Γ) (as : Args C Γ ps) (ret : CallRet Γ rs Δ)
    (p : State C (rs ++ ps) → Prop) : Prop :=
  ∃ a, args σ as = .ok a ∧ p (ret.enterT (σ.withEnv a)).st

/-- The proposition a dispatch selects; none if the halt is not caught. -/
def selected : EvalResult Prop → Prop
  | .ok p => p
  | .error _ => False

mutual

/-- **The storages a statement passes through** from `σ`: those of the bodies and handlers it runs,
whether they complete or fail, and the storage between the append and the write of `pushOpAssign`
and `pushIncDec`. A loop that never ends counts none of its turns. The storage a statement
completes with is counted by the rest of its body (`passes`). -/
def within : {Γ Δ : Ctx} → Stmt C Γ Δ → State C Γ → Storage C → Prop
  | _, _, .ite c thn els, σ, t => ∃ v, value σ c = .ok v ∧
    if boolT v then passes thn σ t else passes els σ t
  | _, _, .call _ as ret body, σ, t => entered σ as ret fun τ => passes body τ t
  | _, _, .callRec _ _ as ret body, σ, t => entered σ as ret fun τ => passes (body ()) τ t
  | _, _, .callReceiver (E := E) _ as r body _, σ, t =>
    entered σ as (.storage (.array E) r) fun τ => passes body τ t
  | _, _, .callReceiverPush (E := E) _ as r body code _, σ, t =>
    (entered σ as (.storage (.array E) r) fun τ => passes body τ t) ∨
    ∃ o ref, Run.call as (.storage (.array E) r) body.ext (Run.program body) σ = .ok o ∧
      path o.st (.alias .here) = .ok ref ∧ passes code (o.st.drop (.push .refl)) t
  | Γ, _, .loop _ c body, σ, t =>
    let turn := fun o : Out C σ.H Γ =>
      (Run.program body o.st).map fun o' => ⟨o'.st.drop body.ext, o.ext.trans o'.ext⟩
    let test := fun o : Out C σ.H Γ => value o.st c
    (∃ n r, Loop.iterN turn test n ⟨σ, List.prefix_refl _⟩ = .inr r) ∧
    ∃ k o, Loop.iterN turn test k ⟨σ, List.prefix_refl _⟩ = .inl o ∧ value o.st c = .ok true ∧
      passes body o.st t
  | _, _, .block body, σ, t => passes body σ t
  | _, _, .tryCall ec rets ok err code pnc other as body self, σ, t =>
    if Replay.isSelf ec self σ then
      (entered σ as (.rets rets.toRet) fun τ => passes body τ t) ∨
      match Run.call as (.rets rets.toRet) body.ext (Run.program body) σ with
      | .ok o => passes ok o.st t
      | .error halt => selected (Run.catchHalt halt (fun _ => .ok (passes err σ t))
          (fun c => .ok (passes pnc (σ.withEnv
            (TEnv.append _ (code.decodeT (H := σ.H) c) σ.env)) t))
          (fun _ => .ok (passes other σ t)))
    else (ec.addr.evalT σ).1 ≠ 0 ∧ match Semantics.lookupBy (ec.keyT σ) σ.tx.ext with
      | none => False
      | some (.ok vs) => ∃ e, decode (C := C) (H := σ.H) rets vs = .ok e ∧
          passes ok (σ.withEnv (TEnv.append _ e.1 σ.env)) t
      | some (.error _) => passes err σ t
      | some (.panic c) => passes pnc (σ.withEnv
          (TEnv.append _ (code.decodeT (H := σ.H) c) σ.env)) t
      | some (.other _) => passes other σ t
  | _, _, .catchData ec rets as callee self kind _ body, σ, t =>
    (Replay.isSelf ec self σ = true ∧
      entered σ as (.rets rets.toRet) fun τ => passes callee τ t) ∨
    ∃ d bs o, Run.catchBytes ec rets as callee.ext (Run.program callee) self σ = .ok d ∧
      kind.decode d = some bs ∧ Run.litBytes bs Run.nil σ = .ok o ∧ passes body o.st t
  | _, _, .pushOpAssign _ _ _ b r, σ, t => ∃ v ref i, value σ r = .ok v ∧
    path σ b = .ok ref ∧ σ.storage.full ref = false ∧ σ.storage.pushPlace ref = some (t, i)
  | _, _, .pushIncDec _ _ b, σ, t => ∃ ref i, path σ b = .ok ref ∧
    σ.storage.full ref = false ∧ σ.storage.pushPlace ref = some (t, i)
  | _, _, .assign .., _, _ | _, _, .rebind .., _, _ | _, _, .assignLocal .., _, _
  | _, _, .declLocal .., _, _ | _, _, .declStorage .., _, _ | _, _, .opAssign .., _, _
  | _, _, .incDec .., _, _ | _, _, .assignIncDec .., _, _ | _, _, .assignLocalPush .., _, _
  | _, _, .push .., _, _ | _, _, .pop .., _, _ | _, _, .transfer .., _, _ | _, _, .send .., _, _
  | _, _, .declMem .., _, _ | _, _, .rebindMem .., _, _ | _, _, .assignFromMem .., _, _
  | _, _, .assignMem .., _, _ | _, _, .delete .., _, _ | _, _, .deleteMem .., _, _
  | _, _, .assignNew .., _, _ | _, _, .require .., _, _ | _, _, .assert .., _, _
  | _, _, .revert, _, _ | _, _, .assumeFalse, _, _ | _, _, .revertData .., _, _ => False

/-- **The storages a body passes through** from `σ`: before each statement it reaches, inside
that statement, and after its last one. -/
def passes : {Γ Δ : Ctx} → Prog C Γ Δ → State C Γ → Storage C → Prop
  | _, _, .nil, σ, t => t = σ.storage
  | _, _, .cons s P, σ, t => t = σ.storage ∨ within s σ t ∨
    ∃ o, Run.stmt s σ = .ok o ∧ passes P o.st t

end

/-- A completed body passes through its last storage. -/
theorem passes_last : {Γ Δ : Ctx} → (P : Prog C Γ Δ) → {σ : State C Γ} → {o : Out C σ.H Δ} →
    Run.program P σ = .ok o → passes P σ o.st.storage
  | _, _, .nil, _, _, h => by rw [Run.program] at h; cases h; rw [passes]
  | _, _, .cons s P, σ, _, h => by
    rw [Run.program, Run.seq] at h
    split at h
    · obtain ⟨o', h', rfl⟩ := ok_map h
      rw [passes]
      exact .inr (.inr ⟨_, ‹_›, passes_last P h'⟩)
    · cases h

open Checks in
/-- The body of `observer_misses`: its replay lists the word that the current observer misses. -/
example : ∃ o, Run.program catchBody start = .ok o ∧ passes catchBody start o.st.storage ∧
    encoded (.entry 1 0) ∈ (Replay.program catchBody start).inputs.slots := by
  obtain ⟨_, o, ran, five, _⟩ := observer_misses
  refine ⟨o, ran, passes_last _ ran, (good_program _ _ o ran).2 _ cell ?_ _
    (by rw [cell_ancestry]; exact List.mem_cons_self ..)⟩
  show value o.st.storage ≠ value start.storage
  rw [five]; decide +kernel

/-- info: 'Solidity.Correctness.Panic.Preimages.passes_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms passes_last

end Solidity.Correctness.Panic.Preimages

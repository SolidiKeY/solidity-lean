import Solidity.Semantics.Panic.Run
import Solidity.Semantics.IntrinsicStorage.Preimages.Calls

/-! The replay that lists the hash inputs of a panic-carrying run. Overview:
`Solidity/Correctness/Panic/Preimages.lean`. -/

namespace Solidity.Correctness.Panic.Preimages

open Solidity.Semantics.Panic
open Solidity.Semantics.IntrinsicStorage

namespace Replay

variable {C : Contract} {Γ Δ : Ctx}

/-! ## The definition -/

/-- The observed step's inputs with the panic-carrying step's result, a panic erased to a revert. -/
def tag (run : Semantics.Panic.Step C Γ Δ) (seen : Observe.Step C Γ Δ) : Observe.Step C Γ Δ :=
  fun σ => ⟨erase (run σ), (seen σ).inputs⟩

/-- What a step reads when it completes, and nothing otherwise. -/
def after {α : Type} (res : EvalResult α) (next : α → Inputs) : Inputs :=
  match res with
  | .ok a => next a
  | .error _ => {}

open Classical in
/-- The turns that finish the panic-carrying loop from `σ`; none if it diverges. -/
noncomputable def turns (c : Val C Γ .bool) (h : Ext Γ Δ) (body : Semantics.Panic.Step C Γ Δ)
    (σ : State C Γ) : Nat :=
  if done : ∃ n r, Loop.iterN
      (fun o : Out C σ.H Γ => (body o.st).map fun o' => ⟨o'.st.drop h, o.ext.trans o'.ext⟩)
      (fun o => value o.st c) n ⟨σ, List.prefix_refl _⟩ = .inr r
  then Classical.choose done else 0

/-- Whether a call runs the contract's own function. -/
def isSelf (ec : ExtCall C Γ) (self : Bool) (σ : State C Γ) : Bool :=
  self && decide ((ec.addr.evalT σ).1 = σ.tx.selfAddress.1) && !decide ((ec.addr.evalT σ).1 = 0)

mutual

/-- **The replay of a statement**: the current observer of the statement over the replays of its
parts, with the result of the panic-carrying run. Only a self-catch has its own replay: its
handler is the one `Panic.Run` picks. -/
noncomputable def statement : {Γ Δ : Ctx} → Stmt C Γ Δ → Observe.Step C Γ Δ
  | _, _, .ite c thn els => tag (Run.stmt (.ite c thn els))
    (Observe.Run.ite c thn.ext (program thn) els.ext (program els))
  | _, _, .call f as ret body => tag (Run.stmt (.call f as ret body))
    (Observe.Run.call as ret body.ext (program body))
  | _, _, .callRec f d as ret body => tag (Run.stmt (.callRec f d as ret body))
    (Observe.Run.call as ret (body ()).ext (program (body ())))
  | _, _, .callReceiver f as r body op => tag (Run.stmt (.callReceiver f as r body op))
    (Observe.Run.callReceiver as r body.ext (program body) op)
  | _, _, .callReceiverPush f as r body code v =>
    tag (Run.stmt (.callReceiverPush f as r body code v))
    (Observe.Run.callReceiverPush as r body.ext (program body) code.ext (program code) v)
  | _, _, .loop a c body => tag (Run.stmt (.loop a c body)) fun σ =>
    Observe.Run.loop (turns c body.ext (Run.program body) σ) c body.ext (program body) σ
  | _, _, .block body => tag (Run.stmt (.block body)) (Observe.Run.block body.ext (program body))
  | _, _, .tryCall ec rets ok err code pnc other as body self =>
    tag (Run.stmt (.tryCall ec rets ok err code pnc other as body self)) fun σ =>
      if isSelf ec self σ then
        ⟨.error .revert, Inputs.append
          (Observe.Run.call as (.rets rets.toRet) body.ext (program body) σ).inputs
          (match Run.call as (.rets rets.toRet) body.ext (Run.program body) σ with
          | .ok o => (program ok o.st).inputs
          | .error halt => after (Run.catchHalt halt (fun _ => .ok (program err σ).inputs)
              (fun c => .ok (program pnc (σ.withEnv
                (TEnv.append _ (code.decodeT (H := σ.H) c) σ.env))).inputs)
              (fun _ => .ok (program other σ).inputs)) id)⟩
      else Observe.Run.tryCall ec rets ok.ext (program ok) err.ext (program err) code pnc.ext
        (program pnc) other.ext (program other) as body.ext (program body) false σ
  | _, _, .catchData ec rets as callee self kind x body =>
    tag (Run.stmt (.catchData ec rets as callee self kind x body)) fun σ =>
      if isSelf ec self σ then
        ⟨.error .revert, Inputs.append
          (Observe.Run.call as (.rets rets.toRet) callee.ext (program callee) σ).inputs
          (after (Run.catchBytes ec rets as callee.ext (Run.program callee) self σ) fun d =>
            match kind.decode d with
            | none => {}
            | some bs => (Observe.Run.litBytes bs (program body) σ).inputs)⟩
      else Observe.Run.catchData ec rets as callee.ext (program callee) false kind body.ext
        (program body) σ
  | _, _, s@(.assign ..) | _, _, s@(.rebind ..) | _, _, s@(.assignLocal ..)
  | _, _, s@(.declLocal ..) | _, _, s@(.declStorage ..) | _, _, s@(.opAssign ..)
  | _, _, s@(.incDec ..) | _, _, s@(.pushOpAssign ..) | _, _, s@(.pushIncDec ..)
  | _, _, s@(.assignIncDec ..) | _, _, s@(.assignLocalPush ..) | _, _, s@(.push ..)
  | _, _, s@(.pop ..) | _, _, s@(.transfer ..) | _, _, s@(.send ..) | _, _, s@(.declMem ..)
  | _, _, s@(.rebindMem ..) | _, _, s@(.assignFromMem ..) | _, _, s@(.assignMem ..)
  | _, _, s@(.delete ..) | _, _, s@(.deleteMem ..) | _, _, s@(.assignNew ..)
  | _, _, s@(.require ..) | _, _, s@(.assert ..) | _, _, s@.revert | _, _, s@.assumeFalse
  | _, _, s@(.revertData ..) => tag (Run.stmt s) (Observe.statement 0 s)

/-- **The replay of a body.** -/
noncomputable def program : {Γ Δ : Ctx} → Prog C Γ Δ → Observe.Step C Γ Δ
  | _, _, .nil => Observe.Run.nil
  | _, _, .cons s P => Observe.Run.seq (statement s) (program P)

end

end Replay
end Solidity.Correctness.Panic.Preimages

import Solidity.Calculus.Assumptions
import Solidity.Calculus.PaymentWitness

namespace Solidity.CallPatterns

/-- An empty-calldata, full-gas value call with a typed success destination.
The intrinsic statement already has a printer for the low-level call. -/
structure ValueCall (C : Contract) (Γ : Ctx) where
  success : Idx Γ (.val .bool)
  recipient : Simple C Γ .uint
  amount : Simple C Γ .uint

namespace ValueCall

variable {C : Contract} {Γ : Ctx}

/-- The intrinsic operation behind the value-call pattern. -/
def stmt (call : ValueCall C Γ) : Stmt C Γ Γ :=
  .send call.success (.simple call.recipient) (.simple call.amount) true

/-- The deterministic specification books the value on acceptance.
A refused payment changes only the success destination. -/
def result (call : ValueCall C Γ) (σ : State C Γ) : Out C σ.H Γ :=
  let recipient := call.recipient.evalT σ
  let amount := call.amount.evalT σ
  if σ.canPay recipient amount then
    ⟨(σ.pay recipient amount.1).setLocal call.success (true : Bool), List.prefix_refl _⟩
  else
    ⟨σ.setLocal call.success (false : Bool), List.prefix_refl _⟩

/-- Exact deterministic execution of the value call. -/
theorem run (call : ValueCall C Γ) (σ : State C Γ) :
    call.stmt.runR σ = .ok (call.result σ) := by
  change TRun.send call.success (.simple call.recipient) (.simple call.amount) σ = _
  rw [PaymentWitness.send_run]
  let paid := σ.pay (call.recipient.evalT σ) (call.amount.evalT σ).1
  have booked (accepted : Bool) :
      (⟨({ σ with net := if accepted then paid.net else σ.net,
                   selfBalance := if accepted then paid.selfBalance else σ.selfBalance
         }).setLocal call.success accepted, List.prefix_refl _⟩ : Out C σ.H Γ) =
        if accepted then ⟨paid.setLocal call.success (true : Bool), List.prefix_refl _⟩
        else ⟨σ.setLocal call.success (false : Bool), List.prefix_refl _⟩ := by
    cases accepted <;> rfl
  exact congrArg Except.ok (booked (σ.canPay (call.recipient.evalT σ) (call.amount.evalT σ)))

/-- At the callback boundary the call uses SolKey’s full-gas send diamond.
The exit invariant, all possible resumptions, and refusal are obligations. -/
theorem callbackDiamond (call : ValueCall C Γ) (J : StateInv C)
    (σ : State C Γ) (post : State C Γ → Prop)
    (exit : ∀ paid, TRun.transfer (.simple call.recipient) (.simple call.amount) σ =
      .ok paid → J.at paid.st)
    (resume : ∀ paid st nt sb,
      TRun.transfer (.simple call.recipient) (.simple call.amount) σ = .ok paid →
      J.at (paid.st.havoc st nt sb) →
      post ((paid.st.havoc st nt sb).setLocal call.success (true : Bool)))
    (refused : post (σ.setLocal call.success (false : Bool))) :
    ∀ o, ExecS J σ call.stmt o → o.after .diamond post :=
  PaymentWitness.sendWithCallbackDiamond J true (Bool.or_true _) σ call.success call.recipient
    call.amount post exit resume refused

/-- Every allowed resumption preserves the ledger and caller balance immediately
after booking a successful payment. -/
def accountingPremises (call : ValueCall C Γ) (J : StateInv C)
    (σ : State C Γ) : List ProtocolPremise :=
  [⟨.balanceAccounting, ∀ paid st nt sb,
    TRun.transfer (.simple call.recipient) (.simple call.amount) σ = .ok paid →
    J.at (paid.st.havoc st nt sb) → nt = paid.st.net ∧ sb = paid.st.selfBalance⟩]

/-- Under the named accounting premise, successful callback resumptions
keep the booked payment and may change storage. Refusal leaves the payment
unbooked. The exit obligation is the callback taclet's invariant premise. -/
theorem callbackAccounting (call : ValueCall C Γ) (J : StateInv C)
    (σ : State C Γ)
    (exit : ∀ paid, TRun.transfer (.simple call.recipient) (.simple call.amount) σ =
      .ok paid → J.at paid.st) :
    ProtocolProof (call.accountingPremises J σ)
      (∀ o, ExecS J σ call.stmt o → o.after .diamond (fun τ =>
        τ = σ.setLocal call.success (false : Bool) ∨
        ∃ paid st, TRun.transfer (.simple call.recipient) (.simple call.amount) σ = .ok paid ∧
          τ = (paid.st.havoc st paid.st.net paid.st.selfBalance).setLocal
            call.success (true : Bool))) := by
  intro premises
  have accounting : ∀ paid st nt sb,
      TRun.transfer (.simple call.recipient) (.simple call.amount) σ = .ok paid →
      J.at (paid.st.havoc st nt sb) → nt = paid.st.net ∧ sb = paid.st.selfBalance :=
    premises _ (List.Mem.head [])
  apply call.callbackDiamond J σ _ exit
  · intro paid st nt sb ran resumes
    obtain ⟨rfl, rfl⟩ := accounting paid st nt sb ran resumes
    exact Or.inr ⟨paid, st, ran, rfl⟩
  · exact Or.inl rfl

end ValueCall
end Solidity.CallPatterns

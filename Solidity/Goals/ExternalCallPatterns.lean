import Solidity.Tools.Goal
import Solidity.Calculus.CallPatterns.ERC20Ledger
import Solidity.Calculus.CallPatterns.Value

/-! Typed external-call patterns: OpenZeppelin SafeERC20 `transfer`,
`transferFrom` and `approve`, ERC-20 `balanceOf`, and the plain value call,
each sound with respect to the existing external-call semantics under exactly
its named protocol assumptions (`Solidity.ProtocolAssumption`), which
`verify --deny`/`--require` read by key. -/

namespace Solidity.Goals

open Solidity Solidity.Goal Solidity.CallPatterns Solidity.Semantics

/-- The patterns are sound under their named premises, each premise is needed,
and denying a named premise refuses a proof whose type lists it. -/
@[goal Solidity.CallPatterns.externalCallPatterns_sound "xc1-external-call-patterns"]
def externalCallPatterns : Prop :=
  -- SafeERC20 without callbacks: the modelled `try` runs as SafeERC20's
  -- `_callOptionalReturn` under `standardERC20` …
  (∀ (C : Contract) (Γ : Ctx) (c : SafeCall C Γ) (σ : State C Γ),
    ProtocolProof (c.safePremises σ) (c.stmt.runR σ = c.safeResult σ)) ∧
  -- … and not without it: a call that returns no data is accepted by the
  -- specification (at a nonzero address) and reverts in the model.
  (∀ (C : Contract) (Γ : Ctx) (c : SafeCall C Γ) (σ : State C Γ),
    c.outcome σ = some (.ok []) → c.stmt.runR σ ≠ c.safeResult σ) ∧
  -- SafeERC20 with callbacks: under `noCallbackDuringCall`, with the invariant
  -- holding where control leaves, the call reverts or ends in its own state.
  (∀ (C : Contract) (Γ : Ctx) (c : SafeCall C Γ) (J : StateInv C) (σ : State C Γ),
    J.at σ → ProtocolProof [⟨.noCallbackDuringCall, SafeCall.NoCallback J σ⟩]
      (∀ o, ExecS J σ c.stmt o → o.after .box (· = σ))) ∧
  -- `balanceOf` reads the returned word, with no premise.
  (∀ (C : Contract) (Γ : Ctx) (c : BalanceOf C Γ) (σ : State C Γ),
    c.stmt.runR σ = c.result σ) ∧
  -- Token accounting, assumptions about the token on a ghost ledger (the
  -- semantics keeps no token state): a receiver gains the amount under
  -- `balanceAccounting` and `noFeeOnTransfer`, a sender loses it under
  -- `balanceAccounting` …
  (∀ (m : TokenMove) (self : Nat), m.dst = self →
    ProtocolProof [m.accountingPremise, m.feePremise] (m.post self = m.pre self + m.amount)) ∧
  (∀ (m : TokenMove) (self : Nat), m.src = self →
    ProtocolProof [m.accountingPremise] (m.post self = m.pre self - m.amount)) ∧
  -- … and a fee-charging token that keeps the accounting breaks the receiver's mirror.
  (∃ m : TokenMove, m.Accounting ∧ m.post m.dst ≠ m.pre m.dst + m.amount) ∧
  -- The plain value call: exact without callbacks; with callbacks, under
  -- `balanceAccounting` a successful payment stays booked.
  (∀ (C : Contract) (Γ : Ctx) (call : ValueCall C Γ) (σ : State C Γ),
    call.stmt.runR σ = .ok (call.result σ)) ∧
  (∀ (C : Contract) (Γ : Ctx) (call : ValueCall C Γ) (J : StateInv C) (σ : State C Γ),
    (∀ paid, TRun.transfer (.simple call.recipient) (.simple call.amount) σ = .ok paid →
      J.at paid.st) →
    ProtocolProof (call.accountingPremises J σ)
      (∀ o, ExecS J σ call.stmt o → o.after .diamond (fun τ =>
        τ = σ.setLocal call.success (false : Bool) ∨
        ∃ paid st, TRun.transfer (.simple call.recipient) (.simple call.amount) σ = .ok paid ∧
          τ = (paid.st.havoc st paid.st.net paid.st.selfBalance).setLocal
            call.success (true : Bool)))) ∧
  -- Policy: denying any key a proof lists refuses it; requiring one it
  -- does not list refuses it too.
  (∀ (used : List ProtocolAssumption) (key : ProtocolAssumption),
    key ∈ used → ProtocolAssumption.allows [] [key] used = false) ∧
  (∀ (used : List ProtocolAssumption) (key : ProtocolAssumption),
    key ∉ used → ProtocolAssumption.allows [key] [] used = false)

end Solidity.Goals

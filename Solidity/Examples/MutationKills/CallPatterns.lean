import Solidity.Calculus.CallPatterns.ERC20Ledger
import Solidity.Calculus.CallPatterns.Value
import Solidity.Semantics.StaticInvocation

/-!
# Mutation kills: external-call patterns

Each theorem states a property of a definition of `Calculus/CallPatterns/ERC20.lean`,
`ERC20Ledger.lean` or `Value.lean` that fails under a one-change mutant of that
definition, although the modules naming the definition still checked under it, some
only once a proof script was repaired (mutation run of the protocol in
`docs/audits/direction-tools/mutation-run/`).
-/

namespace Solidity.Examples.MutationKills.CallPatterns

open Solidity.CallPatterns Semantics

variable {C : Contract} {Γ : Ctx}

/-! ## SafeERC20 calls -/

/-- `approve(spender, amount)` calls the token's `approve`, the spender first. -/
theorem approve_calls_approve (token spender amount : Simple C Γ .uint) (σ : State C Γ) :
    (SafeCall.ext ⟨token, .approve spender amount⟩).keyT σ =
      ⟨token.evalT σ, "approve", [.uint (spender.evalT σ), .uint (amount.evalT σ)]⟩ := rfl

/-- SafeERC20 reverts on a token without code (address `0`). -/
theorem no_code_reverts (c : SafeCall C Γ) (σ : State C Γ) (h : (c.token.evalT σ).1 = 0) :
    c.safeResult σ = .error .revert := by
  simp [SafeCall.resultBy, SafeCall.outcome, h, safeAccepts]

/-- A token that answers with a word meets `standardERC20`, whatever the word: the premise
does not assume that the answer is `true`. -/
theorem answer_is_standard (c : SafeCall C Γ) (σ : State C Γ) {w : Word} {ws : List Word}
    (h : c.outcome σ = some (.ok (w :: ws))) : c.StandardReturn σ := by
  simp [SafeCall.StandardReturn, h]

/-- An invariant that pins the call's global state meets `noCallbackDuringCall`. -/
theorem pinned_noCallback (σ : State C Γ) (pay : Bool) :
    SafeCall.NoCallback ⟨(· = σ.withEnv (Δ := []) ()), pay⟩ σ := by
  intro st nt sb h
  simp only [StateInv.at, State.havoc, State.withEnv, State.mk.injEq] at h ⊢
  simp_all

/-! ## `balanceOf` -/

/-- `balanceOf(owner)` asks the token for the owner's balance. -/
theorem balanceOf_asks_owner (c : BalanceOf C Γ) (σ : State C Γ) :
    c.ext.keyT σ = ⟨c.token.evalT σ, "balanceOf", [.uint (c.owner.evalT σ)]⟩ := rfl

/-- `balanceOf` is a static call: its frame leaves this contract's storage unchanged. -/
theorem balanceOf_keeps_storage (c : BalanceOf C Γ) {σ τ : State C Γ}
    {result : StaticInvocation.Outcome} (h : StaticInvocation.Frame c.ext.mode σ result τ) :
    τ.storage = σ.storage := h.storage

/-- The pattern prints as its source: the returned word `b` is stored in `x`, and each
failure reverts. -/
theorem balanceOf_prints :
    Stmt.toStr [.user "a", .user "x"]
      (BalanceOf.stmt ⟨.local .here, .lit 2 rfl, .there .here⟩ :
        Stmt StandardExample [.val .uint, .val .uint] _) =
    "try address(a).balanceOf(2) returns (uint b) { x = b; } \
      catch Error(string memory) { revert(); } catch Panic(uint) { revert(); } \
      catch { revert(); }" := by decide +kernel

/-! ## Token balances -/

/-- A self transfer is never accounted: debit and credit are of two holders. -/
theorem self_transfer_not_accounted (m : TokenMove) (h : m.src = m.dst) : ¬ m.Accounting :=
  fun a => a.1 h

/-- An accounted move leaves a bystander's balance unchanged. -/
theorem bystander_unchanged (m : TokenMove) (h : m.Accounting) {a : Nat} (hs : a ≠ m.src)
    (hd : a ≠ m.dst) : m.post a = m.pre a := h.2.2.2 a hs hd

/-- `transferFrom(src, to, amount)` debits its `src` argument by the amount. -/
theorem transferFrom_debits_src (token src to amount : Simple C Γ .uint) (σ : State C Γ)
    {pre post : TokenLedger} {credit : Nat} {m : TokenMove}
    (h : SafeCall.move ⟨token, .transferFrom src to amount⟩ σ pre post credit = some m) :
    ProtocolProof [m.accountingPremise] (post (src.evalT σ).1.toNat =
      pre (src.evalT σ).1.toNat - (amount.evalT σ).1.toNat) := by
  cases h
  exact TokenMove.mirror_out _ _ rfl

/-- An accounted `transfer` credits its receiver `credit`, which need not be the amount sent:
a token may take a fee. -/
theorem transfer_credits_credit (token to amount : Simple C Γ .uint) (σ : State C Γ)
    {pre post : TokenLedger} {credit : Nat} {m : TokenMove}
    (h : SafeCall.move ⟨token, .transfer to amount⟩ σ pre post credit = some m)
    (books : m.Accounting) :
    post (to.evalT σ).1.toNat = pre (to.evalT σ).1.toNat + credit := by
  cases h
  exact books.2.2.1

/-- An accounted `transferFrom` credits its receiver `credit`, which need not be the amount
sent: a token may take a fee. -/
theorem transferFrom_credits_credit (token src to amount : Simple C Γ .uint) (σ : State C Γ)
    {pre post : TokenLedger} {credit : Nat} {m : TokenMove}
    (h : SafeCall.move ⟨token, .transferFrom src to amount⟩ σ pre post credit = some m)
    (books : m.Accounting) :
    post (to.evalT σ).1.toNat = pre (to.evalT σ).1.toNat + credit := by
  cases h
  exact books.2.2.1

/-! ## The plain value call -/

/-- A value call forwards all the gas: its recipient may call back even when a `transfer`
or a `send` may not. -/
theorem valueCall_may_call_back (call : ValueCall C Γ) (pay : Bool) :
    call.stmt.forksIn pay = true := by
  simp [ValueCall.stmt, Stmt.forksIn]

/-- info: 'Solidity.Examples.MutationKills.CallPatterns.approve_calls_approve' depends on axioms: [propext] -/
#guard_msgs in #print axioms approve_calls_approve
/-- info: 'Solidity.Examples.MutationKills.CallPatterns.no_code_reverts' depends on axioms: [propext] -/
#guard_msgs in #print axioms no_code_reverts
/-- info: 'Solidity.Examples.MutationKills.CallPatterns.answer_is_standard' depends on axioms: [propext] -/
#guard_msgs in #print axioms answer_is_standard
/-- info: 'Solidity.Examples.MutationKills.CallPatterns.pinned_noCallback' depends on axioms: [propext] -/
#guard_msgs in #print axioms pinned_noCallback
/-- info: 'Solidity.Examples.MutationKills.CallPatterns.balanceOf_asks_owner' depends on axioms: [propext] -/
#guard_msgs in #print axioms balanceOf_asks_owner
/-- info: 'Solidity.Examples.MutationKills.CallPatterns.balanceOf_keeps_storage' depends on axioms: [propext] -/
#guard_msgs in #print axioms balanceOf_keeps_storage
/-- info: 'Solidity.Examples.MutationKills.CallPatterns.balanceOf_prints' depends on axioms: [propext] -/
#guard_msgs in #print axioms balanceOf_prints
/-- info: 'Solidity.Examples.MutationKills.CallPatterns.self_transfer_not_accounted' does not depend on any axioms -/
#guard_msgs in #print axioms self_transfer_not_accounted
/-- info: 'Solidity.Examples.MutationKills.CallPatterns.bystander_unchanged' does not depend on any axioms -/
#guard_msgs in #print axioms bystander_unchanged
/-- info: 'Solidity.Examples.MutationKills.CallPatterns.transferFrom_debits_src' depends on axioms: [propext] -/
#guard_msgs in #print axioms transferFrom_debits_src
/-- info: 'Solidity.Examples.MutationKills.CallPatterns.transfer_credits_credit' depends on axioms: [propext] -/
#guard_msgs in #print axioms transfer_credits_credit
/-- info: 'Solidity.Examples.MutationKills.CallPatterns.transferFrom_credits_credit' depends on axioms: [propext] -/
#guard_msgs in #print axioms transferFrom_credits_credit
/-- info: 'Solidity.Examples.MutationKills.CallPatterns.valueCall_may_call_back' depends on axioms: [propext] -/
#guard_msgs in #print axioms valueCall_may_call_back

end Solidity.Examples.MutationKills.CallPatterns

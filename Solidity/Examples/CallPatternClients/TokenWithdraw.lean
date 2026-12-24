import Solidity.Calculus.CallPatterns.Sound
import Solidity.Semantics.CallbackUnwk
import Solidity.Tools.Run
import Solidity.Calculus.Surface

/-!
# A vault that pays out tokens and lowers its booked amount

Client of the goal `Solidity.Goals.externalCallPatterns`: `withdraw(v)`
requires `v <= booked`, lowers `booked` and pays by the SafeERC20 pattern.

**The token's ledger is an assumption about the token, not state of the
model**: the semantics keeps no token balance. `pre`, `post` and `credit` are
ghosts the theorems quantify over; `balanceAccounting` is the one protocol
premise on them. That a reverted transaction and a token that does not answer
`true` move nothing is the reading `ledgerAfter`, a definition no key denies.

* Without callbacks `withdraw` returns with `booked` lowered by `v` or reverts,
  with no premise (`withdraw_result`); `standardERC20` is what makes the choice
  between the two SafeERC20's (`withdraw_exact`, `withdraw_exact_needs`).
* If the vault held at least `booked` tokens before, it does after
  (`withdraw_covered`). `balanceAccounting` is the only protocol premise; it
  includes that the caller is not the vault. A fee taken from the receiver does
  not matter (any `credit` will do, `fee_from_receiver`); one charged to the
  vault on top of `v` breaks the premise and can break the claim (`fee_from_sender`).
* `callFirst` calls before it lowers `booked` and has the same runs without
  callbacks (`callFirst_eq`). Where control leaves the contract, `withdraw`
  shows the callee the lowered `booked`, `callFirst` the old one
  (`withdraw_exit`, `callFirst_exit`). Once the token has moved the amount, a
  vault that held `booked` covers the first (`withdraw_exit_covered`); one that
  held exactly `booked` does not cover the second, for `0 < v <= booked`
  (`callFirst_exit_uncovered`).
* `ignoring` drops the token's answer: `booked` falls where the token answers
  `false` and, by `ledgerAfter`, moves nothing (`ignoring_loses`).
-/

namespace Solidity.Examples.CallPatternClients.TokenWithdraw

open Solidity.CallPatterns Semantics

/-- The vault: `withdraw`, the order with the call first, and the control that ignores the token's
answer. -/
def Vault : Contract := contract!{
  uint booked; address asset;
  function withdraw(uint v) external {
    require(v <= booked);
    booked -= v;
    address token = asset;
    try I(token).transfer (msg.sender, v) returns (bool ok) { require(ok); } catch { revert(); }
  }
  function withdrawCallFirst(uint v) external {
    require(v <= booked);
    address token = asset;
    try I(token).transfer (msg.sender, v) returns (bool ok) { require(ok); } catch { revert(); }
    booked -= v;
  }
  function withdrawIgnoring(uint v) external {
    require(v <= booked);
    booked -= v;
    address token = asset;
    try I(token).transfer (msg.sender, v) returns (bool ok) { } catch { revert(); }
  }
}
local instance : InContract := ⟨Vault⟩

open scoped Scoped

/-- The frame a withdrawal starts in: `v`. -/
abbrev Entry : Ctx := [.val .uint]
/-- The frame the call is made in: `token`, `v`. -/
abbrev Calling : Ctx := .val .uint :: Entry
/-- `require(v <= booked);` -/
def checkBooked : Stmt Vault Entry Entry :=
  .require (.binop .le rfl rfl (.simple (.local .here)) (.read (.root "booked" rfl)))
/-- `booked -= v;` -/
def lower {Γ : Ctx} (v : Idx Γ (.val .uint)) : Stmt Vault Γ Γ :=
  .opAssign .sub rfl rfl (.root "booked" rfl) (.simple (.local v))
/-- `address token = asset;` -/
def loadToken : Stmt Vault Entry Calling :=
  .declLocal .uint (.user "token") (some (.read (.root "asset" rfl)))
/-- `token.safeTransfer(msg.sender, v)`. -/
def call : SafeCall Vault Calling :=
  ⟨.local .here, .transfer (.env .msgSender rfl) (.local (.there .here))⟩
/-- `try I(token).transfer(msg.sender, v) returns (bool ok) { } catch { revert(); }`. -/
def ignoringCall : Stmt Vault Calling Calling :=
  .tryCall call.ext SafeCall.okBinder .nil SafeCall.revertProg .none SafeCall.revertProg
    SafeCall.revertProg .nil .nil false
/-- The body of `withdraw`. -/
def withdraw : Prog Vault Entry Calling :=
  .cons checkBooked (.cons (lower .here) (.cons loadToken (.cons call.stmt .nil)))
/-- The body of `withdrawCallFirst`. -/
def callFirst : Prog Vault Entry Calling :=
  .cons checkBooked (.cons loadToken (.cons call.stmt (.cons (lower (.there .here)) .nil)))
/-- The body of `withdrawIgnoring`. -/
def ignoring : Prog Vault Entry Calling :=
  .cons checkBooked (.cons (lower .here) (.cons loadToken (.cons ignoringCall .nil)))

/-! The first two bodies are their source (the callback theorems read their syntax); a call of each
function, at the argument `5`, runs its body. -/

example : (sol{ uint v = 5; require(v <= booked); booked -= v; address token = asset;
    try I(token).transfer (msg.sender, v) returns (bool ok) { require(ok); } catch { revert(); } }
    : Prog Vault [] _) =
    .cons (.declLocal .uint (.user "v") (some (.simple (.lit 5 rfl)))) withdraw := rfl
example : (sol{ uint v = 5; require(v <= booked); address token = asset;
    try I(token).transfer (msg.sender, v) returns (bool ok) { require(ok); } catch { revert(); }
    booked -= v; } : Prog Vault [] _) =
    .cons (.declLocal .uint (.user "v") (some (.simple (.lit 5 rfl)))) callFirst := rfl

/-- The argument `5`. -/
def five : Args Vault [] Entry := Args.nil.snoc .uint (.user "v") (.simple (.lit 5 rfl))
example : (sol{ withdraw(5); } : Prog Vault [] []).runR =
    (Prog.cons (.call "withdraw" five .none withdraw) .nil).runR := rfl
example : (sol{ withdrawCallFirst(5); } : Prog Vault [] []).runR =
    (Prog.cons (.call "withdrawCallFirst" five .none callFirst) .nil).runR := rfl
example : (sol{ withdrawIgnoring(5); } : Prog Vault [] []).runR =
    (Prog.cons (.call "withdrawIgnoring" five .none ignoring) .nil).runR := rfl

/-- The vault's storage: `booked`, `asset`. -/
def stored (b a : PrimTy.uint.Denote) : Storage Vault := .cons (.prim b) (.cons (.prim a) .nil)
def booked {Γ : Ctx} (σ : State Vault Γ) : PrimTy.uint.Denote :=
  match σ.storage with | .cons (.prim b) _ => b
def asset {Γ : Ctx} (σ : State Vault Γ) : PrimTy.uint.Denote :=
  match σ.storage with | .cons _ (.cons (.prim a) _) => a
/-- `b - v` where it does not underflow. -/
def less (b v : PrimTy.uint.Denote) : PrimTy.uint.Denote :=
  if h : v.1 ≤ b.1 then
    ⟨b.1 - v.1, by
      have hb := b.2; have hv := v.2
      simp only [PrimTy.inRange, decide_eq_true_eq] at hb hv ⊢
      omega⟩
  else b
theorem less_val {b v : PrimTy.uint.Denote} (h : v.1 ≤ b.1) : (less b v).1 = b.1 - v.1 := by
  simp only [less, h, dite_true]

/-- The parameter `v`. -/
def amount (σ : State Vault Entry) : PrimTy.uint.Denote := σ.env.1
/-- The state with `booked` lowered by the local `v`. -/
def lowered {Γ : Ctx} (v : Idx Γ (.val .uint)) (σ : State Vault Γ) : State Vault Γ :=
  σ.withStorage (stored (less (booked σ) (TEnv.get v σ.env)) (asset σ))
/-- The state with `token` read into its local. -/
def loaded (σ : State Vault Entry) : State Vault Calling := σ.push (t := .val .uint) (asset σ)

theorem check_run (σ : State Vault Entry) : checkBooked.runR σ =
    if (amount σ).1 ≤ (booked σ).1 then .ok ⟨σ, List.prefix_refl _⟩ else .error .revert := by
  rcases σ with ⟨_ | ⟨⟨b⟩, _ | ⟨⟨a⟩, ⟨⟩⟩⟩, H, h, ⟨v, e⟩, n, s, t⟩
  show (if decide (v.1 ≤ b.1) = true then _ else _) = _
  simp only [decide_eq_true_eq]; rfl
theorem lower_run {Γ : Ctx} (i : Idx Γ (.val .uint)) (σ : State Vault Γ)
    (h : (TEnv.get i σ.env).1 ≤ (booked σ).1) :
    (lower i).runR σ = .ok ⟨lowered i σ, List.prefix_refl _⟩ := by
  rcases σ with ⟨_ | ⟨⟨b⟩, _ | ⟨⟨a⟩, ⟨⟩⟩⟩, H, hp, e, n, s, t⟩
  have key : compoundT .sub .uint b.1 (TEnv.get i e).1 = some (less b (TEnv.get i e)) := by
    have hr := (less b (TEnv.get i e)).2
    rw [show (less b (TEnv.get i e)).1 = b.1 - (TEnv.get i e).1 from less_val h] at hr
    show PrimTy.ofInt? .uint (b.1 - (TEnv.get i e).1) = _
    simp only [PrimTy.ofInt?, hr, dite_true]
    exact congrArg some (Subtype.ext (less_val h).symm)
  show (do let new ← TRes.ofOpt (compoundT .sub .uint b.1 (TEnv.get i e).1); _) = _
  rw [key]; rfl
theorem load_run (σ : State Vault Entry) :
    loadToken.runR σ = .ok ⟨loaded σ, List.prefix_refl _⟩ := by
  rcases σ with ⟨_ | ⟨⟨b⟩, _ | ⟨⟨a⟩, ⟨⟩⟩⟩, H, h, e, n, s, t⟩
  rfl
/-- The state `withdraw` makes the call in, and returns in. -/
def after (σ : State Vault Entry) : State Vault Calling := loaded (lowered .here σ)
/-- The specification: `booked` lowered when `v <= booked` and the token's outcome is accepted, a
revert otherwise. -/
def result (accepts : Option ExtResult → Bool) (σ : State Vault Entry) :
    TRes (Out Vault σ.H Calling) :=
  if (amount σ).1 ≤ (booked σ).1 ∧ accepts (call.outcome (after σ)) = true then
    .ok ⟨after σ, List.prefix_refl _⟩ else .error .revert

/-- `Prog.run_cons_ok`, spelled with `runR` for `rw`. -/
theorem cons_ok {Γ Γ₁ Γ₂ : Ctx} {s : Stmt Vault Γ Γ₁} {P : Prog Vault Γ₁ Γ₂} {σ : State Vault Γ}
    {o : Out Vault σ.H Γ₁} (h : s.runR σ = .ok o) : (Prog.cons s P).runR σ =
      (P.runR o.st).map fun o' => ⟨o'.st, o.ext.trans o'.ext⟩ := Prog.run_cons_ok h
theorem cons_error {Γ Γ₁ Γ₂ : Ctx} {s : Stmt Vault Γ Γ₁} {P : Prog Vault Γ₁ Γ₂}
    {σ : State Vault Γ} {e : THalt} (h : s.runR σ = .error e) :
    (Prog.cons s P).runR σ = .error e := by
  change TRun.seq s.runR P.runR σ = _; simp only [TRun.seq, h]
theorem check_cons (P : Prog Vault Entry Calling) (σ : State Vault Entry) :
    (Prog.cons checkBooked P).runR σ =
      if (amount σ).1 ≤ (booked σ).1 then P.runR σ else .error .revert := by
  by_cases h : (amount σ).1 ≤ (booked σ).1
  · rw [cons_ok (o := ⟨σ, List.prefix_refl _⟩) (by rw [check_run, if_pos h]), if_pos h]
    cases P.runR σ <;> rfl
  · rw [cons_error (by rw [check_run, if_neg h]), if_neg h]

/-- `withdraw` runs as the call does, by whatever reading `accepts` of the token's outcome. -/
theorem withdraw_by {accepts : Option ExtResult → Bool} (σ : State Vault Entry)
    (hc : call.stmt.runR (after σ) = SafeCall.resultBy accepts call (after σ)) :
    withdraw.runR σ = result accepts σ := by
  unfold withdraw result
  unfold SafeCall.resultBy at hc
  rw [check_cons]
  by_cases h : (amount σ).1 ≤ (booked σ).1
  · rw [if_pos h, cons_ok (lower_run .here σ h), cons_ok (load_run _)]
    change Except.map _ (Except.map _ ((Prog.cons call.stmt .nil).runR (after σ))) = _
    by_cases ha : accepts (call.outcome (after σ)) = true
    · rw [if_pos ⟨h, ha⟩, cons_ok (hc.trans (if_pos ha))]; rfl
    · rw [if_neg (fun x => ha x.2), cons_error (hc.trans (if_neg ha))]; rfl
  · rw [if_neg h, if_neg (fun x => h x.1)]
/-- `withdraw` runs as the strict reading of the token's answer, unconditionally. -/
theorem withdraw_strict (σ : State Vault Entry) : withdraw.runR σ = result strictAccepts σ :=
  withdraw_by σ (call.run _)
/-- The premise of `withdraw_exact`: the token's call does not succeed without data. -/
def premises (σ : State Vault Entry) : List ProtocolPremise := call.safePremises (after σ)

/-- Without callbacks and under `standardERC20`, `withdraw` lowers `booked` exactly when
`v <= booked` and SafeERC20 accepts the transfer, and reverts otherwise (from the goal's first clause). -/
theorem withdraw_exact (σ : State Vault Entry) :
    ProtocolProof (premises σ) (withdraw.runR σ = result safeAccepts σ) :=
  fun holds => withdraw_by σ (externalCallPatterns_sound.1 _ _ call (after σ) holds)
/-- The premise is needed: SafeERC20 accepts an empty return, the modelled call reverts. -/
theorem withdraw_exact_needs (σ : State Vault Entry) (h : (amount σ).1 ≤ (booked σ).1)
    (empty : call.outcome (after σ) = some (.ok [])) : withdraw.runR σ ≠ result safeAccepts σ := by
  rw [withdraw_strict]
  simp [result, h, empty, strictAccepts, safeAccepts]
/-- The contract's state after the transaction: a halted one is rolled back. -/
def committed (σ : State Vault Entry) (r : TRes (Out Vault σ.H Calling)) : State Vault [] :=
  match r with
  | .ok o => o.st.withEnv (Δ := []) ()
  | .error _ => σ.withEnv (Δ := []) ()

/-- A run returns with `booked` lowered by `v` and nothing else changed, or it reverts and nothing
changes. -/
def LowersOrReverts (σ : State Vault Entry) (r : TRes (Out Vault σ.H Calling)) : Prop :=
  ((amount σ).1 ≤ (booked σ).1 ∧ r = .ok ⟨after σ, List.prefix_refl _⟩ ∧
      (booked (after σ)).1 = (booked σ).1 - (amount σ).1 ∧ committed σ r =
        (σ.withStorage (stored (booked (after σ)) (asset σ))).withEnv (Δ := []) ()) ∨
    (r = .error .revert ∧ committed σ r = σ.withEnv (Δ := []) ())
/-- The result of `withdraw` without callbacks; no protocol premise is used, so none is listed. -/
theorem withdraw_result (σ : State Vault Entry) :
    ProtocolProof [] (LowersOrReverts σ (withdraw.runR σ)) := by
  intro _
  rw [withdraw_strict]
  unfold LowersOrReverts result
  split
  · next h => exact .inl ⟨h.1, rfl, less_val h.1, rfl⟩
  · exact .inr ⟨rfl, rfl⟩

/-- The token move of the withdrawal, on a ghost ledger; `credit` is what the caller receives. -/
def moved (σ : State Vault Entry) (pre post : TokenLedger) (credit : Nat) : TokenMove :=
  ⟨pre, post, σ.tx.selfAddress.1.toNat, σ.tx.msgSender.1.toNat, (amount σ).1.toNat, credit⟩
/-- It is the move the goal's pattern names for the call. -/
example (σ : State Vault Entry) (pre post : TokenLedger) (credit : Nat) :
    call.move (after σ) pre post credit = some (moved σ pre post credit) := rfl
/-- The token's ledger after a run, a reading of the token and not of the model: `post` when the
transaction returned and the token answered `true`, else `pre`. -/
def ledgerAfter (σ : State Vault Entry) (r : TRes (Out Vault σ.H Calling))
    (pre post : TokenLedger) : TokenLedger :=
  match r with
  | .ok _ => if strictAccepts (call.outcome (after σ)) then post else pre
  | .error _ => pre
/-- The vault's address, as the ledger reads it. -/
def self (σ : State Vault Entry) : Nat := σ.tx.selfAddress.1.toNat
theorem lowered_nat (σ : State Vault Entry) (h : (amount σ).1 ≤ (booked σ).1) :
    (booked (after σ)).1.toNat = (booked σ).1.toNat - (amount σ).1.toNat := by
  have hv := (amount σ).2
  simp only [PrimTy.inRange, decide_eq_true_eq] at hv
  have hl : (booked (after σ)).1 = (booked σ).1 - (amount σ).1 := less_val h
  omega
/-- The premise of `withdraw_covered`: `balanceAccounting` of the move, and nothing on the fee. -/
def coverPremises (m : TokenMove) : List ProtocolPremise := [m.accountingPremise]
/-- The goal's sender clause at the withdrawal: the vault loses the amount. -/
theorem debited (σ : State Vault Entry) (pre post : TokenLedger) (credit : Nat) :
    ProtocolProof (coverPremises (moved σ pre post credit))
      (post (self σ) = pre (self σ) - (amount σ).1.toNat) := by
  obtain ⟨_, _, _, _, _, out, _⟩ := externalCallPatterns_sound
  exact out (moved σ pre post credit) (self σ) rfl

/-- If the vault holds at least `booked` tokens before `withdraw`, it does after, whether the
withdrawal returns or reverts, for every `credit`. -/
theorem withdraw_covered (σ : State Vault Entry) (pre post : TokenLedger) (credit : Nat)
    (covered : (booked σ).1.toNat ≤ pre (self σ)) :
    ProtocolProof (coverPremises (moved σ pre post credit))
      ((booked (committed σ (withdraw.runR σ))).1.toNat ≤
        ledgerAfter σ (withdraw.runR σ) pre post (self σ)) := by
  intro holds
  rw [withdraw_strict]
  unfold result
  split
  · next h =>
    show (booked (after σ)).1.toNat ≤
      (if strictAccepts (call.outcome (after σ)) then post else pre) (self σ)
    rw [if_pos h.2, debited σ pre post credit holds, lowered_nat σ h.1]; omega
  · exact covered
/-- Denying a premise `withdraw_covered` lists refuses its proof, by the goal's policy clause. -/
theorem withdraw_covered_denied (m : TokenMove) :
    ∀ key ∈ (coverPremises m).map ProtocolPremise.assumption,
      ProtocolAssumption.allows [] [key] ((coverPremises m).map ProtocolPremise.assumption) =
        false := by
  obtain ⟨_, _, _, _, _, _, _, _, _, deny, _⟩ := externalCallPatterns_sound
  exact fun key listed => deny _ key listed

/-- Without callbacks the order does not matter: the two bodies have the same runs. -/
theorem callFirst_eq (σ : State Vault Entry) : callFirst.runR σ = withdraw.runR σ := by
  have hc := call.run (loaded σ)
  unfold SafeCall.resultBy at hc
  rw [withdraw_strict]
  unfold callFirst result
  rw [check_cons]
  by_cases h : (amount σ).1 ≤ (booked σ).1
  · rw [if_pos h, cons_ok (load_run _)]
    by_cases ha : strictAccepts (call.outcome (after σ)) = true
    · rw [if_pos ⟨h, ha⟩, cons_ok (hc.trans (if_pos ha)),
        cons_ok (lower_run (.there .here) (loaded σ) h)]; rfl
    · rw [if_neg (fun x => ha x.2), cons_error (hc.trans (if_neg ha))]; rfl
  · rw [if_neg h, if_neg (fun x => h x.1)]
/-- `callFirst` has `withdraw_result`'s result, with no premise. -/
theorem callFirst_result (σ : State Vault Entry) :
    ProtocolProof [] (LowersOrReverts σ (callFirst.runR σ)) :=
  callFirst_eq σ ▸ withdraw_result σ
/-- `callFirst` has `withdraw_exact`'s result under the same premise. -/
theorem callFirst_exact (σ : State Vault Entry) :
    ProtocolProof (premises σ) (callFirst.runR σ = result safeAccepts σ) :=
  fun holds => (callFirst_eq σ).trans (withdraw_exact σ holds)

/-- The call breaks the callback invariant exactly when it is false where the call is made. -/
theorem call_violated {J : StateInv Vault} {σ : State Vault Calling} :
    ExecS J σ call.stmt .violated ↔ ¬ J.at σ := by
  refine ⟨fun h => ?_, fun h => .tryViolated h⟩
  unfold SafeCall.stmt at h
  generalize hs : (Stmt.tryCall call.ext SafeCall.okBinder SafeCall.requireOk SafeCall.revertProg
    .none SafeCall.revertProg SafeCall.revertProg .nil .nil false : Stmt Vault _ _) = s at h
  generalize ho : (COut.violated : COut Vault σ.H Calling) = o at h
  cases h <;> (try cases hs) <;> (try (rename_i hf; simp [Stmt.forksIn] at hf; done))
  case tryRevert | tryDecode => cases ho
  case tryViolated hJ => exact hJ
  case tryOk hp _ => rcases SafeCall.execP_requireOk hp with rfl | rfl <;> cases ho
  case tryError hp _ | tryPanic hp _ | tryOther hp _ =>
    rw [SafeCall.execP_revert hp] at ho; cases ho
theorem exec_cons_violated {J : StateInv Vault} {Γ Γ₁ Γ₂ : Ctx} {σ : State Vault Γ}
    {s : Stmt Vault Γ Γ₁} {P : Prog Vault Γ₁ Γ₂} : ExecP J σ (.cons s P) .violated ↔
      ExecS J σ s .violated ∨ ∃ o, ExecS J σ s (.ok o) ∧ ExecP J o.st P .violated := by
  refine ⟨fun h => ?_, fun h => h.elim .violated fun ⟨_, hs, hp⟩ => .cons hs hp⟩
  rcases Solidity.CallbackUnwk.cons_cases J σ s P h with ⟨a, b, hs, hp, e⟩ | ⟨_, _, e⟩ | ⟨hs, _⟩
  · cases b <;> cases e; exact .inr ⟨a, hs, hp⟩
  · cases e
  · exact .inl hs
/-- A statement that forks nowhere breaks no invariant itself. -/
theorem det_violated {J : StateInv Vault} {Γ Γ₁ Γ₂ : Ctx} {σ : State Vault Γ}
    {s : Stmt Vault Γ Γ₁} {P : Prog Vault Γ₁ Γ₂} (hs : s.forksIn J.pay = false) :
    ExecP J σ (.cons s P) .violated ↔ ∃ o, s.runR σ = .ok o ∧ ExecP J o.st P .violated := by
  have det : ExecS J σ s (.ofRes (s.runR σ)) := .det hs
  rw [exec_cons_violated]
  constructor
  · rintro (h | ⟨o, h, hp⟩) <;> have e := h.eq_run_of_forksIn hs <;>
      change _ = COut.ofRes (s.runR σ) at e <;> cases hr : s.runR σ <;> rw [hr] at e <;> cases e
    exact ⟨o, rfl, hp⟩
  · rintro ⟨o, h, hp⟩
    rw [h] at det
    exact .inr ⟨o, det, hp⟩
theorem step_violated {J : StateInv Vault} {Γ Γ₁ Γ₂ : Ctx} {σ : State Vault Γ}
    {s : Stmt Vault Γ Γ₁} {P : Prog Vault Γ₁ Γ₂} {o : Out Vault σ.H Γ₁}
    (hs : s.forksIn J.pay = false) (hr : s.runR σ = .ok o) :
    ExecP J σ (.cons s P) .violated ↔ ExecP J o.st P .violated := by
  rw [det_violated hs, hr]
  exact ⟨fun ⟨_, e, hp⟩ => by cases e; exact hp, fun hp => ⟨_, rfl, hp⟩⟩
theorem call_cons_violated {J : StateInv Vault} {Γ : Ctx} {σ : State Vault Calling}
    {P : Prog Vault Calling Γ} (hP : ∀ τ, ¬ ExecP J τ P .violated) :
    ExecP J σ (.cons call.stmt P) .violated ↔ ¬ J.at σ := by
  rw [exec_cons_violated, call_violated]
  exact ⟨fun h => h.elim id fun ⟨_, _, hp⟩ => absurd hp (hP _), .inl⟩
theorem check_violated {J : StateInv Vault} {σ : State Vault Entry} {P : Prog Vault Entry Calling} :
    ExecP J σ (.cons checkBooked P) .violated ↔
      (amount σ).1 ≤ (booked σ).1 ∧ ExecP J σ P .violated := by
  by_cases h : (amount σ).1 ≤ (booked σ).1
  · rw [step_violated rfl ((check_run σ).trans (if_pos h))]
    exact (and_iff_right h).symm
  · simp [det_violated (J := J) (σ := σ) (s := checkBooked) rfl, check_run, h]
/-- With callbacks, control leaves `withdraw` in the state where `booked` is already lowered:
that is where the invariant is owed. -/
theorem withdraw_exit (J : StateInv Vault) (σ : State Vault Entry) :
    ExecP J σ withdraw .violated ↔ (amount σ).1 ≤ (booked σ).1 ∧ ¬ J.at (after σ) :=
  check_violated.trans <| and_congr_right fun h =>
    (step_violated rfl (lower_run .here σ h)).trans <| (step_violated rfl (load_run _)).trans <|
      call_cons_violated fun _ => nofun
/-- With callbacks, control leaves `callFirst` with `booked` not lowered yet. -/
theorem callFirst_exit (J : StateInv Vault) (σ : State Vault Entry) :
    ExecP J σ callFirst .violated ↔ (amount σ).1 ≤ (booked σ).1 ∧ ¬ J.at σ :=
  check_violated.trans <| and_congr_right fun _ => (step_violated rfl (load_run σ)).trans <|
    call_cons_violated (σ := loaded σ) fun _ hp =>
      have ⟨_, _, hn⟩ := (det_violated rfl).1 hp
      nomatch hn
/-- The invariant that `held` tokens cover `booked`. -/
def coveredBy (held : Nat) : StateInv Vault := ⟨fun τ => (booked τ).1.toNat ≤ held, true⟩

/-- If the vault held at least `booked`, then once the token has moved the amount it covers the
`booked` a callee of `withdraw` reads. -/
theorem withdraw_exit_covered (σ : State Vault Entry) (pre post : TokenLedger) (credit : Nat)
    (covered : (booked σ).1.toNat ≤ pre (self σ)) :
    ProtocolProof (coverPremises (moved σ pre post credit))
      (¬ ExecP (coveredBy (post (self σ))) σ withdraw .violated) := by
  intro holds
  rw [withdraw_exit]
  refine fun ⟨h, broken⟩ => broken (show (booked (after σ)).1.toNat ≤ post (self σ) from ?_)
  rw [debited σ pre post credit holds, lowered_nat σ h]; omega

/-- A callee of `callFirst` reads a `booked` the vault does not cover once the token has moved the
amount, if the vault held exactly `booked` and `0 < v <= booked`. -/
theorem callFirst_exit_uncovered (σ : State Vault Entry) (pre post : TokenLedger) (credit : Nat)
    (tight : pre (self σ) = (booked σ).1.toNat) (pos : 0 < (amount σ).1)
    (h : (amount σ).1 ≤ (booked σ).1) :
    ProtocolProof (coverPremises (moved σ pre post credit))
      (ExecP (coveredBy (post (self σ))) σ callFirst .violated) := by
  intro holds
  rw [callFirst_exit]
  refine ⟨h, fun kept => ?_⟩
  have kept : (booked σ).1.toNat ≤ post (self σ) := kept
  rw [debited σ pre post credit holds] at kept; omega
/-- `withdraw(4)` by address 2 on the vault 3 with `booked == 10`, the token 7 answering `r`. -/
def start (r : ExtResult) : State Vault Entry :=
  ({ State.init Vault with
      storage := stored ⟨10, rfl⟩ ⟨7, rfl⟩
      tx := { msgSender := ⟨2, rfl⟩, selfAddress := ⟨3, rfl⟩
              ext := [(⟨⟨7, rfl⟩, "transfer", [.uint ⟨2, rfl⟩, .uint ⟨4, rfl⟩]⟩, r)] } }
    : State Vault []).push (t := .val .uint) ⟨4, rfl⟩
/-- A ledger of the vault 3 and the caller 2. -/
def ledger (vault caller : Nat) : TokenLedger :=
  fun a => if a = 3 then vault else if a = 2 then caller else 0

/-- **Control**: the token answers `false`; `ignoring` returns, `booked` fell and no tokens
moved under the reading `ledgerAfter`, where `withdraw` reverts. -/
theorem ignoring_loses : ∃ (σ : State Vault Entry) (o : Out Vault σ.H Calling),
    call.outcome (after σ) = some (.ok [⟨0, rfl⟩]) ∧ ignoring.runR σ = .ok o ∧
      (booked o.st).1 < (booked σ).1 ∧
      (∀ pre post, ledgerAfter σ (ignoring.runR σ) pre post = pre) ∧
      withdraw.runR σ = .error .revert :=
  ⟨start (.ok [⟨0, rfl⟩]), ⟨after (start (.ok [⟨0, rfl⟩])), List.prefix_refl _⟩, rfl, rfl,
    by decide, fun _ _ => rfl, rfl⟩
/-- A token that keeps a fee from the receiver meets `withdraw_covered`'s premise in a withdrawal
that returns. -/
theorem fee_from_receiver : ∃ (σ : State Vault Entry) (pre post : TokenLedger) (credit : Nat),
    (booked σ).1.toNat ≤ pre (self σ) ∧ (moved σ pre post credit).Accounting ∧
      ¬ (moved σ pre post credit).FeeFree ∧
      withdraw.runR σ = .ok ⟨after σ, List.prefix_refl _⟩ :=
  ⟨start (.ok [⟨1, rfl⟩]), ledger 10 0, ledger 6 3, 3, by decide,
    ⟨by decide, rfl, rfl, fun a h3 h2 => by
      have h3 : a ≠ 3 := h3
      have h2 : a ≠ 2 := h2
      simp [moved, ledger, h3, h2]⟩,
    by simp [TokenMove.FeeFree, moved, amount, start]; decide, by rw [withdraw_strict]; rfl⟩

/-- `balanceAccounting` is needed: a token that charges the vault one more than `v` breaks it, and
a withdrawal that returns leaves the vault below `booked`. -/
theorem fee_from_sender : ∃ (σ : State Vault Entry) (pre post : TokenLedger),
    (booked σ).1.toNat ≤ pre (self σ) ∧ pre (self σ) = post (self σ) + (amount σ).1.toNat + 1 ∧
      (∀ credit, ¬ (moved σ pre post credit).Accounting) ∧
      withdraw.runR σ = .ok ⟨after σ, List.prefix_refl _⟩ ∧
      ¬ (booked (committed σ (withdraw.runR σ))).1.toNat ≤
        ledgerAfter σ (withdraw.runR σ) pre post (self σ) :=
  ⟨start (.ok [⟨1, rfl⟩]), ledger 10 0, ledger 5 4, by decide, by decide,
    fun _ h => absurd (show 5 = 10 - 4 from h.2.1) (by decide), by rw [withdraw_strict]; rfl,
    by rw [withdraw_strict]; decide⟩

/-! ## Keys, policy and axioms -/

example (σ : State Vault Entry) : ProtocolPremise.reportKeys (premises σ) = ["standardERC20"] := rfl
example (m : TokenMove) : ProtocolPremise.reportKeys (coverPremises m) = ["balanceAccounting"] := rfl
/-- Denying `noFeeOnTransfer` does not refuse `withdraw_covered`: it is not listed. -/
example (m : TokenMove) : ProtocolAssumption.allows [] [.noFeeOnTransfer]
    ((coverPremises m).map ProtocolPremise.assumption) = true := rfl

/-- info: 'Solidity.Examples.CallPatternClients.TokenWithdraw.withdraw_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms withdraw_exact
/-- info: 'Solidity.Examples.CallPatternClients.TokenWithdraw.withdraw_exact_needs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms withdraw_exact_needs
/-- info: 'Solidity.Examples.CallPatternClients.TokenWithdraw.withdraw_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms withdraw_result
/-- info: 'Solidity.Examples.CallPatternClients.TokenWithdraw.withdraw_covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms withdraw_covered
/-- info: 'Solidity.Examples.CallPatternClients.TokenWithdraw.withdraw_covered_denied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms withdraw_covered_denied
/-- info: 'Solidity.Examples.CallPatternClients.TokenWithdraw.callFirst_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms callFirst_exact
/-- info: 'Solidity.Examples.CallPatternClients.TokenWithdraw.callFirst_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms callFirst_result
/-- info: 'Solidity.Examples.CallPatternClients.TokenWithdraw.withdraw_exit_covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms withdraw_exit_covered
/-- info: 'Solidity.Examples.CallPatternClients.TokenWithdraw.callFirst_exit_uncovered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms callFirst_exit_uncovered
/-- info: 'Solidity.Examples.CallPatternClients.TokenWithdraw.ignoring_loses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ignoring_loses
/-- info: 'Solidity.Examples.CallPatternClients.TokenWithdraw.fee_from_receiver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fee_from_receiver
/-- info: 'Solidity.Examples.CallPatternClients.TokenWithdraw.fee_from_sender' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fee_from_sender

end Solidity.Examples.CallPatternClients.TokenWithdraw

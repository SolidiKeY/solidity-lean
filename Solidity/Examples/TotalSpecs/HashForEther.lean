import Solidity.Examples.Benchmark.Swc.HashForEther
import Solidity.Examples.Benchmark.Swc.HashForEtherFixed
import Solidity.Examples.SumInvariants.Withdrawal
import Solidity.Examples.TotalSpecs.Support

/-!
# SWC-100 `HashForEther`: when each version pays

`withdrawWinnings` and `_sendWinnings` of the ports `Benchmark/Swc/HashForEther.lean`
(`Vulnerable`) and `Benchmark/Swc/HashForEtherFixed.lean` (`Fixed`), at run level (`Prog.run`)
and as total specifications.

**When a call returns.** In both versions `withdrawWinnings` returns exactly when
`msg.sender % 2^32 = 0` and the transfer of the whole balance returns
(`withdrawWinnings_returns_iff`). The second condition does not always hold. The balance always
covers itself, so funds never fail, but the model asks its table of call outcomes (`TTx.ext`)
whether the recipient refuses: the transfer returns exactly when the caller accepts
(`transfer_returns_iff`, `CallerAccepts`). An address without an entry accepts
(`callerAccepts_of_noEntries`); `Fixed.withdrawWinnings_refused` is a winner whose call reverts.

**What a returning call does** (`PaysAll`). It empties the contract and the caller's ledger entry
falls by the whole balance. A self-call is its own case: it changes nothing.

**The flaw.** `_sendWinnings` has no check. In the vulnerable version a direct call pays any
accepting caller, also one whose low 32 bits are not 0 (`sendWinnings_pays_loser`). For a caller
other than the contract it returns and empties the contract exactly when the caller accepts
(`sendWinnings_empties_iff`); without that condition the claim is false
(`sendWinnings_not_always`).

**Not in the run semantics.** Visibility: a run does not ask whether a function may be called from
outside. The theorems on `_sendWinnings();` speak of a call that only the vulnerable version
exposes, where the function is `public`; in the fixed version it is `internal`. Callbacks:
`Prog.run` takes the recipient of a transfer to change nothing.
-/
namespace Solidity.Examples.TotalSpecs.HashForEther
open Semantics PaymentConditions SumInvariants SumInvariants.Withdrawal
open MappingSum (word_bounds)

section Shared
variable {C : Contract} {Γ : Ctx}

/-- `uint32(msg.sender) == 0`: the low 32 bits of the caller are 0. -/
def Winner (σ : State C Γ) : Prop := σ.tx.msgSender.val % 2 ^ 32 = 0
/-- The caller does not refuse a payment of the whole balance. -/
def CallerAccepts (σ : State C Γ) : Prop := RecipientAccepts σ σ.tx.msgSender σ.selfBalance
/-- The ledger entry of `a`. -/
def entry (σ : State C Γ) (a : Word) : Int := (lookupBy a σ.net).getD 0
/-- `σ` without its locals, after the whole balance is paid to the caller. -/
def paidOut (σ : State C Γ) : State C [] := σ.glob.pay σ.tx.msgSender σ.selfBalance.val

/-- Without entries in the table of call outcomes every caller accepts. -/
theorem callerAccepts_of_noEntries {σ : State C Γ} (h : σ.tx.ext = []) : CallerAccepts σ :=
  (recipient_iff ..).2 (.inl (by rw [h]; rfl))

/-- **A payment of the whole balance to the caller**: from `σ` to `τ`. -/
structure PaysAll (σ τ : State C []) : Prop where
  empties : σ.tx.msgSender ≠ σ.tx.selfAddress → τ.selfBalance.val = 0
  books : σ.tx.msgSender ≠ σ.tx.selfAddress →
    entry τ σ.tx.msgSender = entry σ σ.tx.msgSender - σ.selfBalance.val
  others : ∀ a, a ≠ σ.tx.msgSender → entry τ a = entry σ a
  storage : τ.storage = σ.storage
  /-- A self-call changes nothing. -/
  self : σ.tx.msgSender = σ.tx.selfAddress → τ = σ

theorem paidOut_paysAll (σ : State C []) : PaysAll σ (paidOut σ) where
  empties h := (pay_balance (Int.le_refl _)).trans ((if_neg h).trans (Int.sub_self _))
  books h := by
    show (lookupBy _ (State.pay _ _ _).net).getD 0 = _
    unfold State.pay; dsimp only [State.glob]
    rw [if_neg fun e => h (Subtype.ext e), lookupBy_setBy_self]; rfl
  others a h := by
    show (lookupBy a (State.pay _ _ _).net).getD 0 = _
    unfold State.pay; dsimp only [State.glob]
    split
    · rfl
    · rw [lookupBy_setBy_ne h]; rfl
  storage := rfl
  self h := by
    have h' := congrArg Subtype.val h
    unfold paidOut State.pay
    rw [if_pos (by exact h'), if_pos (by exact h')]; rfl

/-- `payable(msg.sender).transfer(address(this).balance);`, last in its program. -/
theorem payAll_ends (σ : State C Γ) {Q : State C Γ → Prop}
    (h : ∀ t, t.glob = paidOut σ → Q t) :
    Ends σ (TRun.seq (TRun.transfer (.simple (.env .msgSender rfl)) (.simple (.env .selfBalance rfl)))
      TRun.nil) (CallerAccepts σ) Q := by
  have e : (σ.canPay σ.tx.msgSender σ.selfBalance = true) = CallerAccepts σ :=
    propext ((canPay_iff ..).trans ⟨And.right, fun h => ⟨Int.le_refl _, h⟩⟩)
  rw [← e]
  exact Ends.transfer (r := .env .msgSender rfl) (a := .env .selfBalance rfl) fun _ => h _ rfl

/-- `Ends.call` for a function without a result, called as a statement. -/
theorem call_ends (σ : State C Γ) {ps Γf : Ctx} {args : Args C Γ ps} {a : TEnv C σ.H ps}
    {ext : Ext ([] ++ ps) Γf} {body : TStep C ([] ++ ps) Γf} {b : Prop} {Q : State C Γ → Prop}
    (ha : args.evalT σ = .ok a)
    (h : Ends (σ.withEnv a) body b fun t => ∀ e, Q (t.withEnv e)) :
    Ends σ (TRun.seq (TRun.call args .none ext body) TRun.nil) b Q :=
  Ends.call (ext := ext) ha h

/-- `uint32(w)`, the remainder that the cast keeps, never fails. -/
theorem cast32 (w : Word) : ∃ v : Word, v.val = w.val % 2 ^ 32 ∧
    PrimTy.uint.ofInt? (Int.tmod w.val 4294967296) = some v := by
  have hb := word_bounds w
  have hr : PrimTy.uint.inRange (w.val % 4294967296) = true :=
    decide_eq_true ⟨by omega, by have := hb.2; omega⟩
  exact ⟨⟨_, hr⟩, rfl, by rw [Int.tmod_eq_emod_of_nonneg hb.1, PrimTy.ofInt?, dif_pos hr]⟩

/-- `require(uint32(msg.sender) == 0);`, the cast captured in a local, and then `next`. -/
theorem guard_ends (σ : State C Γ) {Δ : Ctx} {hm hn he hf h₁ h₂} {b : Prop}
    {next : TStep C (.val .uint :: Γ) Δ} {Q : State C Δ → Prop}
    (h : ∀ v, Ends (σ.push (t := .val .uint) v) next b Q) :
    Ends σ (TRun.seq (TRun.declLocal .uint (some (.binop (p := .uint) .mod hm hn
        (.simple (.env .msgSender h₁)) (.simple (.lit 4294967296 h₂)))))
      (TRun.seq (TRun.require (.binop .eqB he hf (.simple (.local .here)) (.simple (.lit 0 rfl))))
        next)) (Winner σ ∧ b) Q := by
  obtain ⟨v, hv, hc⟩ := cast32 σ.tx.msgSender
  refine .seq (o := ⟨σ.push (t := .val .uint) v, List.prefix_refl _⟩) ?_ ?_
  · show (TRes.ofOpt (PrimTy.uint.ofInt? (Int.tmod σ.tx.msgSender.val 4294967296)) >>= _) = _
    rw [hc]; rfl
  by_cases hw : Winner σ
  · refine .seq (o := ⟨σ.push (t := .val .uint) v, List.prefix_refl _⟩) ?_ ?_
    · show (if boolT (decide (v.val = 0)) then _ else _) = _
      rw [decide_eq_true (hv.trans hw)]; rfl
    · rw [show (Winner σ ∧ b) = b from propext (and_iff_right hw)]; exact h v
  · refine .stop ?_ fun h' => hw h'.1
    show (if boolT (decide (v.val = 0)) then _ else _) = _
    rw [decide_eq_false fun e => hw (hv.symm.trans e)]; rfl

/-! ### As formulas -/

/-- `msg.sender % 4294967296 = 0`, the clause of the ports (`cdlIn!` has no `%`). -/
def winner : Fml C [] :=
  .eq (p := .uint) (.app2 (.binop .mod rfl) (.app0 (.env .msgSender)) (.app0 (.lit ⟨4294967296, rfl⟩)))
    (.app0 (.lit ⟨0, rfl⟩))

theorem holds_winner (σ : State C []) : holds σ winner ↔ Winner σ := by
  obtain ⟨v, hv, hc⟩ := cast32 σ.tx.msgSender
  have e : (Tm.denote σ (.app2 (.binop .mod rfl) (.app0 (.env .msgSender))
      (.app0 (.lit ⟨4294967296, rfl⟩))) : Option Word) = some v := hc
  rw [winner, holds_eq, e]
  exact ⟨fun h => hv.symm.trans (congrArg Subtype.val (Option.some.inj h)),
    fun h => congrArg some (Subtype.ext (hv.trans h))⟩

/-- `⟨ P ⟩ true` where `P` returns or reverts: `P` returns. -/
theorem holds_returns {P : Prog C [] Γ} {σ : State C []} {b : Prop} {Q : State C Γ → Prop}
    (h : Ends σ (fun σ => Prog.run σ P) b Q) : holds σ (.modal .diamond P .nil .tt) ↔ b := by
  refine (holds_modal_iff ..).trans ?_
  unfold Prog.runSt; unfold Ends at h; dsimp only at h
  revert h; cases Prog.run σ P with
  | ok o => exact fun h => ⟨fun _ => h.1, fun _ => ⟨trivial, fun e => nomatch e⟩⟩
  | error e => rintro ⟨h, rfl⟩; exact ⟨fun h' => (nomatch h'.1), fun h' => (h h').elim⟩

/-- A total specification from the ends of the runs of a body that pays the whole balance. -/
theorem total_of_ends {Γf : Ctx} {body : Prog C [] Γf} {b : State C [] → Prop} {req : Fml C []}
    {ens frame : Fml C Olds}
    (h : ∀ σ, Ends σ (fun σ => Prog.run σ body) (b σ) (·.glob = paidOut σ))
    (hq : ∀ σ, holds σ req ↔ b σ)
    (he : ∀ σ : State C [], holds ((paidOut σ).withOlds [] σ.net σ.storage) (.and ens frame)) :
    TotalSpec (.none (Γ := Γ)) body req ens frame where
  normal σ hσ := by
    obtain ⟨o, hr⟩ := (h σ).iff.2 ((hq σ).1 hσ)
    show Modality.diamond.afterRunTR _ ((Prog.run σ body).map _)
    rw [hr]
    refine ⟨?_, fun e => nomatch e⟩
    show holds (State.withOlds [] σ.net σ.storage o.st.glob) _
    rw [((h σ).ok hr).2]; exact he σ
  revert σ hσ := ⟨.revert, (h σ).reverts fun hb => hσ ((hq σ).2 hb), .inl rfl⟩

/-- What `PaysAll` says in the formulas of `ensures` and the frame. -/
theorem PaysAll.fml {σ τ : State C []} (h : PaysAll σ τ) :
    ((¬ some σ.tx.msgSender = some σ.tx.selfAddress → some τ.selfBalance = some ⟨0, rfl⟩) ∧
      (some σ.tx.msgSender = some σ.tx.selfAddress →
        some (decide (entry τ σ.tx.msgSender = entry σ σ.tx.msgSender)) = some true)) ∧
    ∀ a, ¬ some a = some σ.tx.msgSender → some (decide (entry τ a = entry σ a)) = some true :=
  ⟨⟨fun hs => congrArg some (Subtype.ext (h.empties fun e => hs (congrArg some e))),
    fun hs => congrArg some (decide_eq_true (by rw [h.self (Option.some.inj hs)]))⟩,
    fun a ha => congrArg some (decide_eq_true (h.others a fun e => ha (congrArg some e)))⟩
end Shared

open scoped Scoped

/-! ## The fixed version -/
namespace Fixed
open Solidity.Examples.Benchmark.Swc.HashForEtherFixed
local instance : InContract := ⟨HashForEther⟩

def withdrawCall : Fml HashForEther [] := dl!{ [ withdrawWinnings(); ] true }

/-- Every run of `payable(msg.sender).transfer(address(this).balance);`. -/
theorem transfer_ends (σ : State HashForEther []) :
    Ends σ (fun σ => Prog.run σ sol{ payable(msg.sender).transfer(address(this).balance); })
      (CallerAccepts σ) (· = paidOut σ) := by
  apply Ends.of_steps; simp only [Prog.runC, Stmt.runC]; exact payAll_ends _ fun _ h => h

/-- Every run of the body of `withdrawWinnings`. -/
theorem withdrawBody_ends (σ : State HashForEther []) :
    Ends σ (fun σ => Prog.run σ (call_part% 2 withdrawCall)) (Winner σ ∧ CallerAccepts σ)
      (·.glob = paidOut σ) := by
  apply Ends.of_steps; simp only [Prog.runC, Stmt.runC]
  exact guard_ends _ fun v => call_ends (args := .nil) _ rfl (payAll_ends _ fun _ h _ => h)

/-- Every run of `withdrawWinnings();`: it pays a winner who accepts, and otherwise reverts. -/
theorem withdrawWinnings_ends (σ : State HashForEther []) :
    Ends σ (fun σ => Prog.run σ sol{ withdrawWinnings(); }) (Winner σ ∧ CallerAccepts σ)
      (· = paidOut σ) := by
  apply Ends.of_steps; simp only [Prog.runC, Stmt.runC]
  exact call_ends (args := .nil) _ rfl
    (guard_ends _ fun v => call_ends (args := .nil) _ rfl (payAll_ends _ fun _ h _ _ => h))

/-- The transfer of the whole balance returns exactly when the caller accepts it: funds never
fail. -/
theorem transfer_returns_iff (σ : State HashForEther []) :
    (∃ o, Prog.run σ sol{ payable(msg.sender).transfer(address(this).balance); } = .ok o) ↔
      CallerAccepts σ := (transfer_ends σ).iff

/-- **`withdrawWinnings` returns exactly when** the low 32 bits of the caller are 0 and the
transfer of the whole balance returns. -/
theorem withdrawWinnings_returns_iff (σ : State HashForEther []) :
    (∃ o, Prog.run σ sol{ withdrawWinnings(); } = .ok o) ↔
      σ.tx.msgSender.val % 2 ^ 32 = 0 ∧
        ∃ o, Prog.run σ sol{ payable(msg.sender).transfer(address(this).balance); } = .ok o := by
  rw [transfer_returns_iff]; exact (withdrawWinnings_ends σ).iff

/-- **The effect of `withdrawWinnings`**: the whole balance is paid to the caller. -/
theorem withdrawWinnings_paysAll {σ : State HashForEther []} {o}
    (run : Prog.run σ sol{ withdrawWinnings(); } = .ok o) : PaysAll σ o.st := by
  rw [((withdrawWinnings_ends σ).ok run).2]; exact paidOut_paysAll σ

/-- `requires` a winner and that the transfer returns; `ensures` that the contract is empty unless
it called itself, and then its entry is kept; the frame is every other ledger entry. How far the
caller's entry falls is `withdrawWinnings_paysAll`: `\old` has no balance. -/
theorem withdrawWinnings_total :
    TotalSpec (call_part% 1 withdrawCall) (call_part% 2 withdrawCall)
      (.and winner cdlIn![]{ ⟨ payable(msg.sender).transfer(address(this).balance); ⟩ true })
      cdlIn![old, oldNet]{ (msg.sender != this → address(this).balance == 0) ∧
        (msg.sender == this → net(msg.sender) = net(oldNet, msg.sender)) }
      cdlIn![old, oldNet]{ ∀ uint a; (a != msg.sender → net(a) = net(oldNet, a)) } :=
  total_of_ends withdrawBody_ends
    (fun σ => and_congr (holds_winner σ) (holds_returns (transfer_ends σ))) fun σ =>
    (paidOut_paysAll σ).fml

/-- **A self-call** that returns changes nothing: no balance, no ledger entry. -/
theorem withdrawWinnings_self {σ : State HashForEther []} {o}
    (self : σ.tx.msgSender = σ.tx.selfAddress)
    (run : Prog.run σ sol{ withdrawWinnings(); } = .ok o) : o.st = σ :=
  (withdrawWinnings_paysAll run).self self

/-- **The second condition can fail**: a winner, not the contract, refuses the payment, and
`withdrawWinnings` reverts. -/
theorem withdrawWinnings_refused : ∃ σ : State HashForEther [],
    σ.tx.msgSender.val % 2 ^ 32 = 0 ∧ σ.tx.msgSender ≠ σ.tx.selfAddress ∧
      Prog.run σ sol{ withdrawWinnings(); } = .error .revert := by
  refine ⟨{ State.init HashForEther with
    selfBalance := ⟨5, rfl⟩
    tx := { msgSender := ⟨4294967296, rfl⟩, selfAddress := ⟨2, rfl⟩,
            ext := [(sendKey ⟨4294967296, rfl⟩ ⟨5, rfl⟩, .panic ⟨0, by decide⟩)] } },
    rfl, by decide, (withdrawWinnings_ends _).reverts fun h => ?_⟩
  exact absurd h.2 (by unfold CallerAccepts RecipientAccepts; decide)
end Fixed

/-! ## The vulnerable version -/
namespace Vulnerable
open Solidity.Examples.Benchmark.Swc.HashForEther
local instance : InContract := ⟨HashForEther⟩

def withdrawCall : Fml HashForEther [] := dl!{ [ withdrawWinnings(); ] true }

/-- Every run of `payable(msg.sender).transfer(address(this).balance);`. -/
theorem transfer_ends (σ : State HashForEther []) :
    Ends σ (fun σ => Prog.run σ sol{ payable(msg.sender).transfer(address(this).balance); })
      (CallerAccepts σ) (· = paidOut σ) := by
  apply Ends.of_steps; simp only [Prog.runC, Stmt.runC]; exact payAll_ends _ fun _ h => h

/-- Every run of the body of `withdrawWinnings`. -/
theorem withdrawBody_ends (σ : State HashForEther []) :
    Ends σ (fun σ => Prog.run σ (call_part% 2 withdrawCall)) (Winner σ ∧ CallerAccepts σ)
      (·.glob = paidOut σ) := by
  apply Ends.of_steps; simp only [Prog.runC, Stmt.runC]
  exact guard_ends _ fun v => call_ends (args := .nil) _ rfl (payAll_ends _ fun _ h _ => h)

/-- Every run of `withdrawWinnings();`: it pays a winner who accepts, and otherwise reverts. -/
theorem withdrawWinnings_ends (σ : State HashForEther []) :
    Ends σ (fun σ => Prog.run σ sol{ withdrawWinnings(); }) (Winner σ ∧ CallerAccepts σ)
      (· = paidOut σ) := by
  apply Ends.of_steps; simp only [Prog.runC, Stmt.runC]
  exact call_ends (args := .nil) _ rfl
    (guard_ends _ fun v => call_ends (args := .nil) _ rfl (payAll_ends _ fun _ h _ _ => h))

/-- The transfer of the whole balance returns exactly when the caller accepts it: funds never
fail. -/
theorem transfer_returns_iff (σ : State HashForEther []) :
    (∃ o, Prog.run σ sol{ payable(msg.sender).transfer(address(this).balance); } = .ok o) ↔
      CallerAccepts σ := (transfer_ends σ).iff

/-- **`withdrawWinnings` returns exactly when** the low 32 bits of the caller are 0 and the
transfer of the whole balance returns. -/
theorem withdrawWinnings_returns_iff (σ : State HashForEther []) :
    (∃ o, Prog.run σ sol{ withdrawWinnings(); } = .ok o) ↔
      σ.tx.msgSender.val % 2 ^ 32 = 0 ∧
        ∃ o, Prog.run σ sol{ payable(msg.sender).transfer(address(this).balance); } = .ok o := by
  rw [transfer_returns_iff]; exact (withdrawWinnings_ends σ).iff

/-- **The effect of `withdrawWinnings`**: the whole balance is paid to the caller. -/
theorem withdrawWinnings_paysAll {σ : State HashForEther []} {o}
    (run : Prog.run σ sol{ withdrawWinnings(); } = .ok o) : PaysAll σ o.st := by
  rw [((withdrawWinnings_ends σ).ok run).2]; exact paidOut_paysAll σ

/-- `requires` a winner and that the transfer returns; `ensures` that the contract is empty unless
it called itself, and then its entry is kept; the frame is every other ledger entry. How far the
caller's entry falls is `withdrawWinnings_paysAll`: `\old` has no balance. -/
theorem withdrawWinnings_total :
    TotalSpec (call_part% 1 withdrawCall) (call_part% 2 withdrawCall)
      (.and winner cdlIn![]{ ⟨ payable(msg.sender).transfer(address(this).balance); ⟩ true })
      cdlIn![old, oldNet]{ (msg.sender != this → address(this).balance == 0) ∧
        (msg.sender == this → net(msg.sender) = net(oldNet, msg.sender)) }
      cdlIn![old, oldNet]{ ∀ uint a; (a != msg.sender → net(a) = net(oldNet, a)) } :=
  total_of_ends withdrawBody_ends
    (fun σ => and_congr (holds_winner σ) (holds_returns (transfer_ends σ))) fun σ =>
    (paidOut_paysAll σ).fml

/-! ### `_sendWinnings`, called directly -/
def sendCall : Fml HashForEther [] := dl!{ [ _sendWinnings(); ] true }

/-- Every run of `_sendWinnings();`: it pays whoever accepts, and otherwise reverts. -/
theorem sendWinnings_ends (σ : State HashForEther []) :
    Ends σ (fun σ => Prog.run σ sol{ _sendWinnings(); }) (CallerAccepts σ) (· = paidOut σ) := by
  apply Ends.of_steps; simp only [Prog.runC, Stmt.runC]
  exact call_ends (args := .nil) _ rfl (payAll_ends _ fun _ h _ => h)

/-- **The flaw**: `_sendWinnings();` pays the whole balance to an accepting caller whose low 32
bits are not 0, for whom `withdrawWinnings();` reverts. -/
theorem sendWinnings_pays_loser {σ : State HashForEther []}
    (loser : σ.tx.msgSender.val % 2 ^ 32 ≠ 0) (accepts : CallerAccepts σ) :
    (∃ o, Prog.run σ sol{ _sendWinnings(); } = .ok o ∧ PaysAll σ o.st) ∧
      Prog.run σ sol{ withdrawWinnings(); } = .error .revert := by
  obtain ⟨o, run⟩ := (sendWinnings_ends σ).iff.2 accepts
  refine ⟨⟨o, run, ?_⟩, (withdrawWinnings_ends σ).reverts fun h => loser h.1⟩
  rw [((sendWinnings_ends σ).ok run).2]; exact paidOut_paysAll σ

/-- Such a call exists: account `1` takes the `5` that the contract at `2` holds. -/
theorem sendWinnings_loser_exists : ∃ (σ : State HashForEther []) (o : _),
    σ.tx.msgSender.val % 2 ^ 32 ≠ 0 ∧ σ.selfBalance.val = 5 ∧
      Prog.run σ sol{ _sendWinnings(); } = .ok o ∧ o.st.selfBalance.val = 0 ∧
      entry o.st σ.tx.msgSender = entry σ σ.tx.msgSender - 5 := by
  let σ : State HashForEther [] := { State.init HashForEther with
    selfBalance := ⟨5, rfl⟩, tx := { msgSender := ⟨1, rfl⟩, selfAddress := ⟨2, rfl⟩ } }
  have hl : σ.tx.msgSender.val % 2 ^ 32 ≠ 0 := by decide
  have hs : σ.tx.msgSender ≠ σ.tx.selfAddress := by decide
  obtain ⟨⟨o, run, h⟩, -⟩ := sendWinnings_pays_loser hl (callerAccepts_of_noEntries rfl)
  exact ⟨σ, o, hl, rfl, run, h.empties hs, h.books hs⟩

/-- **The general form**: for every caller other than the contract and every balance,
`_sendWinnings();` returns and empties the contract exactly when the caller accepts. -/
theorem sendWinnings_empties_iff {σ : State HashForEther []}
    (other : σ.tx.msgSender ≠ σ.tx.selfAddress) :
    (∃ o, Prog.run σ sol{ _sendWinnings(); } = .ok o ∧ o.st.selfBalance.val = 0) ↔
      CallerAccepts σ := by
  refine ⟨fun ⟨o, run, _⟩ => (sendWinnings_ends σ).iff.1 ⟨o, run⟩, fun h => ?_⟩
  obtain ⟨o, run⟩ := (sendWinnings_ends σ).iff.2 h
  exact ⟨o, run, by rw [((sendWinnings_ends σ).ok run).2]; exact (paidOut_paysAll σ).empties other⟩

/-- **Counterexample**: without the condition the general form is false. A caller other than the
contract that refuses the payment makes `_sendWinnings();` revert. -/
theorem sendWinnings_not_always : ¬ ∀ σ : State HashForEther [],
    σ.tx.msgSender ≠ σ.tx.selfAddress →
      ∃ o, Prog.run σ sol{ _sendWinnings(); } = .ok o ∧ o.st.selfBalance.val = 0 := by
  intro h
  refine absurd ((sendWinnings_empties_iff ?_).1 (h { State.init HashForEther with
    selfBalance := ⟨5, rfl⟩
    tx := { msgSender := ⟨1, rfl⟩, selfAddress := ⟨2, rfl⟩,
            ext := [(sendKey ⟨1, rfl⟩ ⟨5, rfl⟩, .panic ⟨0, by decide⟩)] } } ?_)) ?_
  · decide
  · decide
  · unfold CallerAccepts RecipientAccepts; decide

/-- `_sendWinnings` as a total specification: that of `withdrawWinnings` without `winner`. -/
theorem sendWinnings_total :
    TotalSpec (call_part% 1 sendCall) (call_part% 2 sendCall)
      cdlIn![]{ ⟨ payable(msg.sender).transfer(address(this).balance); ⟩ true }
      cdlIn![old, oldNet]{ (msg.sender != this → address(this).balance == 0) ∧
        (msg.sender == this → net(msg.sender) = net(oldNet, msg.sender)) }
      cdlIn![old, oldNet]{ ∀ uint a; (a != msg.sender → net(a) = net(oldNet, a)) } :=
  total_of_ends transfer_ends (fun σ => holds_returns (transfer_ends σ)) fun σ =>
    (paidOut_paysAll σ).fml
end Vulnerable

/-! ## Axioms -/

/-- info: 'Solidity.Examples.TotalSpecs.HashForEther.Fixed.transfer_returns_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Fixed.transfer_returns_iff

/-- info: 'Solidity.Examples.TotalSpecs.HashForEther.Fixed.withdrawWinnings_returns_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Fixed.withdrawWinnings_returns_iff

/-- info: 'Solidity.Examples.TotalSpecs.HashForEther.Fixed.withdrawWinnings_paysAll' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Fixed.withdrawWinnings_paysAll

/-- info: 'Solidity.Examples.TotalSpecs.HashForEther.Fixed.withdrawWinnings_self' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Fixed.withdrawWinnings_self

/-- info: 'Solidity.Examples.TotalSpecs.HashForEther.Fixed.withdrawWinnings_refused' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Fixed.withdrawWinnings_refused

/-- info: 'Solidity.Examples.TotalSpecs.HashForEther.Fixed.withdrawWinnings_total' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Fixed.withdrawWinnings_total

/-- info: 'Solidity.Examples.TotalSpecs.HashForEther.Vulnerable.withdrawWinnings_returns_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Vulnerable.withdrawWinnings_returns_iff

/-- info: 'Solidity.Examples.TotalSpecs.HashForEther.Vulnerable.withdrawWinnings_paysAll' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Vulnerable.withdrawWinnings_paysAll

/-- info: 'Solidity.Examples.TotalSpecs.HashForEther.Vulnerable.withdrawWinnings_total' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Vulnerable.withdrawWinnings_total

/-- info: 'Solidity.Examples.TotalSpecs.HashForEther.Vulnerable.sendWinnings_pays_loser' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Vulnerable.sendWinnings_pays_loser

/-- info: 'Solidity.Examples.TotalSpecs.HashForEther.Vulnerable.sendWinnings_loser_exists' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Vulnerable.sendWinnings_loser_exists

/-- info: 'Solidity.Examples.TotalSpecs.HashForEther.Vulnerable.sendWinnings_empties_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Vulnerable.sendWinnings_empties_iff

/-- info: 'Solidity.Examples.TotalSpecs.HashForEther.Vulnerable.sendWinnings_not_always' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Vulnerable.sendWinnings_not_always

/-- info: 'Solidity.Examples.TotalSpecs.HashForEther.Vulnerable.sendWinnings_total' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Vulnerable.sendWinnings_total

end Solidity.Examples.TotalSpecs.HashForEther

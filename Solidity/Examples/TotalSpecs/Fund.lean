import Solidity.Examples.Benchmark.SolkeyBench.Fund
import Solidity.Examples.SumInvariants.ERC721Ownership
import Solidity.Examples.SumInvariants.Withdrawal
import Solidity.Examples.SumInvariants.WrappedEther
import Solidity.Examples.TotalSpecs.Support
import Solidity.Tools.Run

/-!
# SolKey's `Fund.withdraw`: when it returns, and the verdict on its `net` clause

The port `Examples/Benchmark/SolkeyBench/Fund.lean` leaves `withdraw_obligation` unknown.

* `withdraw_returns_iff`: the call returns exactly if the contract holds the caller's share
  and the caller accepts the payment (`Returns`); otherwise it reverts (`withdraw_reverts`).
* `withdraw_shares`, `withdraw_debit`, `withdraw_self`: what a returning call leaves.
* `withdraw_total`: the same as a total specification, with its uses `withdraw_diamond` and
  `withdraw_box`.
* `withdraw_not_valid`, `withdraw_refuted`: **the port's obligation is refuted**. Its clause
  `net(msg.sender) == \old(net(msg.sender)) - \old(shares[msg.sender])` fails when the
  contract has a positive share, calls itself and the call returns (`selfCaller_run`).
* `withdraw_other_caller`: the port's formula under the extra hypothesis `msg.sender != this`.
  This is a different, weaker statement and does not prove the obligation.

All of this is about the plain run (`Prog.run`), in which the recipient of a payment runs no
code: it accepts unless the transaction's table of outside answers (`tx.ext`) says otherwise.
`selfCaller` is a state of this model; the source of `Fund` has no call to itself. Whether the contract holds enough for every share is not treated here.
-/

namespace Solidity.Examples.TotalSpecs.Fund

open Solidity.Examples.Benchmark.SolkeyBench.Fund
open MappingSum MappingSum.Runs PaymentConditions
open SumInvariants.Withdrawal (Ends word eval_read)
open scoped Scoped
local instance : InContract := ⟨Fund⟩
attribute [local semireducible] Path.append Path.index

variable {Γ Δ : Ctx}

/-! ## Every run -/

/-- `shares`. -/
abbrev shares : MapSlot Fund := ⟨"shares", rfl⟩
/-- `shares[k]`, as a word. -/
abbrev share (s : Storage Fund) (k : Word) : Word := word s (shares.cell k)

/-- A formula that calls `withdraw`, from which its body is read. -/
def withdrawCall : Fml Fund [] := dl!{ [ withdraw(); ] true }
/-- The body of `withdraw`. -/
abbrev body := call_part% 2 withdrawCall
/-- `withdraw();` in any context. -/
abbrev call (Γ : Ctx) : Prog Fund Γ Γ := .cons (.call "withdraw" .nil .none body) .nil

/-- **The exact return condition**: the contract holds the caller's share, and the caller
accepts a payment of it. -/
def Returns (σ : State Fund Γ) : Prop :=
  (share σ.storage σ.tx.msgSender).val ≤ σ.selfBalance.val ∧
    RecipientAccepts σ σ.tx.msgSender (share σ.storage σ.tx.msgSender)

/-- What a returning `withdraw` from `σ` leaves in `t`. -/
structure Withdrawn (σ : State Fund Γ) (t : State Fund Δ) : Prop where
  /-- The caller's share is 0. -/
  cleared : (share t.storage σ.tx.msgSender).val = 0
  /-- Every other share is kept. -/
  others : ∀ a, a ≠ σ.tx.msgSender → share t.storage a = share σ.storage a
  /-- Another caller's ledger entry falls by the old share. -/
  debit : σ.tx.msgSender ≠ σ.tx.selfAddress → netAt t σ.tx.msgSender =
    netAt σ σ.tx.msgSender - (share σ.storage σ.tx.msgSender).val
  /-- No other ledger entry changes. -/
  netOthers : ∀ a, a ≠ σ.tx.msgSender → netAt t a = netAt σ a
  /-- A payment to the contract itself changes no ledger entry. -/
  selfCall : σ.tx.msgSender = σ.tx.selfAddress → t.net = σ.net
  tx : t.tx = σ.tx

/-- The body from every state: it returns exactly if `Returns`, and otherwise reverts. -/
theorem body_ends (σ : State Fund []) :
    Ends σ (fun σ => Prog.run σ body) (Returns σ) (Withdrawn σ) := by
  apply Ends.of_steps; simp only [Prog.runC, Stmt.runC]
  rw [show Returns σ = _ from propext (canPay_iff σ _ _).symm]
  refine .declRead (shares.cell σ.tx.msgSender) (.assign (shares.cell σ.tx.msgSender)
    fun t hs => .transfer fun _ => ⟨read_save hs, fun a ha => ?_, fun h => ?_, fun a ha => ?_,
      fun h => if_pos (congrArg Subtype.val h), rfl⟩)
  · exact Subtype.ext (SumInvariants.ERC721Ownership.read_key (Ne.symm ha) hs)
  · exact (net_pay _ _).trans (if_neg h)
  · unfold netAt State.pay; dsimp only; split
    · rfl
    · exact congrArg (·.getD 0) (Semantics.lookupBy_setBy_ne ha _ σ.net)

/-- A returning call returned from its body, and gives the caller its locals back. -/
theorem call_run {σ : State Fund Γ} {o} (hr : Prog.run σ (call Γ) = .ok o) :
    ∃ u, Prog.run (σ.withEnv (Δ := []) ()) body = .ok u ∧
      ∃ x, o.st = u.st.withEnv (TEnv.wk x Γ σ.env) := by
  refine runs (Q := fun t => ∃ u, Prog.run (σ.withEnv (Δ := []) ()) body = .ok u ∧
    ∃ x, t = u.st.withEnv (TEnv.wk x Γ σ.env)) ?_ hr
  simp only [Prog.runC, Stmt.runC]
  apply seq; apply invokeAt; intro a ha; cases ha; intro u hu x
  refine MappingSum.done ⟨u, ?_, x, rfl⟩
  unfold Prog.run; rw [Prog.runR_eq]; exact hu

/-- **`withdraw();` from every state**, in any context: it returns exactly if `Returns`, then
as `Withdrawn` says, and otherwise reverts. -/
theorem call_ends (σ : State Fund Γ) :
    Ends σ (fun σ => Prog.run σ (call Γ)) (Returns σ) (Withdrawn σ) := by
  apply Ends.of_steps; simp only [Prog.runC, Stmt.runC]
  refine Ends.call (args := .nil) (ext := body.ext) (body := body.runC) rfl ?_
  have h := body_ends (σ.withEnv (Δ := []) ())
  unfold Ends Prog.run at h; rw [Prog.runR_eq] at h; unfold Ends
  revert h; dsimp only; generalize Prog.runC body (σ.withEnv (Δ := []) ()) = r
  cases r with
  | error => exact id
  | ok => exact fun ⟨hr, h⟩ => ⟨hr, fun _ =>
      ⟨h.cleared, h.others, h.debit, h.netOthers, h.selfCall, h.tx⟩⟩

/-- **When `withdraw` returns**: exactly if the contract holds the caller's share and the
caller accepts it. -/
theorem withdraw_returns_iff (σ : State Fund Γ) :
    (∃ o, Prog.run σ (call Γ) = .ok o) ↔
      (share σ.storage σ.tx.msgSender).val ≤ σ.selfBalance.val ∧
        RecipientAccepts σ σ.tx.msgSender (share σ.storage σ.tx.msgSender) := (call_ends σ).iff

/-- Every other call reverts, without data. -/
theorem withdraw_reverts {σ : State Fund Γ} (h : ¬ Returns σ) :
    Prog.run σ (call Γ) = .error .revert := (call_ends σ).reverts h

section Effect
variable {σ : State Fund Γ} {o : Out Fund σ.H Γ} (run : Prog.run σ (call Γ) = .ok o)
include run

/-- **After a returning call** the caller's share is 0 and every other share is kept. -/
theorem withdraw_shares : (share o.st.storage σ.tx.msgSender).val = 0 ∧
    ∀ a, a ≠ σ.tx.msgSender → share o.st.storage a = share σ.storage a :=
  have w := ((call_ends σ).ok run).2; ⟨w.cleared, w.others⟩

/-- **The ledger for a caller other than the contract**: its entry falls by the old share, and
no other entry changes. -/
theorem withdraw_debit (ne : σ.tx.msgSender ≠ σ.tx.selfAddress) :
    netAt o.st σ.tx.msgSender =
      netAt σ σ.tx.msgSender - (share σ.storage σ.tx.msgSender).val ∧
    ∀ a, a ≠ σ.tx.msgSender → netAt o.st a = netAt σ a :=
  have w := ((call_ends σ).ok run).2; ⟨w.debit ne, w.netOthers⟩

/-- **The ledger when the contract calls itself**: unchanged. -/
theorem withdraw_self (e : σ.tx.msgSender = σ.tx.selfAddress) : o.st.net = σ.net :=
  ((call_ends σ).ok run).2.selfCall e

end Effect

/-! ## The clauses -/

/-- `shares[k]`, read by a term. -/
theorem eval_share {t : State Fund Γ} {st : Tm Fund Γ .st} {l : Tm Fund Γ (.path (.prim .uint))}
    {s : Storage Fund} {k : Word} (hs : st.eval t = some s) (hl : l.eval t = some (shares.cell k)) :
    (Tm.app2 .find st l).eval t = some (share s k) := by
  obtain ⟨v, hv, e⟩ := eval_find hs hl (shares.total s k)
  exact hv.trans (congrArg some (Subtype.ext e))

/-- The clauses on `shares`, of a state with the snapshots of `σ`. -/
theorem holds_shares {σ : State Fund Δ} {t : State Fund [.oldNet, .old]} (h : Withdrawn σ t)
    (ho : t.env.2.1 = σ.storage) :
    holds t cdlIn![old, oldNet]{ find(storage, shares[msg.sender]) = 0 } ∧
      holds t cdlIn![old, oldNet]{ ∀ uint a; (a != msg.sender →
        find(storage, shares[a]) = find(old, shares[a])) } := by
  refine ⟨(holds_eq_of_eval (eval_share rfl rfl) rfl).2 (Subtype.ext ?_), fun a ha =>
    (holds_eq_of_eval (eval_share rfl rfl) (eval_share rfl rfl)).2 ?_⟩
  · show (share t.storage t.tx.msgSender).val = 0
    rw [h.tx]; exact h.cleared
  · show share t.storage a = share t.env.2.1 a
    rw [ho]
    exact h.others a fun e => ha (congrArg some (e.trans (congrArg TTx.msgSender h.tx).symm))

/-- The port's `net` clause, of a state with the snapshots of `σ`, says that the caller's entry
fell by the old share. -/
theorem holds_net_iff {σ : State Fund Δ} {t : State Fund [.oldNet, .old]} (h : Withdrawn σ t)
    (hn : t.env.1 = σ.net) (ho : t.env.2.1 = σ.storage) :
    holds t cdlIn![old, oldNet]{
      net(msg.sender) = net(oldNet, msg.sender) - find(old, shares[msg.sender]) } ↔
    netAt t σ.tx.msgSender = netAt σ σ.tx.msgSender - (share σ.storage σ.tx.msgSender).val := by
  have he := Tm.denote_eval t (.app2 .find (.pvS (.there .here))
    (.app2 (.at .map) (.app0 (.root "shares" rfl)) (.app0 (.env .msgSender)))) _
    (eval_share (s := t.env.2.1) (k := t.tx.msgSender) rfl rfl)
  refine Iff.trans (Iff.trans ⟨Option.some.inj, congrArg some⟩ decide_eq_true_iff) ?_
  show netAt t t.tx.msgSender = (Semantics.lookupBy t.tx.msgSender t.env.1).getD 0 - _ ↔ _
  rw [Option.some.inj he, hn, ho, h.tx]; rfl

/-- After a self-call the caller's ledger entry is the old one. -/
theorem holds_net_self {σ : State Fund Δ} {t : State Fund [.oldNet, .old]} (h : Withdrawn σ t)
    (hn : t.env.1 = σ.net) (hs : t.tx.msgSender = t.tx.selfAddress) :
    holds t cdlIn![old, oldNet]{ net(msg.sender) = net(oldNet, msg.sender) } := by
  refine congrArg some (decide_eq_true ?_)
  show netAt t t.tx.msgSender = (Semantics.lookupBy t.tx.msgSender t.env.1).getD 0
  rw [hn]; unfold netAt; rw [h.selfCall (h.tx ▸ hs)]

/-- Every other ledger entry is the old one. -/
theorem holds_net_others {σ : State Fund Δ} {t : State Fund [.oldNet, .old]} (h : Withdrawn σ t)
    (hn : t.env.1 = σ.net) :
    holds t cdlIn![old, oldNet]{ ∀ uint a; (a != msg.sender → net(a) = net(oldNet, a)) } := by
  refine fun a ha => congrArg some (decide_eq_true ?_)
  show netAt t a = (Semantics.lookupBy a t.env.1).getD 0
  rw [hn]
  exact h.netOthers a fun e => ha (congrArg some (e.trans (congrArg TTx.msgSender h.tx).symm))

/-! ## The total specification -/

/-- `requires`: a payment of the caller's share would succeed. -/
def payment : Fml Fund [] := cdlIn![]{ ⟨ msg.sender.transfer(shares[msg.sender]); ⟩ true }

/-- `payment` is the exact return condition. -/
theorem holds_payment (σ : State Fund []) : holds σ payment ↔ Returns σ := by
  have hr : Ends σ (fun σ => Prog.run σ (.cons (.transfer (.simple (.env .msgSender rfl))
      (.read (.index .map (.loc (.root "shares" rfl)) (.simple (.env .msgSender rfl))))) .nil))
      (Returns σ) fun _ => True := by
    rw [show Returns σ = _ from propext (canPay_iff σ _ _).symm]
    apply Ends.of_steps; simp only [Prog.runC, Stmt.runC]
    have e : TRun.transfer (.simple (.env .msgSender rfl)) (.read (.index .map
        (.loc (.root "shares" rfl)) (.simple (.env .msgSender rfl)))) σ =
        if σ.canPay σ.tx.msgSender (share σ.storage σ.tx.msgSender) then
          .ok ⟨σ.pay σ.tx.msgSender (share σ.storage σ.tx.msgSender).val, List.prefix_refl _⟩
        else .error .revert := by
      show (_ >>= fun a => _ >>= _) = _
      rw [eval_read (p := shares.cell σ.tx.msgSender) rfl rfl]; rfl
    by_cases hp : σ.canPay σ.tx.msgSender (share σ.storage σ.tx.msgSender) = true
    · exact .seq (e.trans (if_pos hp)) (.nil hp trivial)
    · exact .stop (e.trans (if_neg hp)) hp
  unfold payment
  rw [holds_modal_iff]
  revert hr; unfold Ends Prog.runSt; dsimp only
  generalize Prog.run σ (Prog.cons _ Prog.nil) = r
  cases r with
  | ok o => exact fun hr => ⟨fun _ => hr.1, fun _ => ⟨trivial, nofun⟩⟩
  | error e =>
    rintro ⟨hn, rfl⟩
    exact ⟨fun h => (nomatch h.1), fun h => (hn h).elim⟩

/-- **The total specification of `withdraw`**: where the payment would succeed the call returns,
the share cleared, the ledger debited unless the contract calls itself, every other share
and ledger entry kept; elsewhere it reverts. -/
theorem withdraw_total : TotalSpec (CallRet.none (Γ := Γ)) body payment
      cdlIn![old, oldNet]{ find(storage, shares[msg.sender]) = 0 ∧
        (msg.sender != this → net(msg.sender) =
          net(oldNet, msg.sender) - find(old, shares[msg.sender])) ∧
        (msg.sender == this → net(msg.sender) = net(oldNet, msg.sender)) }
      cdlIn![old, oldNet]{ (∀ uint a; (a != msg.sender →
        find(storage, shares[a]) = find(old, shares[a]))) ∧
        (∀ uint a; (a != msg.sender → net(a) = net(oldNet, a))) } := by
  constructor
  · intro σ hq
    have h := body_ends σ
    unfold Ends at h; revert h
    show _ → Modality.diamond.afterRunTR _ (Except.map _ (Prog.run σ body))
    dsimp only
    cases Prog.run σ body with
    | error e => exact fun h => (h.1 ((holds_payment σ).1 hq)).elim
    | ok o =>
      refine fun h => ⟨?_, nofun⟩
      have w : Withdrawn σ (State.withOlds [] σ.net σ.storage (State.drop body.ext o.st)) :=
        ⟨h.2.cleared, h.2.others, h.2.debit, h.2.netOthers, h.2.selfCall, h.2.tx⟩
      have hs := holds_shares w rfl
      exact ⟨⟨hs.1, fun ne => (holds_net_iff w rfl rfl).2 (w.debit fun e => ne <| congrArg some <|
          (congrArg TTx.msgSender w.tx).trans (e.trans (congrArg TTx.selfAddress w.tx).symm)),
        fun e => holds_net_self w rfl (Option.some.inj e)⟩, hs.2, holds_net_others w rfl⟩
  · intro σ hq
    exact ⟨_, (body_ends σ).reverts (mt (holds_payment σ).2 hq), .inl rfl⟩

/-- `payment → ⟨ withdraw(); ⟩ shares[msg.sender] == 0`, by `withdraw_total` at the diamond. -/
theorem withdraw_diamond : ⊨ᶠ (Fml.imp payment
    dl!{ ⟨ withdraw(); ⟩ shares[msg.sender] == 0 }) := by
  total_contract .nonpayable withdraw_total
  case pre => exact fun σ h => (holds_modal_iff σ _ _ _).2 ⟨h, nofun⟩
  case post => sol_symex; sol_close

/-- `[ withdraw(); ] shares[msg.sender] == 0`, by `withdraw_total` at the box: nothing is
required, since the call reverts where the payment fails. -/
theorem withdraw_box : ⊨ᶠ dl!{ [ withdraw(); ] shares[msg.sender] == 0 } := by
  total_contract .nonpayable withdraw_total
  all_goals (sol_symex; sol_close)

/-! ## The port's obligation -/

/-- Account 2 is the contract, calls itself, has a share of 5, and the contract holds 5. -/
def selfCaller : State Fund [] :=
  { storage := .cons (.map (.cons (uintOfNat 2) (.prim (uintOfNat 5)) .nil)
      (.prim (uintOfNat 0))) .nil,
    H := [], heap := Heap.empty, env := (), selfBalance := uintOfNat 5,
    tx := { msgSender := uintOfNat 2, selfAddress := uintOfNat 2 } }

/-- **The kernel-checked run**: the self-call returns with the share 0 and the caller's ledger
entry still 0, where the port's clause asks for `0 - 5`. -/
theorem selfCaller_run : ((Prog.run selfCaller (call [])).toOption.map fun o =>
    ((share o.st.storage (uintOfNat 2)).val, netAt o.st (uintOfNat 2))) = some (0, 0) := by
  decide +kernel

/-- The port's invariant holds in every state. -/
theorem shares_nonneg : ⊢ dl!{ ∀ uint a; shares[a] >= 0 } := by sol_prove

/-- **The port's obligation is not valid**: it fails at `selfCaller`. -/
theorem withdraw_not_valid : ¬ (⊨ᶠ withdraw_obligation) := by
  apply Fml.not_valid_of_peel [] selfCaller
  apply Fml.not_holds_imp_of_eval3 (Tools.poolDom [])
  · repeat' apply Fml.holds_and_intro
    all_goals first
      | sol_decl_facts
      | exact shares_nonneg.fmlValid _
      | exact Fml.eval3_tt (dom := Tools.poolDom []) (by decide +kernel)
  · decide +kernel

/-- So it has no derivation. -/
theorem withdraw_refuted : ¬ (⊢ withdraw_obligation) := Proves.not_of_not_valid withdraw_not_valid

/-- The port's formula holds in every state where the caller is not the contract, or has no
share. The hypothesis is not part of the obligation. -/
theorem withdraw_meets {σ : State Fund []}
    (hs : σ.tx.msgSender = σ.tx.selfAddress → (share σ.storage σ.tx.msgSender).val = 0) :
    holds σ withdraw_obligation := by
  unfold withdraw_obligation
  intro _
  show Upd.afterT _ _ _ _
  unfold Upd.afterT
  split
  · exact .inl trivial
  intro τ hL
  rename_i g hg
  have hold : some σ.storage = some τ.env.2.1 := hL.2.2 (.there .here)
  have hnet : some σ.net = some τ.env.1 := hL.2.2 .here
  cases hg
  have hst : τ.storage = σ.storage := congrArg State.storage hL.2.1
  have hne : τ.net = σ.net := congrArg State.net hL.2.1
  have htx : τ.tx = σ.tx := congrArg State.tx hL.2.1
  refine box_of_runs rfl fun o hr => ?_
  have w := ((call_ends τ).ok hr).2
  obtain ⟨u, -, x, hu⟩ := call_run hr
  have hn : o.st.env.1 = τ.net := by rw [hu, hne]; exact (Option.some.inj hnet).symm
  have ho : o.st.env.2.1 = τ.storage := by rw [hu, hst]; exact (Option.some.inj hold).symm
  have hc := holds_shares w ho
  refine ⟨fun a => congrArg some (decide_eq_true (PrimTy.uint_nonneg _)), hc.1,
    (holds_net_iff w hn ho).2 ?_, hc.2⟩
  by_cases e : τ.tx.msgSender = τ.tx.selfAddress
  · have z := hs (htx ▸ e)
    rw [← htx, ← hst] at z
    unfold netAt; rw [w.selfCall e, z, Int.sub_zero]
  · exact w.debit e

/-- **The port's clauses for a caller other than the contract.** This is a different, weaker
statement than `withdraw_obligation`: it adds the hypothesis `msg.sender != this`, without which
the obligation is refuted (`withdraw_refuted`). -/
theorem withdraw_other_caller :
    ⊨ᶠ (Fml.imp cdlIn![]{ msg.sender != this } withdraw_obligation) :=
  fun _ ne => withdraw_meets fun e => (ne (congrArg some e)).elim

/-! ## Controls: both halves of `Returns` are needed -/

/-- The caller 1 has a share of 5; the contract, account 2, holds `n`; `ext` is what outside
calls answer. -/
def claim (n : Nat) (ext : List (Semantics.ExtKey × Semantics.ExtResult) := []) : State Fund [] :=
  { storage := .cons (.map (.cons (uintOfNat 1) (.prim (uintOfNat 5)) .nil)
      (.prim (uintOfNat 0))) .nil,
    H := [], heap := Heap.empty, env := (), selfBalance := uintOfNat n,
    tx := { msgSender := uintOfNat 1, selfAddress := uintOfNat 2, ext } }

/-- With 5 held the claim is paid: share 0, ledger entry -5. -/
theorem claim_paid : ((Prog.run (claim 5) (call [])).toOption.map fun o =>
    ((share o.st.storage (uintOfNat 1)).val, netAt o.st (uintOfNat 1))) = some (0, -5) := by
  decide +kernel
/-- With 4 held it does not return; `ext` is empty, so the caller accepts. -/
theorem claim_unfunded : ¬ Returns (claim 4) := fun h => absurd h.1 (by decide +kernel)
/-- With 5 held and a caller that refuses the payment it does not return either. -/
theorem claim_refused :
    ¬ Returns (claim 5 [(sendKey (uintOfNat 1) (uintOfNat 5), .other [])]) :=
  fun h => absurd ((canPay_iff _ _ _).2 h) (by decide +kernel)

/-- `requires shares[msg.sender] <= address(this).balance` alone gives no total specification,
whatever it ensures: the caller may refuse the payment. -/
theorem withdraw_not_total_of_funds {ens frame : Fml Fund (Olds ++ [])} :
    ¬ TotalSpec (CallRet.none (Γ := Γ)) body
      cdlIn![]{ shares[msg.sender] <= address(this).balance } ens frame :=
  TotalSpec.not_of_reverts _ (by exact Fml.eval3_tt (dom := Tools.poolDom []) (by decide +kernel))
    ⟨_, (body_ends _).reverts claim_refused, .inl rfl⟩

/-- info: 'Solidity.Examples.TotalSpecs.Fund.withdraw_returns_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms withdraw_returns_iff
/-- info: 'Solidity.Examples.TotalSpecs.Fund.withdraw_reverts' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms withdraw_reverts
/-- info: 'Solidity.Examples.TotalSpecs.Fund.withdraw_shares' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms withdraw_shares
/-- info: 'Solidity.Examples.TotalSpecs.Fund.withdraw_debit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms withdraw_debit
/-- info: 'Solidity.Examples.TotalSpecs.Fund.withdraw_self' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms withdraw_self
/-- info: 'Solidity.Examples.TotalSpecs.Fund.withdraw_total' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms withdraw_total
/-- info: 'Solidity.Examples.TotalSpecs.Fund.withdraw_diamond' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms withdraw_diamond
/-- info: 'Solidity.Examples.TotalSpecs.Fund.withdraw_box' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms withdraw_box
/-- info: 'Solidity.Examples.TotalSpecs.Fund.selfCaller_run' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms selfCaller_run
/-- info: 'Solidity.Examples.TotalSpecs.Fund.withdraw_refuted' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms withdraw_refuted
/-- info: 'Solidity.Examples.TotalSpecs.Fund.withdraw_other_caller' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms withdraw_other_caller
/-- info: 'Solidity.Examples.TotalSpecs.Fund.withdraw_not_total_of_funds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms withdraw_not_total_of_funds

end Solidity.Examples.TotalSpecs.Fund

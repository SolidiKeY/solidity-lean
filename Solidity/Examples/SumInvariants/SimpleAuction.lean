import Solidity.Examples.SumInvariants.Capped
import Solidity.Examples.SumInvariants.RefundEscrow
import Solidity.Examples.SumInvariants.Voting
import Solidity.Examples.Benchmark.SolkeyBench.SimpleAuction

/-! # SimpleAuction: the Ether covers the refunds and the open highest bid
`Solvent`: `sum(pendingReturns)`, plus `highestBid` while `ended` is false, is at most the contract's balance.
The port `Benchmark/SolkeyBench/SimpleAuction.lean` is unchanged and its three unknown obligations stay unknown.
The theorems are about one committed call each; no reachability over sequences of calls is defined here.
* **When `msg.value` is credited**: on entry (`World.enter_ok`), not in the body (`Bid.balance`). `Bid.solvent`
  has the credit as its premise, exact while the auction runs (`Bid.solvent_iff`); `bid_keeps` goes from the
  world before the payment to the one after the call. Cases: `Bid.first`, `Bid.outbid`, `Bid.again`.
* **Payments to the contract itself** move no Ether (`State.pay`): the `if` in `Paid.balance` and
  `Settled.balance`. A call by the contract to its own `bid` would not be credited; `World.accepts` excludes it
  (`accepted_sender`), and `bid_keeps`, which has no such premise, credits every sender alike.
* **Late bids**: `bid` does not read `ended`, so at `timeNow == auctionEndTime` it commits after `auctionEnd`
  (`lateBid`). `Solvent` survives, as a late bid exceeds the old highest bid that it records as a refund. What
  fails is that the balance covers the refunds and `highestBid` together after the end; while the flag is set
  `auctionEnd` cannot pay the late bid out (`auctionEnd_once`).
* **Callbacks**: in `Prog.run` a callee changes nothing. In `ExecP J`, with `J.pay` set, it may leave any storage and
  balance that satisfy `J`; the `_callback` theorems name the premise `CalleeKeepsSolvent`. `bid` pays nobody. -/

namespace Solidity.MappingSum
variable {C : Contract} {Γ Δ Ξ : Ctx} {σ : State C Γ} {J : StateInv C}

/-! ## Any contract -/
/-- An `if`: the branch its condition picks, then the rest with the branch's locals dropped. -/
theorem AfterC.ite {Γ₁ Γ₂ : Ctx} {c : Val C Γ .bool} {thn : Prog C Γ Γ₁} {els : Prog C Γ Γ₂}
    {P : Prog C Γ Δ} {Q : State C Δ → Prop}
    (yes : c.evalT σ = .ok true → AfterC J σ thn fun t => AfterC J (t.drop thn.ext) P Q)
    (no : c.evalT σ = .ok false → AfterC J σ els fun t => AfterC J (t.drop els.ext) P Q) :
    AfterC J σ (.cons (.ite c thn els) P) Q := by
  apply AfterC.cons; intro o he
  have go {Γ' : Ctx} {B : Prog C Γ Γ'} {o : COut C σ.H Γ'}
      (h : AfterC J σ B fun t => AfterC J (t.drop B.ext) P Q) (hb : ExecP J σ B o) :
      Commits (fun t => AfterC J t P Q) (o.map (Out.drop B.ext)) := by
    have := h o hb; cases o <;> exact this
  cases he with
  | iteHalt => trivial
  | iteThen hc hb => exact go (yes hc) hb
  | iteElse hc hb => exact go (no hc) hb
  | det hf =>
    have hf : (Prog.callsBack J.pay thn || Prog.callsBack J.pay els) = false := Stmt.callsBack_of_forksIn hf
    rw [Bool.or_eq_false_iff] at hf
    show Commits _ (COut.ofRes (TRun.ite c thn.ext thn.runR els.ext els.runR σ)); rw [TRun.ite_eval]
    cases hc : c.evalT σ with
    | error => trivial
    | ok b =>
      cases b
      · have := go (no hc) (ExecP.of_run hf.2); rw [COut.map_ofRes] at this; exact this
      · have := go (yes hc) (ExecP.of_run hf.1); rw [COut.map_ofRes] at this; exact this
/-- `if (c) revert();`: the rest runs only if `c` is false. -/
theorem AfterC.unless {c : Val C Γ .bool} {P : Prog C Γ Δ} {Q : State C Δ → Prop}
    (h : c.evalT σ = .ok false → AfterC J σ P Q) :
    AfterC J σ (.cons (.ite c (.cons .revert .nil) .nil) P) Q :=
  .ite (fun _ => .det rfl fun _ h => nomatch h) fun hc => .nil (h hc)
/-- A send. If it succeeds, `J` is owed after the payment and is all that is known when control returns; if it fails, nothing is booked and a callee that ran is undone. -/
theorem AfterC.send {pv : Idx Γ (.val .bool)} {r a : Val C Γ .uint} {full : Bool} {P : Prog C Γ Δ}
    {Q : State C Δ → Prop} (exit : After σ (TRun.transfer r a) J.at)
    (sent : ∀ t : State C Γ, J.at t → AfterC J (t.setLocal pv (true : Bool)) P Q)
    (failed : AfterC J (σ.setLocal pv (false : Bool)) P Q) :
    AfterC J σ (.cons (.send pv r a full) P) Q := by
  apply AfterC.cons; intro o he
  cases he with
  | det =>
    show Commits _ (COut.ofRes (TRun.send pv r a σ))
    rcases TRun.send_cases pv r a σ with ⟨_, h⟩ | ⟨o, ht, h⟩ | h <;> rw [h]
    · trivial
    · exact sent _ (exit o ht)
    · exact failed
  | sendHalt => trivial
  | sendFailed | sendRefused => exact failed
  | sendViolated _ ht hj => exact hj (exit _ ht)
  | sendResume _ _ _ hj => exact sent _ hj
/-- A call with results, as `callVoid`. -/
theorem AfterC.callRet {ps rs Γf : Ctx} {f : Name} {args : Args C Γ ps} {ret : CallRet Γ rs Ξ}
    {body : Prog C (rs ++ ps) Γf} {P : Prog C Ξ Δ} {Q : State C Δ → Prop}
    (h : ∀ a, args.evalT σ = .ok a → AfterC J (ret.enterT (σ.withEnv a)).st body fun t =>
      ∀ x : σ.H <+: t.H, AfterC J (t.withEnv (ret.leaveT (TEnv.wk x Γ σ.env)
        (TEnv.take rs (TEnv.drop body.ext t.env)))) P Q) :
    AfterC J σ (.cons (.call f args ret body) P) Q := by
  apply AfterC.cons; intro o he
  rcases he.call_cases with ⟨_, _, rfl⟩ | ⟨a, o', ha, hb, rfl⟩
  · trivial
  have := h a ha _ hb
  cases o' <;> first | exact this _ | exact this
end Solidity.MappingSum

namespace Solidity.Examples.SumInvariants.SimpleAuction
open MappingSum Lifetime Operations
open Capped (readRoot localExact)
open Solidity.Examples.Benchmark.SolkeyBench.SimpleAuction (SimpleAuction)
open Voting (readFlag flag_save flag_frame diverges_root diverges_key wordAt find_word read_ok cmp_ok)
attribute [local irreducible] bsum
attribute [local semireducible] Path.append Path.index
/-- `pendingReturns`. -/ abbrev pending : MapSlot SimpleAuction := ⟨"pendingReturns", rfl⟩
abbrev highestBid : SRef SimpleAuction (.prim .uint) := .ofRoot "highestBid" rfl
abbrev highestBidder : SRef SimpleAuction (.prim .uint) := .ofRoot "highestBidder" rfl
abbrev beneficiary : SRef SimpleAuction (.prim .uint) := .ofRoot "beneficiary" rfl
abbrev auctionEndTime : SRef SimpleAuction (.prim .uint) := .ofRoot "auctionEndTime" rfl
abbrev timeNow : SRef SimpleAuction (.prim .uint) := .ofRoot "timeNow" rfl
abbrev hasEnded : SRef SimpleAuction (.prim .bool) := .ofRoot "ended" rfl
/-- What the contract owes: every refund, and the highest bid until the auction has ended. -/
def claim (s : Storage SimpleAuction) : Int :=
  pending.sum s + if readFlag s hasEnded then 0 else readWord s highestBid
variable {Γ Δ : Ctx} {σ : State SimpleAuction Γ} {τ : State SimpleAuction Δ}
/-- The refund recorded for the caller. -/
abbrev due {Γ : Ctx} (σ : State SimpleAuction Γ) : Int := readWord σ.storage (pending.cell σ.tx.msgSender)
/-- **The invariant**, of a running state. -/
def Solvent {Γ : Ctx} (σ : State SimpleAuction Γ) : Prop := claim σ.storage ≤ σ.selfBalance.val
/-- **The invariant**, between transactions. -/
def WorldSolvent (s : World SimpleAuction) : Prop := claim s.storage ≤ s.balance.val
abbrev bidding := sumCall[SimpleAuction]{ bid }
abbrev withdrawal := sumCall[SimpleAuction]{ withdraw }
abbrev ending := sumCall[SimpleAuction]{ auctionEnd }
abbrev creation := sumCall[SimpleAuction]{ «constructor» }

/-! ## What a committed call did -/
local macro "step " rule:ident : tactic =>
  `(tactic| (refine AfterC.det rfl ?_; simp only [Stmt.runC]; apply $rule))
variable {s t : Storage SimpleAuction} {T : Ty} {r : SRef SimpleAuction T} {v : SVal T}
theorem flag_kept (hs : s.save r v = some t) (ne : r.root ≠ "ended") : readFlag t hasEnded = readFlag s hasEnded :=
  flag_frame (diverges_root (q := hasEnded) ne) hs
theorem claim_kept (hs : s.save r v = some t) (h₁ : r.root ≠ "pendingReturns") (h₂ : r.root ≠ "ended")
    (h₃ : r.root ≠ "highestBid") : claim t = claim s := by
  unfold claim; rw [pending.frame h₁ hs, flag_kept hs h₂, readRoot (p := highestBid) h₃ hs]
theorem word {p : Name} (h : SimpleAuction.rootType p = some (.prim .uint)) :
    (Val.read (Loc.root p h) : Val SimpleAuction Γ .uint).evalT σ = .ok (wordAt σ.storage (.ofRoot p h)) :=
  read_ok rfl (find_word rfl)
/-- What a comparison that evaluated says of its operands. -/
theorem compared {op : BinOp} {a b : Val SimpleAuction Γ .uint} {x y : Word} {h} {h' : op.ret .uint = .bool}
    (z : Bool) {w : Bool} (hw : (Val.binop op h h' a b).evalT σ = .ok w) (ha : a.evalT σ = .ok x)
    (hb : b.evalT σ = .ok y) (hs : op.shortT x = none)
    (hz : (h' ▸ TRes.ofOpt (op.evalT h x y) : TRes PrimTy.bool.Denote) = .ok z) : z = w :=
  Except.ok.inj ((cmp_ok z ha hb hs hz).symm.trans hw)
theorem flag : (Val.read (Loc.root "ended" rfl) : Val SimpleAuction Γ .bool).evalT σ =
    .ok (readFlag σ.storage hasEnded : Bool) := by
  refine read_ok rfl ?_; obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 (σ.storage.find_ne_none_total hasEnded rfl)
  cases x with | prim b => unfold readFlag; rw [hx]
/-- What a committed `bid` did, from `σ` to the storage `t` and the balance `b`. -/
structure Bid (σ : State SimpleAuction Γ) (t : Storage SimpleAuction) (b : Word) : Prop where
  time : readWord σ.storage timeNow ≤ readWord σ.storage auctionEndTime
  higher : readWord σ.storage highestBid < σ.tx.msgValue.val
  bidder : readWord t highestBidder = σ.tx.msgSender.val
  bid : readWord t highestBid = σ.tx.msgValue.val
  ended : readFlag t hasEnded = readFlag σ.storage hasEnded
  refund : ∀ k, readWord t (pending.cell k) = readWord σ.storage (pending.cell k) +
    if k = wordAt σ.storage highestBidder then readWord σ.storage highestBid else 0
  sum : pending.sum t = pending.sum σ.storage + readWord σ.storage highestBid
  balance : b = σ.selfBalance
/-- The two writes that every accepted bid ends with, given the flag, the refunds and their sum before them. -/
local macro "writes " time:ident higher:ident e:term:max refund:term:max sum:term:max : tactic => `(tactic|
  (step assignVal; intro r v s hr hv h₁; cases hr; cases hv
   step assignVal; intro r v t hr hv h₂; cases hr; cases hv
   refine .nil fun _ => .nil ?_
   exact {
     time := $time, higher := $higher, balance := rfl
     bidder := (readRoot (by decide) h₂).trans (read_save h₁), bid := read_save h₂
     ended := (flag_kept h₂ (by decide)).trans ((flag_kept h₁ (by decide)).trans $e)
     refund := fun k =>
       (readRoot (p := pending.cell k) (show "highestBid" ≠ "pendingReturns" by decide) h₂).trans
         ((readRoot (p := pending.cell k) (show "highestBidder" ≠ "pendingReturns" by decide) h₁).trans ($refund k))
     sum := (pending.frame (by decide) h₂).trans ((pending.frame (by decide) h₁).trans $sum) }))
theorem bid_exact (J) (σ : State SimpleAuction _) : AfterC J σ bidding fun t => Bid σ t.storage t.selfBalance := by
  apply AfterC.callVoid; intro a ha
  apply AfterC.unless; intro h₁
  replace h₁ := Int.not_lt.1 (of_decide_eq_false (compared (decide (readWord σ.storage timeNow >
    readWord σ.storage auctionEndTime)) h₁ (word rfl) (word rfl) rfl rfl))
  apply AfterC.unless; intro h₂
  replace h₂ := Int.not_le.1 (of_decide_eq_false (compared (x := σ.tx.msgValue)
    (decide (σ.tx.msgValue.val ≤ readWord σ.storage highestBid)) h₂ rfl (word rfl) rfl rfl))
  apply AfterC.ite <;> intro hc
  · step declVal; intro k hk; cases (word rfl).symm.trans hk
    step declVal; intro v hv; cases (word rfl).symm.trans hv
    step mapOp; intro w s hw hs; replace hw := Accounting.checked hw; apply AfterC.nil
    writes h₁ h₂ (flag_kept hs (show "pendingReturns" ≠ "ended" by decide)) (fun k => by
      split
      · rename_i e; rw [e]; exact (read_save hs).trans hw
      · rename_i ne; rw [Int.add_zero]; exact read_frame (diverges_key (Ne.symm ne)) hs)
      ((pending.sum_save _ _ _ _ hs).trans (by
        rw [hw]; show pending.sum σ.storage - ?x + (?x + readWord σ.storage highestBid) = _; omega))
  · have h0 : readWord σ.storage highestBid = 0 := of_decide_eq_true ((Bool.not_eq_false' _).mp
      (compared (!decide (readWord σ.storage highestBid = 0)) hc (word rfl) (y := PrimTy.dflt .uint) rfl rfl rfl))
    apply AfterC.nil; writes h₁ h₂ rfl (fun k => by show readWord σ.storage _ = _; rw [h0]; split <;> omega)
      (by show pending.sum σ.storage = _; omega)
/-- The constructor writes neither the refunds nor the bid nor the flag. -/
theorem constructor_exact (J) (σ : State SimpleAuction _) : AfterC J σ creation fun t =>
    claim t.storage = claim σ.storage ∧ t.selfBalance = σ.selfBalance := by
  apply AfterC.callVoid; intro a ha
  step assignVal; intro r v s hr _ h₁; cases hr
  step assignVal; intro r v t hr _ h₂; cases hr
  exact .nil fun _ => .nil ⟨(claim_kept h₂ (by decide) (by decide) (by decide)).trans
    (claim_kept h₁ (by decide) (by decide) (by decide)), rfl⟩
/-- What `withdraw` leaves in the parts of the claim when it paid `paid`: only the refunds change. -/
structure Refund (σ : State SimpleAuction Γ) (t : Storage SimpleAuction) (paid : Int) : Prop where
  entry : readWord t (pending.cell σ.tx.msgSender) = due σ - paid
  others : ∀ k, k ≠ σ.tx.msgSender → readWord t (pending.cell k) = readWord σ.storage (pending.cell k)
  sum : pending.sum t = pending.sum σ.storage - paid
  bid : readWord t highestBid = readWord σ.storage highestBid
  ended : readFlag t hasEnded = readFlag σ.storage hasEnded
theorem Refund.write {v : Word} {t : Storage SimpleAuction} {paid : Int}
    (hs : σ.storage.save (pending.cell σ.tx.msgSender) (.prim v) = some t)
    (hv : v.val = due σ - paid) : Refund σ t paid where
  entry := (read_save hs).trans hv
  others := fun _ ne => read_frame (diverges_key (Ne.symm ne)) hs
  sum := by rw [pending.sum_save _ _ _ _ hs, hv]; show _ - due σ + _ = _; omega
  bid := readRoot (show "pendingReturns" ≠ "highestBid" by decide) hs
  ended := flag_kept hs (show "pendingReturns" ≠ "ended" by decide)
/-- Writing the entry back restores every refund. -/
theorem Refund.restore {v : Word} {s t : Storage SimpleAuction} (R : Refund σ s (due σ))
    (hs : s.save (pending.cell σ.tx.msgSender) (.prim v) = some t)
    (hv : v.val = due σ) : Refund σ t 0 where
  entry := (read_save hs).trans (hv.trans (Int.sub_zero _).symm)
  others := fun k ne => (read_frame (diverges_key (Ne.symm ne)) hs).trans (R.others k ne)
  sum := by rw [pending.sum_save _ _ _ _ hs, R.sum, R.entry, hv]; omega
  bid := (readRoot (show "pendingReturns" ≠ "highestBid" by decide) hs).trans R.bid
  ended := (flag_kept hs (show "pendingReturns" ≠ "ended" by decide)).trans R.ended
/-- A send that is taken: the whole entry is paid and cleared. The balance falls by it once, and stays when the
caller is the contract. -/
structure Paid (σ : State SimpleAuction Γ) (t : Storage SimpleAuction) (b : Word) : Prop
    extends Refund σ t (due σ) where
  positive : 0 < due σ
  funded : due σ ≤ σ.selfBalance.val
  balance : b.val = if σ.tx.msgSender = σ.tx.selfAddress then σ.selfBalance.val else σ.selfBalance.val - due σ
/-- The three ends of `withdraw`, by its result: nothing recorded; the send taken, where only `J` is known of the
state; the send refused, and the entry restored. -/
theorem withdraw_steps (J) (σ : State SimpleAuction _)
    (exit : ∀ {Δ} (t : State SimpleAuction Δ), Paid σ t.storage t.selfBalance → J.at t) :
    AfterC J σ withdrawal fun t =>
      (t.env.2.1 = true ∧ due σ = 0 ∧ t.storage = σ.storage ∧ t.selfBalance = σ.selfBalance) ∨
      (t.env.2.1 = true ∧ 0 < due σ ∧ J.at t) ∨
      (t.env.2.1 = false ∧ 0 < due σ ∧ Refund σ t.storage 0 ∧ t.selfBalance = σ.selfBalance) := by
  let amount := pending.entry σ.storage σ.tx.msgSender
  have ha0 : amount.val = due σ := rfl
  have h0 : 0 ≤ due σ := (bounds σ.storage (pending.cell σ.tx.msgSender)).1
  step decl; intro r
  apply AfterC.callRet; intro a ha
  step declVal; intro v hv; rw [MapSlot.evalEntry] at hv; cases hv
  apply AfterC.ite <;> intro hc
  · replace hc := of_decide_eq_true (compared (x := amount) (y := PrimTy.dflt .uint)
      (decide (amount.val > 0)) hc rfl rfl rfl rfl)
    step assignVal; intro r v s hr hv h₁; cases hr; cases hv
    step decl; intro b
    refine AfterC.send (transferPaid fun addr amt hr ha hp => exit _ ?_) (fun t hj => ?_) ?_
    · cases hr; cases ha; have hf := of_decide_eq_true (Bool.and_eq_true_iff.1 hp).1
      exact { Refund.write (paid := amount.val) h₁ (Int.sub_self _).symm with
        positive := hc, funded := hf, balance := pay_balance hf }
    · refine AfterC.ite (fun hd => nomatch hd) fun hd => ?_
      step localExact; intro w hw; cases hw; refine .nil (.nil (.nil fun x => ?_))
      step localExact; intro w hw; cases hw; exact .nil (.inr (.inl ⟨rfl, hc, hj⟩))
    · refine AfterC.ite (fun hd => ?_) fun hd => nomatch hd
      step assignVal; intro r v t hr hv h₂; cases hr; cases hv
      step localExact; intro w hw; cases hw; refine .nil (.nil (.nil fun x => ?_))
      step localExact; intro w hw; cases hw; exact .nil (.inr (.inr ⟨rfl, hc, Refund.restore (σ := σ) (Refund.write h₁ (Int.sub_self _).symm) h₂ rfl, rfl⟩))
  · replace hc := of_decide_eq_false (compared (x := amount) (y := PrimTy.dflt .uint)
      (decide (amount.val > 0)) hc rfl rfl rfl rfl)
    step localExact; intro w hw; cases hw; refine .nil (.nil fun x => ?_)
    step localExact; intro w hw; cases hw; exact .nil (.inl ⟨rfl, by omega, rfl, rfl⟩)
/-- What a committed `auctionEnd` did when control leaves it: the highest bid is paid once, the flag is set. The
balance stays when the beneficiary is the contract. -/
structure Settled (σ : State SimpleAuction Γ) (t : Storage SimpleAuction) (b : Word) : Prop where
  time : readWord σ.storage auctionEndTime ≤ readWord σ.storage timeNow
  running : readFlag σ.storage hasEnded = false
  ended : readFlag t hasEnded = true
  bid : readWord t highestBid = readWord σ.storage highestBid
  sum : pending.sum t = pending.sum σ.storage
  funded : readWord σ.storage highestBid ≤ σ.selfBalance.val
  balance : b.val = if wordAt σ.storage beneficiary = σ.tx.selfAddress then σ.selfBalance.val
    else σ.selfBalance.val - readWord σ.storage highestBid
theorem auctionEnd_steps (J) (σ : State SimpleAuction _)
    (exit : ∀ {Δ} (t : State SimpleAuction Δ), Settled σ t.storage t.selfBalance → J.at t) :
    AfterC J σ ending J.at := by
  apply AfterC.callVoid; intro a ha
  apply AfterC.unless; intro h₁
  replace h₁ := Int.not_lt.1 (of_decide_eq_false (compared (decide (readWord σ.storage timeNow <
    readWord σ.storage auctionEndTime)) h₁ (word rfl) (word rfl) rfl rfl))
  apply AfterC.unless; intro h₂
  replace h₂ := Except.ok.inj (flag.symm.trans h₂)
  step assignVal; intro r v s hr hv hs; cases hr; cases hv
  refine AfterC.transfer (transferPaid fun addr amt hr ha hp => exit _ ?_) fun t hj => .nil fun e => .nil hj
  cases (word rfl).symm.trans hr; cases (word rfl).symm.trans ha
  have hf := of_decide_eq_true (Bool.and_eq_true_iff.1 hp).1
  have eb : readWord s highestBid = readWord σ.storage highestBid := readRoot (by decide) hs
  have ep : wordAt s beneficiary = wordAt σ.storage beneficiary := Subtype.ext (readRoot (by decide) hs)
  exact {
    time := h₁, running := h₂, funded := eb ▸ (hf : readWord s highestBid ≤ _)
    balance := (pay_balance (addr := wordAt s beneficiary) hf).trans (by
      show (if wordAt s beneficiary = σ.tx.selfAddress then σ.selfBalance.val else
        σ.selfBalance.val - readWord s highestBid) = _
      rw [ep, eb])
    ended := flag_save hs, bid := eb, sum := pending.frame (by decide) hs }
/-! ## The invariant, call by call -/
private abbrev top : StateInv SimpleAuction := ⟨fun _ => True, true⟩
theorem WorldSolvent.ofState : WorldSolvent (World.ofState σ) ↔ Solvent σ := by
  unfold WorldSolvent World.ofState Solvent; rw [Storage.resetTransient_none _ rfl]
/-- The initial storage claims nothing. -/
theorem initial : claim (Storage.init SimpleAuction) = 0 := by
  unfold claim; rw [pending.initial]
  have h : readWord (Storage.init SimpleAuction) highestBid = 0 := by
    unfold readWord; rw [Storage.find_init_total _ rfl]; rfl
  rw [h]; split <;> rfl
theorem constructor_keeps : KeepsState Solvent creation := fun σ o h run => by
  obtain ⟨hc, hb⟩ := (constructor_exact top σ).run o run
  unfold Solvent; rw [hc, hb]; exact h
/-- **The constructor establishes the invariant** from the initial storage. -/
theorem constructor_establishes {tx : TTx} {e o}
    (run : Prog.run ((State.deploy SimpleAuction tx).withEnv e) creation = .ok o) :
    WorldSolvent (World.ofState o.st) :=
  WorldSolvent.ofState.2 (constructor_keeps _ o
    (Int.le_trans (Int.le_of_eq initial) (PrimTy.uint_nonneg tx.msgValue)) run)
/-- **The exact premise of `bid`** while the auction runs: when the body starts, the balance covers the claim and
`msg.value`. -/
theorem Bid.solvent_iff (h : Bid σ τ.storage τ.selfBalance) (running : readFlag σ.storage hasEnded = false) :
    Solvent τ ↔ claim σ.storage + σ.tx.msgValue.val ≤ σ.selfBalance.val := by
  unfold Solvent claim; rw [h.sum, h.ended, h.bid, h.balance, running]
  simp only [Bool.false_eq_true, ↓reduceIte]
/-- With `msg.value` credited on top of a covered claim, `bid` ends covered, before and after the end: a late bid
exceeds the paid highest bid that it records as a refund. -/
theorem Bid.solvent (h : Bid σ τ.storage τ.selfBalance)
    (credited : claim σ.storage + σ.tx.msgValue.val ≤ σ.selfBalance.val) : Solvent τ := by
  cases e : readFlag σ.storage hasEnded with
  | false => exact (h.solvent_iff e).2 credited
  | true =>
    have := h.higher; unfold Solvent claim at *; rw [h.sum, h.ended, h.balance]
    simp only [e, ↓reduceIte] at *; omega
/-- **`bid` keeps the invariant**, from the world before the payment, which `World.enter` credits, to the world
after the call: for a first bid, a new bidder and the old bidder alike. -/
theorem bid_keeps {s t : World SimpleAuction} {tx : TTx} (hs : WorldSolvent s)
    (run : Transacts s tx bidding t) : WorldSolvent t := by
  obtain ⟨σ, e, o, he, hr, rfl⟩ := run; obtain ⟨b, hb, rfl⟩ := World.enter_ok he
  refine WorldSolvent.ofState.2 (((bid_exact top _).run o hr).solvent ?_)
  show claim (Storage.resetTransient s.storage) + tx.msgValue.val ≤ b.val
  rw [Storage.resetTransient_none _ rfl, hb]; unfold WorldSolvent at hs; omega
/-- The first bid records no refund. -/
theorem Bid.first {t b} (h : Bid σ t b) (none : readWord σ.storage highestBid = 0) :
    pending.sum t = pending.sum σ.storage ∧ ∀ k, readWord t (pending.cell k) = readWord σ.storage (pending.cell k) :=
  ⟨by rw [h.sum, none, Int.add_zero], fun k => by rw [h.refund, none]; split <;> omega⟩
/-- A new bidder: the outbid one is owed the old bid on top, and the caller nothing more. -/
theorem Bid.outbid {t b} (h : Bid σ t b) (new : σ.tx.msgSender ≠ wordAt σ.storage highestBidder) :
    readWord t (pending.cell (wordAt σ.storage highestBidder)) =
      readWord σ.storage (pending.cell (wordAt σ.storage highestBidder)) + readWord σ.storage highestBid ∧
    readWord t (pending.cell σ.tx.msgSender) = due σ :=
  ⟨by rw [h.refund, if_pos rfl], by rw [h.refund, if_neg new, Int.add_zero]⟩
/-- The old bidder again: the caller is owed the old bid, and the new one counts in full. -/
theorem Bid.again {t b} (h : Bid σ t b) (same : σ.tx.msgSender = wordAt σ.storage highestBidder) :
    readWord t (pending.cell σ.tx.msgSender) = due σ + readWord σ.storage highestBid ∧
    readWord t highestBid = σ.tx.msgValue.val :=
  ⟨by rw [h.refund, if_pos same], h.bid⟩
theorem Refund.claim {t : Storage SimpleAuction} {p : Int} (h : Refund σ t p) : claim t = claim σ.storage - p := by
  unfold SimpleAuction.claim; rw [h.sum, h.bid, h.ended]; omega
theorem Paid.solvent (h : Paid σ τ.storage τ.selfBalance) (hs : Solvent σ) : Solvent τ := by
  have := h.positive; unfold Solvent at *; rw [h.toRefund.claim, h.balance]; split <;> omega
/-- **The three ends of a committed `withdraw`**, by its result and with the exact claim and balance: nothing recorded, the
entry paid and cleared, or the send failed and the entry restored. -/
theorem withdraw_cases {σ : State SimpleAuction _} {o} (run : Prog.run σ withdrawal = .ok o) :
    (o.st.env.2.1 = true ∧ due σ = 0 ∧ o.st.storage = σ.storage ∧ o.st.selfBalance = σ.selfBalance) ∨
    (o.st.env.2.1 = true ∧ Paid σ o.st.storage o.st.selfBalance) ∨
    (o.st.env.2.1 = false ∧ 0 < due σ ∧ Refund σ o.st.storage 0 ∧ o.st.selfBalance = σ.selfBalance) :=
  ((withdraw_steps ⟨fun t => Paid σ t.storage t.selfBalance, true⟩ σ fun _ h => h).run o run).imp_right
    (.imp_left fun h => ⟨h.1, h.2.2⟩)
/-- **The premise on the callee of a payment**: `J` says exactly `Solvent`. `←` makes the invariant owed when
control leaves; `→` is what the callee guarantees, of any storage and balance, on return. -/
def CalleeKeepsSolvent (J : StateInv SimpleAuction) : Prop := ∀ g, J.holds g ↔ Solvent g
/-- `withdraw` keeps the invariant if the callee does (`callee`: used at the send, after the entry is cleared and
the payment made). A failed send undoes what a callee did, so it uses no premise. -/
theorem withdraw_keeps_callback {J : StateInv SimpleAuction} (callee : CalleeKeepsSolvent J)
    {σ : State SimpleAuction _} (h : Solvent σ) : AfterC J σ withdrawal Solvent :=
  (withdraw_steps J σ fun _ p => (callee _).2 (p.solvent h)).mono fun t ht => by
    rcases ht with ⟨_, _, hs, hb⟩ | ⟨_, _, hj⟩ | ⟨_, _, hr, hb⟩
    · unfold Solvent; rw [hs, hb]; exact h
    · exact (callee _).1 hj
    · unfold Solvent; rw [hr.claim, hb, Int.sub_zero]; exact h
/-- In `Prog.run`, where a callee changes nothing, no premise is needed. -/
theorem withdraw_keeps : KeepsState Solvent withdrawal := fun _ o h run =>
  (withdraw_keeps_callback (J := ⟨Solvent, true⟩) (fun _ => .rfl) h).run o run
theorem Settled.solvent (h : Settled σ τ.storage τ.selfBalance) (hs : Solvent σ) : Solvent τ := by
  have := (bounds σ.storage highestBid).1
  unfold Solvent claim at *; rw [h.sum, h.ended, h.balance]
  simp only [h.running, Bool.false_eq_true, ↓reduceIte] at *; split <;> omega
/-- Every committed `auctionEnd` pays the highest bid once and sets the flag. -/
theorem auctionEnd_settled {σ : State SimpleAuction _} {o} (run : Prog.run σ ending = .ok o) :
    Settled σ o.st.storage o.st.selfBalance :=
  (auctionEnd_steps ⟨fun t => Settled σ t.storage t.selfBalance, true⟩ σ fun _ h => h).run o run
/-- While the flag is set `auctionEnd` never commits: it does not pay twice. -/
theorem auctionEnd_once {σ : State SimpleAuction _} (over : readFlag σ.storage hasEnded = true) (o) :
    Prog.run σ ending ≠ .ok o := fun run => by have := (auctionEnd_settled run).running; rw [over] at this; cases this
/-- `auctionEnd` keeps the invariant if the callee does (`callee`: used at the transfer, after the flag is set and
the payment made). -/
theorem auctionEnd_keeps_callback {J : StateInv SimpleAuction} (callee : CalleeKeepsSolvent J)
    {σ : State SimpleAuction _} (h : Solvent σ) : AfterC J σ ending Solvent :=
  (auctionEnd_steps J σ fun _ p => (callee _).2 (p.solvent h)).mono fun _ => (callee _).1
theorem auctionEnd_keeps : KeepsState Solvent ending := fun _ _ h run =>
  (auctionEnd_settled run).solvent h
/-- What keeps `Solvent` keeps it from world to world: a credit only adds Ether. -/
theorem keeps_world {P : Prog SimpleAuction Γ Δ} (h : KeepsState Solvent P)
    {s t : World SimpleAuction} {tx : TTx} (hs : WorldSolvent s) (run : Transacts s tx P t) :
    WorldSolvent t := by
  obtain ⟨σ, e, o, he, hr, rfl⟩ := run; obtain ⟨b, hb, rfl⟩ := World.enter_ok he
  refine WorldSolvent.ofState.2 (h _ _ ?_ hr)
  show claim (Storage.resetTransient s.storage) ≤ b.val
  have := PrimTy.uint_nonneg tx.msgValue
  rw [Storage.resetTransient_none _ rfl, hb]; unfold WorldSolvent at hs; omega
/-- **The balance covers every single refund**, and until the end that refund and the highest bid. -/
theorem balance_covers (h : Solvent σ) (k : Word) : readWord σ.storage (pending.cell k) ≤ σ.selfBalance.val ∧
    (readFlag σ.storage hasEnded = false →
      readWord σ.storage (pending.cell k) + readWord σ.storage highestBid ≤ σ.selfBalance.val) := by
  have := pending.le_sum σ.storage k; have := (bounds σ.storage highestBid).1
  unfold Solvent claim at h
  refine ⟨by split at h <;> omega, fun e => ?_⟩
  simp only [e, Bool.false_eq_true, ↓reduceIte] at h; omega

/-! ## Controls: concrete runs -/
def put (s : Storage SimpleAuction) (r : SRef SimpleAuction (.prim .uint)) (v : Word) :
    Storage SimpleAuction := (s.save r (.prim v)).getD s
theorem sum_put {s r v} (h₁ : r.root ≠ "pendingReturns") : pending.sum (put s r v) = pending.sum s := by
  unfold put; cases e : s.save r (.prim v) with
  | none => rfl
  | some t => exact pending.frame h₁ e
/-- The contract at `9` holds the leading bid `5` of `7`, for the beneficiary `3`; every time is 0. -/
def before : World SimpleAuction :=
  { storage := put (put (put (Storage.init SimpleAuction) beneficiary ⟨3, rfl⟩) highestBidder ⟨7, rfl⟩)
      highestBid ⟨5, rfl⟩
    net := [], balance := ⟨5, rfl⟩, address := ⟨9, rfl⟩, timestamp := ⟨0, rfl⟩ }
/-- `sender` calls with `value`. -/
def call (sender value : Word) : TTx := { msgSender := sender, msgValue := value, selfAddress := ⟨9, rfl⟩ }
/-- The world a transaction commits, by evaluation. -/
def act (s : World SimpleAuction) (tx : TTx) (P : Prog SimpleAuction Γ Δ)
    (e : ∀ H, TEnv SimpleAuction H Γ) : TRes (World SimpleAuction) :=
  s.enter tx >>= fun σ => (Prog.run (σ.withEnv (e σ.H)) P).map fun o => World.ofState o.st
theorem act_transacts {s t : World SimpleAuction} {tx : TTx} {P : Prog SimpleAuction Γ Δ} {e}
    (h : act s tx P e = .ok t) : Transacts s tx P t := by
  obtain ⟨σ, he, h⟩ := tbind_ok_inv h; obtain ⟨o, hr, h⟩ := tmap_ok_inv h; exact ⟨σ, _, o, he, hr, h⟩
theorem of_check {r : TRes Bool} (h : r.toOption.getD false = true) : r = .ok true := by
  cases r <;> cases h; rfl
instance (s : World SimpleAuction) (x : TTx) : Decidable (s.accepts x) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))
/-- **`bid` is possible after `auctionEnd`**, at an equal `timeNow`. From the covered `before`, `3` ends the
auction and is paid `5`, and then `8` bids `6`. The invariant holds at the end, but the balance `6` does not cover
the refund `5` of `7` and the highest bid `6` together. -/
theorem lateBid : ∃ s t, Transacts before (call ⟨3, rfl⟩ ⟨0, rfl⟩) ending s ∧
    Transacts s (call ⟨8, rfl⟩ ⟨6, rfl⟩) bidding t ∧
    before.accepts (call ⟨3, rfl⟩ ⟨0, rfl⟩) ∧ s.accepts (call ⟨8, rfl⟩ ⟨6, rfl⟩) ∧ readFlag s.storage hasEnded = true ∧
    readWord s.storage timeNow = readWord s.storage auctionEndTime ∧ WorldSolvent before ∧ WorldSolvent t ∧
    (s.balance.val = 0 ∧ t.balance.val = 6 ∧ readWord t.storage (pending.cell ⟨7, rfl⟩) = 5 ∧
      readWord t.storage highestBid = 6) ∧
    t.balance.val < pending.sum t.storage + readWord t.storage highestBid := by
  have run := of_check (r := act before (call ⟨3, rfl⟩ ⟨0, rfl⟩) ending (fun _ => ([], Storage.init _, ())) >>= fun s =>
      (act s (call ⟨8, rfl⟩ ⟨6, rfl⟩) bidding fun _ => (Storage.init _, ())).map fun t =>
        decide (readFlag s.storage hasEnded = true ∧ s.accepts (call ⟨8, rfl⟩ ⟨6, rfl⟩) ∧
          readWord s.storage timeNow = readWord s.storage auctionEndTime ∧ s.balance.val = 0 ∧ t.balance.val = 6 ∧
          readWord t.storage (pending.cell ⟨7, rfl⟩) = 5 ∧ readWord t.storage highestBid = 6)) (by decide +kernel)
  obtain ⟨s, hs, run⟩ := tbind_ok_inv run; obtain ⟨t, ht, run⟩ := tmap_ok_inv run
  obtain ⟨over, acc, time, h₀, h₆, h₅, hb⟩ := of_decide_eq_true run
  have h : WorldSolvent before := by
    have : readWord before.storage highestBid = 5 ∧ readFlag before.storage hasEnded = false := by decide +kernel
    have sum : pending.sum before.storage = 0 := by
      unfold before; rw [sum_put (by decide), sum_put (by decide), sum_put (by decide)]; exact pending.initial
    unfold WorldSolvent claim; rw [sum, this.1, this.2]; decide
  have hs := act_transacts hs; have ht := act_transacts ht
  have := pending.le_sum t.storage ⟨7, rfl⟩
  exact ⟨s, t, hs, ht, by decide, acc, over, time, h, bid_keeps (keeps_world auctionEnd_keeps h hs) ht,
    ⟨h₀, h₆, h₅, hb⟩, by omega⟩
/-- The refund of `7` is recorded as `5`, the contract holds `balance`, and `7` calls. -/
def owed (balance : Word) : State SimpleAuction [.oldNet, .old] :=
  { storage := put (Storage.init SimpleAuction) (pending.cell ⟨7, rfl⟩) ⟨5, rfl⟩, H := []
    heap := Heap.empty, env := ([], Storage.init _, ()), selfBalance := balance, tx := call ⟨7, rfl⟩ ⟨0, rfl⟩ }
/-- Where the balance is below the caller's entry, `withdraw` pays nothing: it returns false. -/
theorem withdraw_unfunded {σ : State SimpleAuction _} {o} (short : σ.selfBalance.val < due σ)
    (run : Prog.run σ withdrawal = .ok o) : o.st.env.2.1 = false ∧ o.st.selfBalance = σ.selfBalance ∧
      Refund σ o.st.storage 0 := by
  have := word_bounds σ.selfBalance
  rcases withdraw_cases run with h | h | h
  · omega
  · have := h.2.funded; omega
  · exact ⟨h.1, h.2.2.2, h.2.2.1⟩
/-- **The invariant is needed**: `5` is recorded and `3` held. The state violates it, and `withdraw` commits,
returns false and pays nothing; with `5` held it pays and returns true. -/
theorem withdraw_unpaid : ¬ Solvent (owed ⟨3, rfl⟩) ∧
    (∃ o, Prog.run (owed ⟨3, rfl⟩) withdrawal = .ok o ∧ o.st.env.2.1 = false ∧ o.st.selfBalance.val = 3) ∧
    ∃ o, Prog.run (owed ⟨5, rfl⟩) withdrawal = .ok o ∧ o.st.env.2.1 = true ∧ o.st.selfBalance.val = 0 := by
  have r₃ := of_check (r := (Prog.run (owed ⟨3, rfl⟩) withdrawal).map fun o =>
      decide (o.st.env.2.1 = false ∧ o.st.selfBalance.val = 3)) (by decide +kernel)
  have r₅ := of_check (r := (Prog.run (owed ⟨5, rfl⟩) withdrawal).map fun o =>
      decide (o.st.env.2.1 = true ∧ o.st.selfBalance.val = 0)) (by decide +kernel)
  obtain ⟨o, ho, h⟩ := tmap_ok_inv r₃; obtain ⟨o', ho', h'⟩ := tmap_ok_inv r₅
  refine ⟨fun hs => ?_, ⟨o, ho, of_decide_eq_true h⟩, o', ho', of_decide_eq_true h'⟩
  exact absurd (balance_covers hs ⟨7, rfl⟩).1 (by decide +kernel)
/-- Uses every theorem it names, so that one pin covers their axioms. -/
theorem pinned : True := by
  have := @initial; have := @constructor_keeps; have := @constructor_establishes; have := @bid_exact
  have := @Bid.solvent_iff; have := @bid_keeps; have := @Bid.first; have := @Bid.outbid; have := @Bid.again
  have := @withdraw_cases; have := @withdraw_keeps; have := @withdraw_keeps_callback; have := @auctionEnd_settled
  have := @auctionEnd_once; have := @auctionEnd_keeps; have := @auctionEnd_keeps_callback; have := @keeps_world
  have := @balance_covers; have := @lateBid; have := @withdraw_unfunded; have := @withdraw_unpaid; trivial
/-- info: 'Solidity.Examples.SumInvariants.SimpleAuction.pinned' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pinned
end Solidity.Examples.SumInvariants.SimpleAuction

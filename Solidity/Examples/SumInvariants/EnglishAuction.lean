import Solidity.Examples.Benchmark.Defi.ERC4626.Shares
import Solidity.Examples.Benchmark.Governance.EnglishAuction
import Solidity.Calculus.Lifetime

/-!
# English auction: the contract's Ether covers every refund and the open bid

`Covered`: `sum(pendingReturns)`, plus `highestBid` while `ended` is false, is at most the
contract's balance; an inequality, because Ether can reach a contract without a bid. The first
section holds for any contract; the port `Benchmark/Governance/EnglishAuction.lean` is unchanged.

* **Credit.** `World.enter` books `msg.value` before the body runs (`enter_credits`): the premise
  `credit` of `bid_keeps`. `run_keeps` goes from the world before the payment to the one after the
  call. A zero old bid and a sender who is the old bidder need no premise (`bid_moves`), nor does
  the contract as sender, which `enter` credits too; uncredited, its bid can break solvency
  (`self_bid_needs_credit`).
* **Callbacks.** `Prog.run` calls nobody back. In `ExecP J` the payee of a `transfer` or a `send`
  may leave any state in which `J` holds; the premise is `callee : CalleeSolvent J`.
* **A property of this port.** `bid` does not test `ended`, and `bid` and `auctionEnd` both admit
  the time `auctionEndTime`, so a bid can succeed after the end (`late_bid_uncovered`). Solvency
  survives, but no claim covers the late `highestBid`, and `auctionEnd` cannot run again
  (`no_second_end`).
-/
namespace Solidity.MappingSum
open Examples.SumInvariants.Operations (Writes store)
variable {C : Contract} {Γ Δ Ξ : Ctx}
attribute [local semireducible] Path.append Path.index
/-! ## Any contract -/
/-- What entering and leaving an internal call keep: storage, funds and transaction. -/
structure SameWorld (t : State C Γ) (σ : State C Δ) : Prop where
  (storage : t.storage = σ.storage) (funds : t.selfBalance = σ.selfBalance) (tx : t.tx = σ.tx)
theorem enterT_funds {ps : Ctx} : {ρ : Ctx} → (bs : RetBinders ρ) → (τ : State C ps) →
    (bs.enterT τ).st.selfBalance = τ.selfBalance
  | _, .nil, _ => rfl
  | _, .snoc bs _ _, τ => enterT_funds bs τ
  | _, .snocMem bs _ _ _ _, τ => enterT_funds bs τ
variable {T U : Ty} {r : SRef C T} {s t : Storage C} {x : SVal T}
/-- A write at another state variable. -/
theorem find_off {q : SRef C U} (ne : r.root ≠ q.root) (h : s.save r x = some t) :
    t.find q = s.find q := by
  apply Storage.find_save_frame _ h
  rw [SRef.labels_eq, SRef.labels_eq, Theory.diverges, if_neg]
  simp only [Semantics.Selector.root.injEq]; exact ne
/-- `find_off` at a word. -/
theorem read_off {q : SRef C (.prim .uint)} (ne : r.root ≠ q.root) (h : s.save r x = some t) :
    readWord t q = readWord s q := by unfold readWord; rw [find_off ne h]
/-- A transaction's reset leaves the sum of a persistent mapping. -/
theorem MapSlot.sum_reset (m : MapSlot C) (hm : m.name ∉ C.transientRoots) (s : Storage C) :
    m.sum (Storage.resetTransient s) = m.sum s := by
  unfold MapSlot.sum; congr 2; funext k; unfold readWord
  rw [Storage.resetTransient_find, if_neg (show (m.cell _).root ∉ C.transientRoots from hm)]
/-- **The credit on entry**: `World.enter` books `msg.value` before the body runs. -/
theorem enter_credits {w : Lifetime.World C} {tx : TTx} {σ : State C []} (h : w.enter tx = .ok σ) :
    σ.selfBalance.1 = w.balance.1 + tx.msgValue.1 ∧ σ.tx = tx := by
  obtain ⟨b, hb, h⟩ := tbind_ok_inv h; cases h
  exact ⟨Examples.SumInvariants.Accounting.checked (TRes.ofOpt_ok hb), rfl⟩
theorem okVal_eq {ε α : Type} {x : Except ε α} (h : x.isOk = true) : x = .ok (okVal x h) := by
  cases x <;> first | rfl | cases h
section
variable {σ : State C Γ} {R : State C Γ → Prop}
/-- A word read from storage. -/
theorem read_val {l : Loc C Γ (.prim .uint)} {p : SRef C (.prim .uint)} {v : Word}
    (hl : l.resolveT σ = .ok p) (h : (Val.read l).evalT σ = .ok v) :
    v.val = readWord σ.storage p := by
  obtain ⟨r, hr, h⟩ := tbind_ok_inv h; rw [hl] at hr; cases hr; obtain ⟨x, hx, h⟩ := tbind_ok_inv h
  cases h; unfold readWord; rw [TRes.ofOpt_ok hx]; cases x; rfl
variable {p : PrimTy} {e : Val C Γ p}
/-- An assignment to a state variable or an entry, its value known. -/
theorem assign {l : Loc C Γ (.prim p)} {r : SRef C (.prim p)} (hl : l.resolveT σ = .ok r)
    (h : ∀ v t, e.evalT σ = .ok v → σ.storage.save r (.prim v) = some t → R (σ.withStorage t)) :
    After σ (TRun.assign l (.val e)) R := by
  intro o hr; obtain ⟨x, hx, hr⟩ := tbind_ok_inv hr; obtain ⟨v, hv, hx⟩ := tbind_ok_inv hx; cases hx
  obtain ⟨q, hq, hr⟩ := tbind_ok_inv hr; rw [hl] at hq; cases hq
  obtain ⟨t, ht, hr⟩ := tbind_ok_inv hr; cases hr; exact h v t hv (TRes.ofOpt_ok ht)
/-- A declaration, its value known. -/
theorem declVal {Q : State C (.val p :: Γ) → Prop}
    (h : ∀ v, e.evalT σ = .ok v → Q (σ.push (t := .val p) v)) :
    After σ (TRun.declLocal p (some e)) Q := by
  intro o hr; obtain ⟨v, hv, hr⟩ := tbind_ok_inv hr; cases hr; exact h v hv
/-- `m[k] op= e` with the value of `e` known (`Operations.mapOp` takes a simple `e`). -/
theorem mapOpVal {op : BinOp} {f : Name} {hm : C.rootType f = some MapTy} {k : Simple C Γ .uint}
    {e : Val C Γ .uint}
    (h : ∀ x, e.evalT σ = .ok x → Writes σ op ((MapSlot.mk f hm).cell (k.evalT σ)) x R) :
    After σ (TRun.opAssign op (.index .map (.loc (.root f hm)) k) e) R := by
  intro o hr; obtain ⟨x, hx, hr⟩ := tbind_ok_inv hr; exact store (h x hx) o hr
/-- A `require` that passes, its condition known. -/
theorem requireVal {c : Val C Γ .bool} (h : c.evalT σ = .ok true → R σ) :
    After σ (TRun.require c) R := by
  intro o hr; obtain ⟨v, hv, hr⟩ := tbind_ok_inv hr; cases v <;> cases hr; exact h hv
/-- A funded payment debits exactly the amount, or nothing when it pays the contract itself. -/
theorem pay_funds {to amt : Word} (h : σ.canPay to amt = true) :
    amt.1 ≤ σ.selfBalance.1 ∧ (σ.pay to amt.1).selfBalance.1 =
      σ.selfBalance.1 - if to.1 = σ.tx.selfAddress.1 then 0 else amt.1 := by
  have hf : amt.1 ≤ σ.selfBalance.1 := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
  refine ⟨hf, ?_⟩; unfold State.pay; dsimp only; split
  · omega
  · have := word_bounds σ.selfBalance; have := word_bounds amt; unfold Semantics.uintBound at *
    rw [uintOfNat_val (by omega)]; omega
/-- What a payment owes to `J`: that it holds once the payment is booked. -/
def Exit (J : StateInv C) (σ : State C Γ) (r a : Val C Γ .uint) : Prop :=
  ∀ to amt, r.evalT σ = .ok to → a.evalT σ = .ok amt → σ.canPay to amt = true →
    J.at (σ.pay to amt.1)
theorem Exit.at {J : StateInv C} {r a : Val C Γ .uint} (exit : Exit J σ r a) {o : Out C σ.H Γ}
    (h : TRun.transfer r a σ = .ok o) : J.at o.st := by
  obtain ⟨to, hto, h⟩ := tbind_ok_inv h; obtain ⟨amt, ha, h⟩ := tbind_ok_inv h
  split at h <;> cases h; exact exit to amt hto ha ‹_›
end

namespace AfterC
variable {J : StateInv C} {σ : State C Γ} {Q : State C Δ → Prop}
/-- An internal call, its funds tracked too (`AfterC.inline` forgets them). -/
theorem enter {ps rs Γf : Ctx} {f : Name} {args : Args C Γ ps} {ret : CallRet Γ rs Ξ}
    {body : Prog C (rs ++ ps) Γf} {P : Prog C Ξ Δ}
    (h : ∀ t : State C (rs ++ ps), SameWorld t σ →
      AfterC J t body fun u => ∀ v : State C Ξ, SameWorld v u → AfterC J v P Q) :
    AfterC J σ (.cons (.call f args ret body) P) Q := by
  apply cons; intro o he
  rcases he.call_cases with ⟨_, _, rfl⟩ | ⟨a, o', _, hb, rfl⟩
  · trivial
  have := h _ ⟨CallRet.enterT_storage ret (σ.withEnv a),
    by cases ret <;> first | rfl | exact enterT_funds _ _,
    by cases ret <;> first | rfl | exact enterT_tx _ _⟩ _ hb
  cases o' <;> first | trivial | exact this _ ⟨rfl, rfl, rfl⟩ | exact this
/-- An `if`, with callbacks in its branches. -/
theorem ite {Γ₁ Γ₂ : Ctx} {c : Val C Γ .bool} {thn : Prog C Γ Γ₁} {els : Prog C Γ Γ₂}
    {P : Prog C Γ Δ}
    (yes : c.evalT σ = .ok true → AfterC J σ thn fun t => AfterC J (t.drop thn.ext) P Q)
    (no : c.evalT σ = .ok false → AfterC J σ els fun t => AfterC J (t.drop els.ext) P Q) :
    AfterC J σ (.cons (.ite c thn els) P) Q := by
  apply cons; intro o he
  cases he with
  | det hf => exact nomatch hf
  | iteHalt => trivial
  | @iteThen _ _ _ _ _ _ _ o hc hp => have := yes hc _ hp; cases o <;> exact this
  | @iteElse _ _ _ _ _ _ _ o hc hp => have := no hc _ hp; cases o <;> exact this
/-- A `transfer`: `J` is owed at the exit, and is all that is known after it. -/
theorem transfer {r a : Val C Γ .uint} {P : Prog C Γ Δ} (exit : Exit J σ r a)
    (h : ∀ t : State C Γ, J.at t → AfterC J t P Q) : AfterC J σ (.cons (.transfer r a) P) Q := by
  apply cons; intro o he
  cases he with
  | det =>
    show Commits _ (COut.ofRes (TRun.transfer r a σ))
    cases ht : TRun.transfer r a σ <;> first | trivial | exact h _ (exit.at ht)
  | transferHalt => trivial
  | transferViolated _ ht hj => exact hj (exit.at ht)
  | transferResume _ _ _ hk => exact h _ hk
/-- A `send` too; one that fails changes its result only. -/
theorem send {pv : Idx Γ (.val .bool)} {r a : Val C Γ .uint} {full : Bool} {P : Prog C Γ Δ}
    (exit : Exit J σ r a)
    (sent : ∀ t : State C Γ, J.at t → AfterC J (t.setLocal pv (true : Bool)) P Q)
    (failed : AfterC J (σ.setLocal pv (false : Bool)) P Q) :
    AfterC J σ (.cons (.send pv r a full) P) Q := by
  apply cons; intro o he
  cases he with
  | det =>
    show Commits _ (COut.ofRes (TRun.send pv r a σ))
    rcases TRun.send_cases pv r a σ with ⟨e, hs⟩ | ⟨o, ht, hs⟩ | hs <;> rw [hs]
    · trivial
    · exact sent _ (exit.at ht)
    · exact failed
  | sendHalt => trivial
  | sendFailed | sendRefused => exact failed
  | sendViolated _ ht hj => exact hj (exit.at ht)
  | sendResume _ _ _ hk => exact sent _ hk
end AfterC
end Solidity.MappingSum

namespace Solidity.Examples.SumInvariants.EnglishAuction
open MappingSum Lifetime
open Accounting (checked)
attribute [local irreducible] bsum
attribute [local semireducible] Path.append Path.index
/-- The benchmark's contract. -/
abbrev Auction : Contract := Benchmark.Governance.EnglishAuction.EnglishAuction
/-- `pendingReturns`. -/ abbrev refunds : MapSlot Auction := ⟨"pendingReturns", rfl⟩
/-- `highestBid`. -/ abbrev bidVar : SRef Auction (.prim .uint) := .ofRoot "highestBid" rfl
/-- `highestBidder`. -/ abbrev bidder : SRef Auction (.prim .uint) := .ofRoot "highestBidder" rfl
/-- `beneficiary`. -/ abbrev payee : SRef Auction (.prim .uint) := .ofRoot "beneficiary" rfl
/-- `auctionEndTime`. -/ abbrev endTime : SRef Auction (.prim .uint) := .ofRoot "auctionEndTime" rfl
/-- `ended`. -/ abbrev endedVar : SRef Auction (.prim .bool) := .ofRoot "ended" rfl
/-- The value of `ended`. -/ def isEnded (s : Storage Auction) : Bool :=
  match s.find endedVar with | some (.prim b) => boolT b | none => false
/-- `highestBid` while the auction is open. -/
def openBid (s : Storage Auction) : Int := if isEnded s then 0 else readWord s bidVar
/-- (1) **Solvency**: `funds` cover all pending refunds and the open highest bid. -/
def Covered (s : Storage Auction) (funds : Int) : Prop := refunds.sum s + openBid s ≤ funds
/-- Solvency of a running state, and between transactions. -/
def Solvent {Γ : Ctx} (σ : State Auction Γ) : Prop := Covered σ.storage σ.selfBalance.1
def SolventWorld (w : World Auction) : Prop := Covered w.storage w.balance.1
/-- A write of a refund entry leaves the open bid. -/
theorem entry_off {k v : Word} {s t : Storage Auction}
    (h : s.save (refunds.cell k) (.prim v) = some t) :
    openBid t = openBid s ∧ isEnded t = isEnded s := by
  have e₁ := find_off (q := bidVar) (show "pendingReturns" ≠ "highestBid" by decide) h
  have e₂ := find_off (q := endedVar) (show "pendingReturns" ≠ "ended" by decide) h
  simp only [openBid, isEnded, readWord, e₁, e₂, and_self]
theorem ended_off {T : Ty} {r : SRef Auction T} {x : SVal T} {s t : Storage Auction}
    (ne : r.root ≠ "ended") (h : s.save r x = some t) : isEnded t = isEnded s := by
  unfold isEnded; rw [find_off (q := endedVar) ne h]
/-- One statement that calls nobody back, by its `After` rule; `write` is an assignment. -/
local macro "step " rule:ident : tactic =>
  `(tactic| (refine AfterC.det rfl ?_; simp only [Stmt.runC]; apply $rule))
local macro "write " r:term : tactic =>
  `(tactic| (refine AfterC.det rfl ?_; simp only [Stmt.runC]; refine assign (r := $r) rfl ?_))
/-- Leave the function: only the storage and the funds of its last state matter. -/
local macro "leave" : tactic =>
  `(tactic| (refine AfterC.nil ?_; rintro v ⟨vs, vb, -⟩; refine AfterC.nil ?_; rw [vs, vb]))
/-! ## (2) `bid` -/
/-- What a successful `bid` does to the storage. -/
structure Bid (tx : TTx) (s t : Storage Auction) : Prop where
  (higher : readWord s bidVar < tx.msgValue.1) (highest : readWord t bidVar = tx.msgValue.1)
  (sum : refunds.sum t = refunds.sum s + readWord s bidVar) (ended : isEnded t = isEnded s)
/-- The old highest bid moves into the mapping, whoever sends and whatever it was. -/
theorem bid_moves (J : StateInv Auction) (σ : State Auction []) :
    AfterC J σ sol[Auction]{ bid(); } fun t =>
      Bid σ.tx σ.storage t.storage ∧ t.selfBalance = σ.selfBalance := by
  apply AfterC.enter; rintro t ⟨hs, hb, ht⟩; rw [← hs, ← hb, ← ht]; clear hs hb ht σ
  step requireVal; intro _; step requireVal; intro hc
  have higher : readWord t.storage bidVar < t.tx.msgValue.1 := by
    obtain ⟨x, hx, hc⟩ := tbind_ok_inv hc; cases hx; obtain ⟨y, hy, hc⟩ := tbind_ok_inv hc
    exact read_val (p := bidVar) rfl hy ▸ of_decide_eq_true (Except.ok.inj hc)
  -- The last two writes, from the storage after the credit.
  have finish (u : State Auction []) (htx : u.tx = t.tx) (hb : u.selfBalance = t.selfBalance)
      (hsum : refunds.sum u.storage = refunds.sum t.storage + readWord t.storage bidVar)
      (he : isEnded u.storage = isEnded t.storage) :
      AfterC J u (.cons (.assign (.root "highestBidder" rfl) (.val (.simple (.env .msgSender rfl))))
        (.cons (.assign (.root "highestBid" rfl) (.val (.simple (.env .msgValue rfl)))) .nil))
        fun u => ∀ v : State Auction [], SameWorld v u → AfterC J v .nil fun w =>
          Bid t.tx t.storage w.storage ∧ w.selfBalance = t.selfBalance := by
    write bidder; intro _ s₁ _ h₁; write bidVar; intro x s₂ hx h₂; cases hx; leave
    refine ⟨⟨higher, (read_save h₂).trans (by rw [← htx]; rfl), ?_, ?_⟩, hb⟩
    · exact (refunds.frame (by decide) h₂).trans ((refunds.frame (by decide) h₁).trans hsum)
    · exact (ended_off (by decide) h₂).trans ((ended_off (by decide) h₁).trans he)
  apply AfterC.ite <;> intro hc <;> obtain ⟨x, hx, hc⟩ := tbind_ok_inv hc
  · step declVal; intro k _
    step mapOpVal; intro y hy v s₁ hv h₁; refine AfterC.nil ?_
    replace hv : v.val = readWord t.storage (refunds.cell k) + y.val := checked hv
    have := read_val (σ := t.push (t := .val .uint) k) (p := bidVar) rfl hy
    change y.val = readWord t.storage bidVar at this; have := refunds.sum_save _ _ _ _ h₁
    change _ = refunds.sum t.storage - readWord t.storage (refunds.cell k) + _ at this
    exact finish _ rfl rfl (show refunds.sum s₁ = _ + _ by omega) (entry_off h₁).2
  · have := read_val (p := bidVar) rfl hx
    have h0 : x.val = 0 := by simpa using (show (x.val != 0) = false from Except.ok.inj hc)
    exact .nil (finish _ rfl rfl (show refunds.sum t.storage = _ by omega) rfl)
/-- **`bid` keeps solvency**, from the funds `before` the payment; `credit`: they grew by at
least `msg.value` on entry. -/
theorem bid_keeps {σ : State Auction []} {before : Int}
    (credit : before + σ.tx.msgValue.1 ≤ σ.selfBalance.1) (h : Covered σ.storage before)
    (o) (run : Prog.run σ sol[Auction]{ bid(); } = .ok o) : Solvent o.st := by
  obtain ⟨m, hb⟩ := (bid_moves ⟨fun _ => True, false⟩ σ).run o run
  have := m.higher; unfold Solvent Covered openBid at *; rw [m.sum, m.ended, m.highest, hb]
  split at h <;> simp only [*, if_true, if_false, Bool.false_eq_true] <;> omega
/-! ## (4) `withdraw` and (5) `auctionEnd` -/
section
variable (tx : TTx) (s : Storage Auction) (b : Int) (s' : Storage Auction) (b' : Int)
/-- The sender's recorded refund. -/ abbrev due : Int := readWord s (refunds.cell tx.msgSender)
/-- No claim and no funds changed. -/
structure Kept : Prop where
  (sum : refunds.sum s' = refunds.sum s) (openBid : openBid s' = openBid s)
  (entry : due tx s' = due tx s) (funds : b' = b)
/-- The sender's refund cleared and paid. -/
structure Refunded : Prop where
  (owed : 0 < due tx s) (funded : due tx s ≤ b) (sum : refunds.sum s' = refunds.sum s - due tx s)
  (openBid : openBid s' = openBid s) (entry : due tx s' = 0)
  funds : b' = b - if tx.msgSender.1 = tx.selfAddress.1 then 0 else due tx s
/-- The auction ended and the highest bid paid out. -/
structure Closed : Prop where
  (running : isEnded s = false) (ended : isEnded s' = true) (sum : refunds.sum s' = refunds.sum s)
  (highest : readWord s' bidVar = readWord s bidVar) (funded : readWord s bidVar ≤ b)
  funds : b' = b - if readWord s payee = tx.selfAddress.1 then 0 else readWord s bidVar
variable {tx s b s' b'}
theorem Kept.covered (k : Kept tx s b s' b') (h : Covered s b) : Covered s' b' := by
  unfold Covered; rw [k.sum, k.openBid, k.funds]; exact h
theorem Refunded.covered (r : Refunded tx s b s' b') (h : Covered s b) : Covered s' b' := by
  have := r.owed; unfold Covered at *; rw [r.sum, r.openBid, r.funds]; split <;> omega
theorem Closed.covered (c : Closed tx s b s' b') (h : Covered s b) : Covered s' b' := by
  have := (bounds s bidVar).1; unfold Covered openBid at *
  rw [c.sum, c.ended, c.funds, if_pos rfl]; rw [c.running, if_neg (by decide)] at h; split <;> omega
variable {J : StateInv Auction} {K : Storage Auction → Int → Prop} {σ : State Auction []}
/-- `withdraw` when the payee keeps `K`: nothing due, paid, or failed and restored. -/
theorem withdraw_runs (callee : ∀ g, J.holds g ↔ K g.storage g.selfBalance.1)
    (exit : ∀ s b, Refunded σ.tx σ.storage σ.selfBalance.1 s b → K s b) :
    AfterC J σ sol[Auction]{ withdraw(); } fun t =>
      (due σ.tx σ.storage = 0 ∧ Kept σ.tx σ.storage σ.selfBalance.1 t.storage t.selfBalance.1) ∨
      K t.storage t.selfBalance.1 ∨ (0 < due σ.tx σ.storage ∧
        Kept σ.tx σ.storage σ.selfBalance.1 t.storage t.selfBalance.1) := by
  apply AfterC.enter; rintro t ⟨hs, hb, ht⟩; rw [← hs, ← hb, ← ht] at exit ⊢
  step declVal; intro amt ha
  replace ha : amt.val = due t.tx t.storage := read_val (p := refunds.cell t.tx.msgSender) rfl ha
  apply AfterC.ite <;> intro hc
  · have pos : 0 < amt.val := of_decide_eq_true (Except.ok.inj hc)
    write (refunds.cell t.tx.msgSender); intro z s₁ hz h₁; cases hz
    have sum₁ : refunds.sum s₁ = refunds.sum t.storage - due t.tx t.storage + 0 :=
      refunds.sum_save _ _ _ _ h₁
    have read₁ : due t.tx s₁ = 0 := read_save h₁; step decl; intro _
    apply AfterC.send
    · intro to amt' hto ha' hp; cases hto; cases ha'
      have := pay_funds hp
      exact (callee _).2 (exit _ _ ⟨by omega, ha ▸ this.1, sum₁.trans (Int.add_zero _),
        (entry_off h₁).1, read₁, ha ▸ this.2⟩)
    · intro u hu
      apply AfterC.ite <;> intro hc <;> try cases hc
      step localWrite; intro _; refine AfterC.nil (AfterC.nil ?_); leave
      exact .inr (.inl ((callee _).1 hu))
    · apply AfterC.ite <;> intro hc <;> try cases hc
      write (refunds.cell t.tx.msgSender); intro z s₂ hz h₂; cases hz
      have sum₂ : refunds.sum s₂ = refunds.sum s₁ - due t.tx s₁ + amt.val :=
        refunds.sum_save _ _ _ _ h₂
      step localWrite; intro _; refine AfterC.nil (AfterC.nil ?_); leave
      exact .inr (.inr ⟨by omega, show refunds.sum s₂ = _ by omega,
        (entry_off h₂).1.trans (entry_off h₁).1, (read_save h₂).trans ha, rfl⟩)
  · have zero : ¬ 0 < amt.val := of_decide_eq_false (Except.ok.inj hc)
    have : 0 ≤ due t.tx t.storage := (bounds t.storage (refunds.cell t.tx.msgSender)).1
    step localWrite; intro _; refine AfterC.nil ?_; leave; exact .inl ⟨by omega, rfl, rfl, rfl, rfl⟩
/-- `auctionEnd` when the payee keeps `K`; it runs only while `ended` is false. -/
theorem auctionEnd_runs (callee : ∀ g, J.holds g ↔ K g.storage g.selfBalance.1)
    (exit : ∀ s b, Closed σ.tx σ.storage σ.selfBalance.1 s b → K s b) :
    AfterC J σ sol[Auction]{ auctionEnd(); } fun t => K t.storage t.selfBalance.1 := by
  apply AfterC.enter; rintro t ⟨hs, hb, ht⟩; rw [← hs, ← hb, ← ht] at exit
  step requireVal; intro _; step requireVal; intro hc
  have running : isEnded t.storage = false := by
    obtain ⟨x, hx, hc⟩ := tbind_ok_inv hc; obtain ⟨r, hr, hx⟩ := tbind_ok_inv hx; cases hr
    obtain ⟨y, hy, hx⟩ := tbind_ok_inv hx; cases hx
    unfold isEnded; rw [show t.storage.find endedVar = some y from TRes.ofOpt_ok hy]
    cases y with | prim b => cases b <;> first | rfl | cases hc
  write endedVar; intro z s₁ hz h₁; cases hz
  have ended : isEnded s₁ = true := by unfold isEnded; rw [Storage.find_save_same h₁]; rfl
  apply AfterC.transfer
  · intro to amt hto ha hp
    have e₁ : readWord s₁ payee = readWord t.storage payee := read_off (by decide) h₁
    have e₂ : readWord s₁ bidVar = readWord t.storage bidVar := read_off (by decide) h₁
    replace hto := (read_val (p := payee) rfl hto).trans e₁
    replace ha := (read_val (p := bidVar) rfl ha).trans e₂; have := pay_funds hp
    exact (callee _).2 (exit _ _ ⟨running, ended, refunds.frame (by decide) h₁, e₂,
      ha ▸ this.1, by rw [← ha, ← hto]; exact this.2⟩)
  · intro u hu; leave; exact (callee _).1 hu
/-- **The premise on a callback**: `J` is exactly `Solvent`. `→` is what the payee guarantees
when it returns; `←` makes `Solvent` owed where control leaves. -/
def CalleeSolvent (J : StateInv Auction) : Prop := ∀ g, J.holds g ↔ Solvent g
/-- With callbacks from `send` (`callee` is used there only). -/
theorem withdraw_keeps_callback (callee : CalleeSolvent J) (h : Solvent σ) :
    AfterC J σ sol[Auction]{ withdraw(); } Solvent :=
  fun o he => by
    have := withdraw_runs callee (fun _ _ r => r.covered h) o he
    cases o <;> first | exact this.elim (·.2.covered h) (·.elim id (·.2.covered h)) | exact this
/-- With callbacks from `transfer` (`callee` is used there only). -/
theorem auctionEnd_keeps_callback (callee : CalleeSolvent J) (h : Solvent σ) :
    AfterC J σ sol[Auction]{ auctionEnd(); } Solvent :=
  auctionEnd_runs callee fun _ _ c => c.covered h
/-- **The three cases of a successful `withdraw`.** -/
theorem withdraw_cases {o} (run : Prog.run σ sol[Auction]{ withdraw(); } = .ok o) :
    (due σ.tx σ.storage = 0 ∧ Kept σ.tx σ.storage σ.selfBalance.1 o.st.storage o.st.selfBalance.1) ∨
    Refunded σ.tx σ.storage σ.selfBalance.1 o.st.storage o.st.selfBalance.1 ∨
    (0 < due σ.tx σ.storage ∧
      Kept σ.tx σ.storage σ.selfBalance.1 o.st.storage o.st.selfBalance.1) :=
  (withdraw_runs (J := ⟨fun g => Refunded σ.tx σ.storage σ.selfBalance.1 g.storage
    g.selfBalance.1, false⟩) (fun _ => .rfl) fun _ _ => id).run o run
/-- A successful `auctionEnd`. -/
theorem auctionEnd_closes {o} (run : Prog.run σ sol[Auction]{ auctionEnd(); } = .ok o) :
    Closed σ.tx σ.storage σ.selfBalance.1 o.st.storage o.st.selfBalance.1 :=
  (auctionEnd_runs (J := ⟨fun g => Closed σ.tx σ.storage σ.selfBalance.1 g.storage
    g.selfBalance.1, false⟩) (fun _ => .rfl) fun _ _ => id).run o run
/-- **`withdraw` keeps solvency.** -/ theorem withdraw_keeps (h : Solvent σ) {o}
    (run : Prog.run σ sol[Auction]{ withdraw(); } = .ok o) : Solvent o.st :=
  (withdraw_cases run).elim (·.2.covered h) (·.elim (·.covered h) (·.2.covered h))
/-- **`auctionEnd` keeps solvency.** -/ theorem auctionEnd_keeps (h : Solvent σ) {o}
    (run : Prog.run σ sol[Auction]{ auctionEnd(); } = .ok o) : Solvent o.st :=
  (auctionEnd_closes run).covered h
/-- After the end `auctionEnd` never succeeds. -/
theorem no_second_end (h : isEnded σ.storage = true) (o) :
    Prog.run σ sol[Auction]{ auctionEnd(); } ≠ .ok o := fun run => by
  have := (auctionEnd_closes run).running; rw [h] at this; cases this
end
/-! ## (3) The constructor, and the lifetime -/
/-- The initial storage claims nothing. -/
theorem initial : refunds.sum (Storage.init Auction) + openBid (Storage.init Auction) = 0 := by
  rw [refunds.initial]; decide +kernel
theorem constructor_keeps (J : StateInv Auction) {σ : State Auction _} (h : Solvent σ) :
    AfterC J σ sumCall[Auction]{ constructor } Solvent := by
  apply AfterC.enter; rintro t ⟨hs, hb, -⟩; unfold Solvent at *; rw [← hs, ← hb] at h
  write payee; intro _ s₁ _ h₁; write endTime; intro _ s₂ _ h₂; leave
  show Covered s₂ _; unfold Covered openBid
  rw [ended_off (by decide) h₂, read_off (by decide) h₂, refunds.frame (by decide) h₂]
  show refunds.sum s₁ + (if isEnded s₁ then 0 else readWord s₁ bidVar) ≤ _
  rw [ended_off (by decide) h₁, read_off (by decide) h₁, refunds.frame (by decide) h₁]; exact h
/-- The three external calls. -/ inductive Action where | bid | withdraw | auctionEnd
/-- The auction's transactions; it is deployed with `(biddingTime, recipient)`. -/
def auction : System Auction (Word × Word) Action where
  deploy := fun (time, to) => .cons (.block
    (.cons (.declLocal .uint (.user "biddingTime") (some (.simple (.lit time.1 time.2))))
      (.cons (.declLocal .uint (.user "recipient") (some (.simple (.lit to.1 to.2))))
        sumCall[Auction]{ constructor }))) .nil
  call
    | .bid => sol[Auction]{ bid(); }
    | .withdraw => sol[Auction]{ withdraw(); }
    | .auctionEnd => sol[Auction]{ auctionEnd(); }
  payable := fun a => match a with | .bid => true | _ => false
theorem covered_reset {s : Storage Auction} {b : Int} :
    Covered (Storage.resetTransient s) b ↔ Covered s b := by
  have off {T : Ty} (q : SRef Auction T) : (Storage.resetTransient s).find q = s.find q := by
    rw [Storage.resetTransient_find, if_neg (by exact List.not_mem_nil)]
  unfold Covered openBid isEnded readWord; rw [refunds.sum_reset (by decide), off, off]
/-- **A successful deployment is solvent.** -/
theorem deployed {d : Word × Word} {tx : TTx} {σ : State Auction []}
    (run : Auction.deployT (auction.deploy d) tx = .ok σ) : SolventWorld (.ofState σ) := by
  unfold Contract.deployT at run; split at run <;> try cases run
  obtain ⟨o, hr, e⟩ := tbind_ok_inv run; cases e
  have : AfterC ⟨fun _ => True, false⟩ (State.deploy Auction tx) (auction.deploy d) Solvent := by
    refine AfterC.det rfl ?_; simp only [Stmt.runC]
    intro o ho; obtain ⟨o', ho', rfl⟩ := tmap_ok_inv ho; refine AfterC.nil ?_
    rw [← Prog.runR_eq] at ho'
    refine AfterC.run (J := ⟨fun _ => True, false⟩) (Q := Solvent) ?_ o' ho'
    step decl; intro _; step decl; intro _
    exact constructor_keeps _ (Int.le_trans (Int.le_of_eq initial) (PrimTy.uint_nonneg tx.msgValue))
  exact covered_reset.2 (this.run o hr)
/-- **Every committed transaction keeps solvency**, from the world before its payment. -/
theorem run_keeps {w v : World Auction} {a : Action} {tx : TTx} (h : SolventWorld w)
    (run : auction.run w a tx = .ok v) : SolventWorld v := by
  obtain ⟨σ, o, he, hr, rfl⟩ := System.run_ok run; obtain ⟨hb, ht⟩ := enter_credits he
  have hs : Covered σ.storage w.balance.1 := World.enter_storage he ▸ covered_reset.2 h
  have paid : Solvent σ := by
    have := PrimTy.uint_nonneg tx.msgValue; unfold Solvent Covered at *; omega
  refine covered_reset.2 (?_ : Solvent o.st)
  cases a with
  | bid => exact bid_keeps (by rw [ht, hb]; exact Int.le_refl _) hs o hr
  | withdraw => exact withdraw_keeps paid hr
  | auctionEnd => exact auctionEnd_keeps paid hr
/-- **Solvency holds in every reachable state.** -/
theorem always_solvent : AG auction SolventWorld :=
  (Invariant.ofRuns (fun _ _ _ _ => deployed) (fun _ _ _ _ _ _ => run_keeps)
    fun _ _ _ h => h).always
/-- (6) The balance covers each single refund, and the highest bid while the auction is open. -/
theorem covers {s : Storage Auction} {b : Int} (h : Covered s b) (k : Word) :
    readWord s (refunds.cell k) ≤ b ∧ (isEnded s = false → readWord s bidVar ≤ b) := by
  have := refunds.le_sum s k; have := (bounds s bidVar).1; have := (bounds s (refunds.cell k)).1
  unfold Covered openBid at h; refine ⟨by split at h <;> omega, fun e => ?_⟩
  rw [e, if_neg (by decide)] at h; omega
/-! ## (5) A bid after the end, and (8) controls -/
/-- A transaction to the contract at address `9`, at time `0`. -/
def call (sender value : Word) : TTx :=
  { msgSender := sender, msgValue := value, selfAddress := ⟨9, rfl⟩ }
/-- Deployed for `5` with bidding time `0`; `1` bids 1; the auction is ended. -/
def closed : World Auction :=
  let w := World.ofState (okVal (Auction.deployT (auction.deploy (⟨0, rfl⟩, ⟨5, rfl⟩))
    (call ⟨5, rfl⟩ ⟨0, rfl⟩)) (by decide +kernel))
  let w := okVal (auction.run w .bid (call ⟨1, rfl⟩ ⟨1, rfl⟩)) (by decide +kernel)
  okVal (auction.run w .auctionEnd (call ⟨3, rfl⟩ ⟨0, rfl⟩)) (by decide +kernel)
/-- Then `2` bids 2, at the same time. -/ def lateBid : World Auction :=
  okVal (auction.run closed .bid (call ⟨2, rfl⟩ ⟨2, rfl⟩)) (by decide +kernel)
/-- **`bid` can succeed after the end** (`closed` has ended), and then the balance does not cover
the refunds and the recorded highest bid together. -/
theorem late_bid_uncovered : isEnded closed.storage = true ∧
    auction.run closed .bid (call ⟨2, rfl⟩ ⟨2, rfl⟩) = .ok lateBid ∧
    Lifetime.Reachable auction lateBid ∧
    lateBid.balance.1 < refunds.sum lateBid.storage + readWord lateBid.storage bidVar := by
  have commit {w v : World Auction} {a : Action} {tx : TTx} (r : Lifetime.Reachable auction w)
      (e : auction.run w a tx = .ok v) (acc : w.accepts tx) : Lifetime.Reachable auction v :=
    .step r (.commit acc trivial e)
  refine ⟨by decide +kernel, okVal_eq _, commit (commit (commit
    (.init ⟨_, _, _, trivial, okVal_eq _, rfl⟩) (okVal_eq _) ?_) (okVal_eq _) ?_)
    (okVal_eq _) ?_, ?_⟩
  iterate 3 refine ⟨?_, ?_, ?_⟩ <;> decide +kernel; have := refunds.le_sum lateBid.storage ⟨1, rfl⟩
  have h : readWord lateBid.storage (refunds.cell ⟨1, rfl⟩) = 1 ∧
    readWord lateBid.storage bidVar = 2 ∧ lateBid.balance.1 = 2 := by decide +kernel
  omega
/-- A transaction running from storage `s` with `funds`, nothing credited. -/
def entering (s : Storage Auction) (tx : TTx) (funds : Word) : State Auction [] :=
  { World.observe ⟨s, [], funds, tx.selfAddress, tx.timestamp⟩ with tx := tx }
/-- `credit` is needed: a bid of the contract to itself that moves no Ether breaks solvency. -/
theorem self_bid_needs_credit : ∃ σ : State Auction [], σ.tx.msgSender = σ.tx.selfAddress ∧
    Solvent σ ∧ ∃ o, Prog.run σ sol[Auction]{ bid(); } = .ok o ∧ ¬ Solvent o.st :=
  ⟨entering (Storage.init Auction) (call ⟨9, rfl⟩ ⟨1, rfl⟩) ⟨0, rfl⟩, rfl,
    covered_reset.2 (Int.le_of_eq initial), _, okVal_eq (by decide +kernel), fun h =>
      absurd ((covers h ⟨0, rfl⟩).2 (by decide +kernel)) (by decide +kernel)⟩
/-- `1` is due 5 and the contract holds 4: a typed state, not a reachable one. -/
def insolvent : State Auction [] :=
  entering (((Storage.init Auction).save (refunds.cell ⟨1, rfl⟩) (.prim ⟨5, rfl⟩)).getD
    (Storage.init Auction)) (call ⟨1, rfl⟩ ⟨0, rfl⟩) ⟨4, rfl⟩
/-- **Control**: without solvency the refund is not paid; `withdraw` returns `false`. -/
theorem insolvent_refund : ¬ Solvent insolvent ∧
    ∃ o, Prog.run insolvent sol[Auction]{ bool ok = withdraw(); } = .ok o ∧ o.st.env.1 = false ∧
      readWord o.st.storage (refunds.cell ⟨1, rfl⟩) = 5 ∧ o.st.selfBalance.1 = 4 :=
  ⟨fun h => absurd (covers h ⟨1, rfl⟩).1 (by decide +kernel),
    _, okVal_eq (by decide +kernel), by decide +kernel⟩
/-- info: 'Solidity.Examples.SumInvariants.EnglishAuction.always_solvent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms always_solvent
/-- info: 'Solidity.Examples.SumInvariants.EnglishAuction.withdraw_keeps_callback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms withdraw_keeps_callback
/-- info: 'Solidity.Examples.SumInvariants.EnglishAuction.auctionEnd_keeps_callback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms auctionEnd_keeps_callback
/-- info: 'Solidity.Examples.SumInvariants.EnglishAuction.covers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms covers
/-- info: 'Solidity.Examples.SumInvariants.EnglishAuction.late_bid_uncovered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms late_bid_uncovered
/-- info: 'Solidity.Examples.SumInvariants.EnglishAuction.insolvent_refund' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms insolvent_refund
end Solidity.Examples.SumInvariants.EnglishAuction

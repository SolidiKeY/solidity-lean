import Solidity.Examples.Benchmark.Governance.EnglishAuction
import Solidity.Examples.SumInvariants.WrappedEther
import Solidity.Examples.TotalSpecs.CappedSupply
import Solidity.Examples.TotalSpecs.HashForEther
import Solidity.Examples.TotalSpecs.SwcWallet

/-!
# English auction: when `bid`, `withdraw` and `auctionEnd` return

The model of `Benchmark/Governance/EnglishAuction.lean`, unchanged, in `Prog.run`, where the
recipient of a payment runs no code of its own.

* `bid_total`, `bid_ends`: `bid` returns exactly when the time is at most `auctionEndTime`,
  `msg.value` is above `highestBid` and, if `highestBid` is not 0, the refund credit fits in a word;
  otherwise it reverts. `Outbid` says what it leaves.
* `withdraw_total`, `withdraw_returns`: `withdraw` always returns, `true` with the sender's credit
  cleared or `false` with every credit kept (`Withdrew`); `withdraw_unpaid`: both happen.
* `auctionEnd_total`, `auctionEnd_ends`: `auctionEnd` returns exactly when the time is at least
  `auctionEndTime`, the auction is not `ended`, the contract's balance covers `highestBid`, and the
  beneficiary accepts the payment; otherwise it reverts. `Closed` says what it leaves.
* `auctionEnd_once`: after a returning `auctionEnd`, a call from any state with its storage reverts.
* `overlap`, `both_return`: **at exactly `auctionEndTime` both time checks pass**, so `bid` and
  `auctionEnd` can both return. `bid` does not read `ended`: `bid_after_end` is a bid that returns
  after the auction was ended and paid out.

No term says whether the beneficiary accepts (the table `TTx.ext`), so `requires` of `auctionEnd`
says it with a diamond, `⟨ beneficiary.transfer(highestBid); ⟩ true` (`holds_endReq`).
A `TotalSpec` accepts an exhausted run at the diamond; the run-level theorems exclude one.
Whether the balance covers the credits (solvency) is not treated.
-/

namespace Solidity.Examples.TotalSpecs.EnglishAuction
open MappingSum hiding Ends
open PaymentConditions Solidity.Examples.Benchmark.Governance.EnglishAuction
open SumInvariants.Burnable (root_frame)
open CappedSupply (ends_seq ends_ite ends_mono total_of_ends)
open HashForEther (holds_returns)
open SumInvariants.Withdrawal (word find_word eval_read Ends)
attribute [local semireducible] Path.append Path.index

/-! ## Steps that `Withdrawal.Ends` and `CappedSupply` do not have -/
section General
variable {C : Contract} {Γ Δ : Ctx} {σ : State C Γ} {b : Prop} {Q : State C Δ → Prop}
/-- `require(c);` -/
theorem require {c : Val C Γ .bool} {v : Bool} {next : TStep C Γ Δ} (hc : c.evalT σ = .ok v)
    (hb : b → v = true) (h : v = true → Ends σ next b Q) :
    Ends σ (TRun.seq (TRun.require c) next) b Q := by
  cases v with
  | true => exact .seq (o := ⟨σ, List.prefix_refl _⟩) (by unfold TRun.require; rw [hc]; rfl) (h rfl)
  | false => exact .stop (by unfold TRun.require; rw [hc]; rfl) fun h' => nomatch hb h'
/-- `x = true;` or `x = false;` -/
theorem assign_bool {l : Loc C Γ (.prim .bool)} {v : Bool} {r : SRef C (.prim .bool)}
    {t : Storage C} (hl : l.resolveT σ = .ok r)
    (ht : σ.storage.save r (.prim (p := .bool) v) = some t) :
    TRun.assign l (.val (.simple (.bool v))) σ = .ok ⟨σ.withStorage t, List.prefix_refl _⟩ := by
  have hv : (Src.val (.simple (.bool v)) : Src C Γ (.prim .bool)).valueT σ =
      .ok (.prim (p := .bool) v) := by simp only [Src.valueT, Val.evalT]; rfl
  unfold TRun.assign; rw [hv, ok_bind, hl, ok_bind, show σ.storage.write r _ = some t from ht]; rfl
/-- The simple expression with the value `v`. -/
abbrev lit (v : Word) : Simple C Γ .uint := .lit v.val v.property
/-- `m[k] += e;` for an `e` that evaluates. -/
theorem credit {name : Name} {hm : C.rootType name = some MapTy} {k : Simple C Γ .uint}
    {e : Val C Γ .uint} {a : Word} {next : TStep C Γ Δ} (he : e.evalT σ = .ok a) (p)
    (hp : (MapSlot.mk name hm).cell (k.evalT σ) = p)
    (hb : b → readWord σ.storage p + a.val < Semantics.uintBound)
    (h : ∀ v t, v.val = readWord σ.storage p + a.val → σ.storage.save p (.prim v) = some t →
      Ends (σ.withStorage t) next b Q) :
    Ends σ (TRun.seq (TRun.opAssign .add (.index .map (.loc (.root name hm)) k) e) next) b Q := by
  have run : TRun.opAssign .add (.index .map (.loc (.root name hm)) k) e σ =
      TRun.opAssign .add (.index .map (.loc (.root name hm)) k) (.simple (lit a)) σ := by
    unfold TRun.opAssign; rw [he]; rfl
  have := Ends.credit (a := lit a) (next := next) p hp hb h
  unfold Ends TRun.seq at *; rw [run]; exact this
/-- A transfer whose operands evaluate, last in its body. -/
theorem transfer {r e : Val C Γ .uint} {x a : Word} {Q : State C Γ → Prop} (hr : r.evalT σ = .ok x)
    (he : e.evalT σ = .ok a) (hb : b ↔ σ.canPay x a = true) (h : Q (σ.pay x a.val)) :
    Ends σ (TRun.seq (TRun.transfer r e) TRun.nil) b Q := by
  have run : TRun.transfer r e σ = TRun.transfer (.simple (lit x)) (.simple (lit a)) σ := by
    unfold TRun.transfer; rw [hr, he]; rfl
  have := Ends.transfer (r := lit x) (a := lit a) (σ := σ) (Q := Q) fun _ => h
  rw [propext hb]; unfold Ends TRun.seq at *; rw [run]; exact this
/-- `find(st, l)` for a location that is always readable. -/
theorem eval_word {st : Tm C Γ .st} {l : Tm C Γ (.path (.prim .uint))} {s : Storage C}
    {p : SRef C (.prim .uint)} (hs : st.eval σ = some s) (hl : l.eval σ = some p)
    (hp : p.path.total = true := by rfl) : (Tm.app2 .find st l).eval σ = some (word s p) := by
  obtain ⟨v, hv, e⟩ := Runs.eval_find hs hl (find_word s hp ▸ rfl)
  exact hv.trans (congrArg some (Subtype.ext e))
/-- A comparison as a formula. -/
theorem holds_cmp {t : Tm C Γ (.val .bool)} {c : Prop} [Decidable c]
    (h : t.eval σ = some (decide c : Bool)) :
    holds σ (.eq t (.app0 (.lit (p := .bool) true))) ↔ c :=
  (holds_eq_of_eval h rfl).trans decide_eq_true_iff
end General

/-! ## The state variables -/
local instance : InContract := ⟨EnglishAuction⟩
open scoped Scoped
variable {Γ : Ctx}
/-- A `uint` or `address` state variable. -/
abbrev var (name : Name) (h : EnglishAuction.rootType name = some (.prim .uint) := by rfl) :
    SRef EnglishAuction (.prim .uint) := .ofRoot name h
/-- `pendingReturns`. -/
abbrev pending : MapSlot EnglishAuction := ⟨"pendingReturns", rfl⟩
/-- `auctionEndTime`. -/
abbrev endTime (s : Storage EnglishAuction) := word s (var "auctionEndTime")
/-- `highestBid`. -/ abbrev highest (s : Storage EnglishAuction) := word s (var "highestBid")
/-- `highestBidder`. -/ abbrev leader (s : Storage EnglishAuction) := word s (var "highestBidder")
/-- `beneficiary`. -/ abbrev seller (s : Storage EnglishAuction) := word s (var "beneficiary")
/-- `pendingReturns[k]`. -/
abbrev owed (s : Storage EnglishAuction) (k : Word) := word s (pending.cell k)
/-- `ended`. -/
def ended (s : Storage EnglishAuction) : Bool := (s.get (f := "ended") (T := .prim .bool) rfl).view

section Saves
variable {s t : Storage EnglishAuction} {T : Ty} {r : SRef EnglishAuction T} {x : SVal T}
/-- A write leaves the words of other state variables. -/
theorem kept (hs : s.save r x = some t) {p : SRef EnglishAuction (.prim .uint)}
    (ne : r.root ≠ p.root) : word t p = word s p := Subtype.ext (root_frame ne hs)
/-- A write leaves `ended`, if it is to another state variable. -/
theorem kept_ended (hs : s.save r x = some t) (ne : r.root ≠ "ended") : ended t = ended s := by
  refine congrArg SVal.view (Option.some.inj
    (Storage.find_save_frame (q := .ofRoot "ended" rfl) ?_ hs :))
  rw [SRef.labels_eq, SRef.labels_eq, Theory.diverges, if_neg]
  simp only [Semantics.Selector.root.injEq]; exact ne
theorem ne_pending {n : Name} (h : n ≠ "pendingReturns") {k : Word} : n ≠ (pending.cell k).root := h
theorem pending_ne {n : Name} (h : "pendingReturns" ≠ n) {k : Word} : (pending.cell k).root ≠ n := h
/-- A word just written. -/
theorem saved {p : SRef EnglishAuction (.prim .uint)} {v : Word}
    (hs : s.save p (.prim v) = some t) : word t p = v := Subtype.ext (read_save hs)
/-- A write to one credit leaves the others. -/
theorem kept_owed {k v j : Word} (hs : s.save (pending.cell k) (.prim v) = some t) (ne : j ≠ k) :
    owed t j = owed s j := by
  refine Subtype.ext ((Moved.entry (m := pending) (p := var "highestBid") (k := k)
    (d := v.val - readWord s (pending.cell k)) rfl (by decide) (by omega) hs).others j ne)
end Saves

/-! ## `bid` -/
/-- `bid();`. -/ abbrev bidP : Prog EnglishAuction [] [] := sol{ bid(); }
def bidCall : Fml EnglishAuction [] := dl!{ [ bid(); ] true }
/-- When `bid` returns. -/
def BidOk (σ : State EnglishAuction Γ) : Prop :=
  σ.tx.timestamp.val ≤ (endTime σ.storage).val ∧ (highest σ.storage).val < σ.tx.msgValue.val ∧
    ((highest σ.storage).val ≠ 0 →
      (owed σ.storage (leader σ.storage)).val + (highest σ.storage).val < Semantics.uintBound)
/-- What `bid` leaves: the new bid, the refund of the old one, and the rest as it was. -/
structure Outbid {Δ : Ctx} (σ : State EnglishAuction Γ) (t : State EnglishAuction Δ) : Prop where
  highest : highest t.storage = σ.tx.msgValue
  leader : leader t.storage = σ.tx.msgSender
  refund : (EnglishAuction.highest σ.storage).val ≠ 0 →
    (owed t.storage (EnglishAuction.leader σ.storage)).val =
      (owed σ.storage (EnglishAuction.leader σ.storage)).val +
        (EnglishAuction.highest σ.storage).val
  first : (EnglishAuction.highest σ.storage).val = 0 → ∀ k, owed t.storage k = owed σ.storage k
  others : ∀ k, k ≠ EnglishAuction.leader σ.storage → owed t.storage k = owed σ.storage k
  seller : seller t.storage = EnglishAuction.seller σ.storage
  endTime : endTime t.storage = EnglishAuction.endTime σ.storage
  ended : ended t.storage = EnglishAuction.ended σ.storage
  tx : t.tx = σ.tx
  balance : t.selfBalance = σ.selfBalance
  net : t.net = σ.net
theorem bid_body (σ : State EnglishAuction ([] ++ [])) :
    Ends σ (Prog.runC (call_part% 2 bidCall)) (BidOk σ) (Outbid σ) := by
  simp only [Prog.runC, Stmt.runC]
  refine require (v := decide (σ.tx.timestamp.val ≤ (endTime σ.storage).val)) ?_
    (fun h => decide_eq_true h.1) fun h₁ => ?_
  · show (_ >>= fun v => _ >>= _) = _; rw [eval_read (p := var "auctionEndTime") rfl rfl]; rfl
  refine require (v := decide (σ.tx.msgValue.val > (highest σ.storage).val)) ?_
    (fun h => decide_eq_true h.2.1) fun h₂ => ends_seq ?_ id fun _ _ h => h
  · show (_ >>= fun v => _ >>= _) = _; rw [eval_read (p := var "highestBid") rfl rfl]; rfl
  replace h₁ := of_decide_eq_true h₁; replace h₂ := of_decide_eq_true h₂
  refine ends_ite (c := (highest σ.storage).val ≠ 0) ?_ (fun h0 => ?_) fun h0 => ?_
  · refine Eq.trans (b := .ok (!decide ((highest σ.storage).val = 0))) ?_ (congrArg _ (by simp))
    show (_ >>= fun v => _ >>= _) = _; rw [eval_read (p := var "highestBid") rfl rfl]; rfl
  · refine .declRead (var "highestBidder") (credit (a := highest σ.storage) (eval_read rfl rfl)
      (pending.cell (leader σ.storage)) rfl (fun h => h.2.2 h0) fun v s hv hs => ?_)
    have ok : BidOk σ := ⟨h₁, h₂, fun _ => hv ▸ (word_bounds v).2⟩
    refine .nil ok (.assign (var "highestBidder") fun t ht =>
      .assign (var "highestBid") fun u hu => .nil ok ?_)
    have o (k) : owed u k = owed s k := (kept hu (ne_pending (by decide))).trans
      (kept ht (ne_pending (by decide)))
    exact ⟨saved hu, (kept hu (by decide)).trans (saved ht),
      fun _ => (congrArg _ ((o _).trans (saved hs))).trans hv, (absurd · h0),
      fun k hk => (o k).trans (kept_owed hs hk),
      (kept hu (by decide)).trans ((kept ht (by decide)).trans (kept hs (pending_ne (by decide)))),
      (kept hu (by decide)).trans ((kept ht (by decide)).trans (kept hs (pending_ne (by decide)))),
      (kept_ended hu (by decide)).trans ((kept_ended ht (by decide)).trans
        (kept_ended hs (pending_ne (by decide)))), rfl, rfl, rfl⟩
  · replace h0 := Decidable.not_not.1 h0
    have ok : BidOk σ := ⟨h₁, h₂, absurd h0⟩
    refine .nil ok (.assign (var "highestBidder") fun t ht =>
      .assign (var "highestBid") fun u hu => .nil ok ?_)
    have o (k) : owed u k = owed σ.storage k := (kept hu (ne_pending (by decide))).trans
      (kept ht (ne_pending (by decide)))
    exact ⟨saved hu, (kept hu (by decide)).trans (saved ht), absurd h0, fun _ => o, fun k _ => o k,
      (kept hu (by decide)).trans (kept ht (by decide)),
      (kept hu (by decide)).trans (kept ht (by decide)),
      (kept_ended hu (by decide)).trans (kept_ended ht (by decide)), rfl, rfl, rfl⟩
/-- **`bid` in every state**: it returns exactly when `BidOk`, and otherwise reverts. -/
theorem bid_ends (σ : State EnglishAuction []) :
    Ends σ (fun σ => Prog.run σ bidP) (BidOk σ) (Outbid σ) :=
  .of_steps (.call (args := .nil) (a := ()) (ext := .refl) rfl (ends_mono
    (bid_body (σ.withEnv (Δ := []) ())) Iff.rfl fun _ _ h _ => { h with }))
/-- `find(st, pendingReturns[k])` is a credit. -/
theorem eval_owed {σ : State EnglishAuction Γ} {st : Tm EnglishAuction Γ .st}
    {k : Tm EnglishAuction Γ (.val .uint)} {s : Storage EnglishAuction} {w : Word}
    (hs : st.eval σ = some s) (hk : k.eval σ = some w) :
    (Tm.app2 .find st (.app2 (.at .map) (.app0 (.root "pendingReturns" rfl)) k)).eval σ =
      some (owed s w) := by
  refine eval_word hs ?_
  show Op2.eval _ (.at .map) (some _) (k.eval σ) = _; rw [hk]; rfl
/-- `requires` of `bid`: `BidOk` as a formula (`holds_bidReq`). -/
def bidReq : Fml EnglishAuction [] := cdlIn![]{
  block.timestamp <= auctionEndTime ∧ msg.value > highestBid ∧
    (highestBid != 0 → pendingReturns[highestBidder] + highestBid <=
      115792089237316195423570985008687907853269984665640564039457584007913129639935) }
theorem holds_bidReq (σ : State EnglishAuction []) : holds σ bidReq ↔ BidOk σ := by
  have hh := eval_word (σ := σ) (st := .app0 .storage) (l := .app0 (.root "highestBid" rfl)) rfl rfl
  have hz : _ ↔ (highest σ.storage).val = 0 := (holds_eq_of_eval hh
    (rfl : Tm.eval σ (.app0 (.lit (p := .uint) ⟨0, rfl⟩)) = _)).trans Subtype.ext_iff
  have fits := SwcWallet.holds_fits (h₁ := rfl) (h₂ := rfl) (h₃ := rfl) (l := true)
    (d := .app0 (.lit ⟨0, rfl⟩)) rfl hh (eval_owed (st := .app0 .storage) rfl
      (eval_word (st := .app0 .storage) (l := .app0 (.root "highestBidder" rfl)) rfl rfl))
    (c := .app0 (.lit ⟨115792089237316195423570985008687907853269984665640564039457584007913129639935, rfl⟩))
    rfl rfl (by decide +kernel)
  rw [(by decide +kernel : (2 : Int) ^ 256 = Semantics.uintBound)] at fits
  have pos (h : (highest σ.storage).val ≠ 0) : 0 < (highest σ.storage).val :=
    Int.lt_iff_le_and_ne.2 ⟨(word_bounds _).1, h.symm⟩
  refine and_congr ?_ (and_congr ?_ ⟨fun h hn => (fits.1 ⟨?_, h (mt hz.1 hn)⟩).2,
    fun h hn => (fits.2 ⟨pos (mt hz.2 hn), h (mt hz.2 hn)⟩).2⟩)
  · refine holds_cmp ?_
    rw [Tm.eval_app2, eval_word (s := σ.storage) (p := var "auctionEndTime") rfl rfl]; rfl
  · exact holds_cmp (by rw [Tm.eval_app2, hh]; rfl)
  · exact (holds_cmp (by rw [Tm.eval_app2, hh]; rfl)).2 (pos hn)
/-- **`bid` as a total specification**: the new bid, and the old one added to its bidder's credit.
Frame: every other credit (every one, with no old bid) and every other state variable. -/
theorem bid_total :
    TotalSpec (CallRet.none (Γ := Γ)) (call_part% 2 bidCall) bidReq
      cdlIn![old, oldNet]{
        find(storage, highestBid) = msg.value ∧ find(storage, highestBidder) = msg.sender ∧
          (¬ find(old, highestBid) = 0 →
            find(storage, pendingReturns[find(old, highestBidder)]) =
              find(old, pendingReturns[find(old, highestBidder)]) + find(old, highestBid)) }
      cdlIn![old, oldNet]{
        (find(old, highestBid) = 0 →
            ∀ uint k; find(storage, pendingReturns[k]) = find(old, pendingReturns[k])) ∧
          (∀ uint k; (¬ k = find(old, highestBidder) →
            find(storage, pendingReturns[k]) = find(old, pendingReturns[k]))) ∧
          find(storage, beneficiary) = find(old, beneficiary) ∧
          find(storage, auctionEndTime) = find(old, auctionEndTime) ∧
          find(storage, ended) = find(old, ended) } := by
  refine total_of_ends fun σ => ends_mono (bid_body σ).of_steps (holds_bidReq σ) fun o _ h => ?_
  show holds (o.withOlds [] σ.net σ.storage) _
  have zero {x : Word} : x = ⟨0, rfl⟩ ↔ x.val = 0 := Subtype.ext_iff
  refine ⟨⟨?_, ?_, fun h0 => ?_⟩, fun h0 k => ?_, fun k hk => ?_, ?_, ?_, ?_⟩
  · exact (holds_eq_of_eval (eval_word rfl rfl) rfl).2 (h.highest.trans (congrArg _ h.tx.symm))
  · exact (holds_eq_of_eval (eval_word rfl rfl) rfl).2 (h.leader.trans (congrArg _ h.tx.symm))
  · have hr := h.refund fun e => h0 ((holds_eq_of_eval (eval_word rfl rfl) rfl).2 (zero.2 e))
    refine (holds_eq_of_eval (eval_owed rfl (eval_word rfl rfl)) ?_).2 rfl
    rw [Tm.eval_app2, eval_owed rfl (eval_word rfl rfl), eval_word rfl rfl]
    show PrimTy.uint.ofInt? _ = _
    exact (congrArg _ hr.symm).trans (dif_pos (owed o.storage _).property)
  · exact (holds_eq_of_eval (eval_owed rfl rfl) (eval_owed rfl rfl)).2 
      (h.first (zero.1 ((holds_eq_of_eval (eval_word rfl rfl) rfl).1 h0)) k)
  · exact (holds_eq_of_eval (eval_owed rfl rfl) (eval_owed rfl rfl)).2 (h.others k fun e =>
      hk ((holds_eq_of_eval rfl (eval_word rfl rfl)).2 e))
  · exact (holds_eq_of_eval (eval_word rfl rfl) (eval_word rfl rfl)).2 h.seller
  · exact (holds_eq_of_eval (eval_word rfl rfl) (eval_word rfl rfl)).2 h.endTime
  · exact (holds_eq_of_eval rfl rfl).2 h.ended

/-! ## `withdraw` -/
/-- `bool r = withdraw();`. -/
abbrev withdrawP : Prog EnglishAuction [] [.val .bool] := sol{ bool r = withdraw(); }
def withdrawCall : Fml EnglishAuction [] := dl!{ [ bool r = withdraw(); ] true }
/-- What `withdraw` does to the credits when it returns `r`. The payment itself is not stated. -/
structure Withdrew (σ : State EnglishAuction []) (r : Bool) (t : Storage EnglishAuction) :
    Prop where
  result : r = true ↔ (owed σ.storage σ.tx.msgSender).val = 0 ∨
    σ.canPay σ.tx.msgSender (owed σ.storage σ.tx.msgSender) = true
  cleared : r = true → (owed t σ.tx.msgSender).val = 0
  others : ∀ k, k ≠ σ.tx.msgSender → owed t k = owed σ.storage k
  refused : r = false → ∀ k, owed t k = owed σ.storage k
theorem withdraw_body (σ : State EnglishAuction []) (r : Bool) :
    Ends ((σ.push (t := .val .bool) r).withEnv (Δ := [.val .bool]) (false, ()))
      (Prog.runC (call_part% 2 withdrawCall)) True fun t => Withdrew σ t.env.2.1 t.storage := by
  simp only [Prog.runC, Stmt.runC]
  refine .declRead (pending.cell σ.tx.msgSender) (ends_seq ?_ id fun _ _ h => h)
  have h0 := (word_bounds (owed σ.storage σ.tx.msgSender)).1
  refine ends_ite (c := (owed σ.storage σ.tx.msgSender).val > 0) rfl (fun h => ?_) fun h => ?_
  · refine .assign (pending.cell σ.tx.msgSender) fun t ht => .seq rfl (.seq rfl
      (ends_seq ?_ id fun _ _ h => h))
    refine ends_ite (c := σ.canPay σ.tx.msgSender (owed σ.storage σ.tx.msgSender) = false)
      (Eq.trans rfl (congrArg _ (show (!σ.canPay σ.tx.msgSender (owed σ.storage σ.tx.msgSender)) = _
        by simp))) (fun hp => ?_) fun hp => ?_
    · refine .assign (pending.cell σ.tx.msgSender) fun u hu => .seq rfl (.nil trivial (.nil trivial
        (.nil trivial ⟨⟨nofun, fun h' => ?_⟩, nofun, fun k _ => ?_, fun _ k => ?_⟩)))
      · exact h'.elim (by omega) fun h' => nomatch hp.symm.trans h'
      all_goals
        by_cases hk : k = σ.tx.msgSender
        · subst hk; exact saved hu
        · exact (kept_owed hu hk).trans (kept_owed ht hk)
    · replace hp := Bool.not_eq_false _ ▸ hp
      exact .seq rfl (.nil trivial (.nil trivial (.nil trivial ⟨⟨fun _ => .inr hp, fun _ => rfl⟩,
        fun _ => congrArg _ (saved ht), fun k hk => kept_owed ht hk, nofun⟩)))
  · replace h : (owed σ.storage σ.tx.msgSender).val = 0 := by omega
    exact .seq rfl (.nil trivial (.nil trivial ⟨⟨fun _ => .inl h, fun _ => rfl⟩, fun _ => h,
      fun _ _ => rfl, nofun⟩))
/-- **`withdraw` returns from every state**, `true` with the sender's credit cleared, or `false`
with every credit kept (`Withdrew`). -/
theorem withdraw_returns (σ : State EnglishAuction []) :
    ∃ o, Prog.run σ withdrawP = .ok o ∧ Withdrew σ o.st.env.1 o.st.storage := by
  have h := withdraw_body σ false; obtain ⟨o, ho⟩ := h.iff.2 trivial
  have e : Ends σ (Prog.runC withdrawP) True fun t => Withdrew σ t.env.1 t.storage :=
    .seq (o := ⟨σ.push (t := .val .bool) false, List.prefix_refl _⟩) rfl
      (.seq (Runs.call_ok rfl ho) (.nil trivial (h.ok ho).2))
  obtain ⟨o', ho'⟩ := e.of_steps.iff.2 trivial
  exact ⟨o', ho', (e.of_steps.ok ho').2⟩
/-- **`withdraw` as a total specification**, with `requires true`. Frame: the credits of all others
and every other state variable. -/
theorem withdraw_total :
    TotalSpec (call_part% 1 withdrawCall) (call_part% 2 withdrawCall) .tt
      cdlIn![old, oldNet, bool r]{
        (r = true → find(storage, pendingReturns[msg.sender]) = 0) ∧
          (r = false →
            find(storage, pendingReturns[msg.sender]) = find(old, pendingReturns[msg.sender])) }
      cdlIn![old, oldNet, bool r]{
        (∀ uint k; (¬ k = msg.sender →
            find(storage, pendingReturns[k]) = find(old, pendingReturns[k]))) ∧
          find(storage, highestBid) = find(old, highestBid) ∧
          find(storage, highestBidder) = find(old, highestBidder) ∧
          find(storage, beneficiary) = find(old, beneficiary) ∧
          find(storage, auctionEndTime) = find(old, auctionEndTime) ∧
          find(storage, ended) = find(old, ended) } :=
  ⟨FunContract.ofValid' (args := call_part% 0 withdrawCall) (by sol_auto),
    fun _ hn => absurd trivial hn⟩

/-! ## `auctionEnd` -/
/-- `auctionEnd();`. -/ abbrev endP : Prog EnglishAuction [] [] := sol{ auctionEnd(); }
def endCall : Fml EnglishAuction [] := dl!{ [ auctionEnd(); ] true }
/-- When `auctionEnd` returns: the last two clauses are the model's funding condition
(`State.canPay`), the Ether and the beneficiary's acceptance. -/
def EndOk (σ : State EnglishAuction Γ) : Prop :=
  (endTime σ.storage).val ≤ σ.tx.timestamp.val ∧ ended σ.storage = false ∧
    (highest σ.storage).val ≤ σ.selfBalance.val ∧
    RecipientAccepts σ (seller σ.storage) (highest σ.storage)
/-- What `auctionEnd` leaves: `ended`, the payment of `highestBid` booked (`State.pay`), and every
other state variable as it was. -/
structure Closed {Δ : Ctx} (σ : State EnglishAuction Γ) (t : State EnglishAuction Δ) : Prop where
  ended : ended t.storage = true
  balance : t.selfBalance = (σ.pay (seller σ.storage) (highest σ.storage).val).selfBalance
  net : t.net = (σ.pay (seller σ.storage) (highest σ.storage).val).net
  words : ∀ n h, word t.storage (var n h) = word σ.storage (var n h)
  credits : ∀ k, owed t.storage k = owed σ.storage k
  tx : t.tx = σ.tx
theorem end_body (σ : State EnglishAuction ([] ++ [])) :
    Ends σ (Prog.runC (call_part% 2 endCall)) (EndOk σ) (Closed σ) := by
  simp only [Prog.runC, Stmt.runC]
  refine require (v := decide (σ.tx.timestamp.val ≥ (endTime σ.storage).val)) ?_
    (fun h => decide_eq_true h.1) fun h₁ => ?_
  · show (_ >>= fun v => _ >>= _) = _; rw [eval_read (p := var "auctionEndTime") rfl rfl]; rfl
  refine require (v := !ended σ.storage) rfl (fun h => by rw [h.2.1]; rfl) fun h₂ => ?_
  replace h₁ := of_decide_eq_true h₁; replace h₂ : ended σ.storage = false := by simpa using h₂
  obtain ⟨t, ht⟩ := Storage.save_of_find (st := σ.storage) (r := .ofRoot "ended" rfl)
    (x := σ.storage.get rfl) rfl (.prim (p := .bool) true)
  refine .seq (o := ⟨σ.withStorage t, List.prefix_refl _⟩) ?_ (transfer
    (x := seller σ.storage) (a := highest σ.storage)
    ((eval_read (p := var "beneficiary") rfl rfl).trans (congrArg _ (kept ht (by decide))))
    ((eval_read (p := var "highestBid") rfl rfl).trans (congrArg _ (kept ht (by decide))))
    ?_ ?_)
  · exact assign_bool rfl ht
  · exact (and_iff_right h₁).trans ((and_iff_right h₂).trans (canPay_iff σ _ _).symm)
  · refine ⟨congrArg SVal.view (Option.some.inj (Storage.find_save_same ht :)), rfl, rfl,
      fun n h => kept ht fun e => ?_, fun k => kept ht (ne_pending (by decide)), rfl⟩
    cases (e : "ended" = n); exact absurd h (by decide)
/-- **`auctionEnd` in every state**: it returns exactly when `EndOk`, and otherwise reverts. -/
theorem auctionEnd_ends (σ : State EnglishAuction []) :
    Ends σ (fun σ => Prog.run σ endP) (EndOk σ) (Closed σ) :=
  .of_steps (.call (args := .nil) (a := ()) (ext := .refl) rfl (ends_mono
    (end_body (σ.withEnv (Δ := []) ())) Iff.rfl fun _ _ h _ => { h with }))
/-- `requires` of `auctionEnd`: `EndOk` as a formula; the payment itself succeeds. -/
def endReq : Fml EnglishAuction [] := cdlIn![]{
  block.timestamp >= auctionEndTime ∧ ended = false ∧
    ⟨ beneficiary.transfer(highestBid); ⟩ true }
theorem holds_endReq (σ : State EnglishAuction []) : holds σ endReq ↔ EndOk σ := by
  refine and_congr ?_ (and_congr ?_ (Iff.trans ?_ (canPay_iff σ _ _)))
  · refine holds_cmp ?_
    rw [Tm.eval_app2, eval_word (s := σ.storage) (p := var "auctionEndTime") rfl rfl]; rfl
  · exact holds_eq_of_eval (p := .bool) (x := ended σ.storage) (y := (false : Bool)) rfl rfl
  · have h : Ends σ (Prog.runC (.cons (.transfer (.read (.root "beneficiary" rfl))
        (.read (.root "highestBid" rfl))) .nil)) _ fun _ => True :=
      transfer (eval_read (p := var "beneficiary") rfl rfl)
        (eval_read (p := var "highestBid") rfl rfl) Iff.rfl trivial
    exact holds_returns h.of_steps
/-- **`auctionEnd` as a total specification**: `ended`, and `highestBid` paid to the beneficiary,
unless that is the contract. Frame: the other ledger entries, credits and state variables. -/
theorem auctionEnd_total :
    TotalSpec (CallRet.none (Γ := Γ)) (call_part% 2 endCall) endReq
      cdlIn![old, oldNet]{
        find(storage, ended) = true ∧ (¬ find(old, beneficiary) = this →
          net(find(old, beneficiary)) =
            net(oldNet, find(old, beneficiary)) - find(old, highestBid)) }
      cdlIn![old, oldNet]{
        (∀ uint a; (¬ a = find(old, beneficiary) → net(a) = net(oldNet, a))) ∧
          (find(old, beneficiary) = this → net(this) = net(oldNet, this)) ∧
          (∀ uint k; find(storage, pendingReturns[k]) = find(old, pendingReturns[k])) ∧
          find(storage, highestBid) = find(old, highestBid) ∧
          find(storage, highestBidder) = find(old, highestBidder) ∧
          find(storage, beneficiary) = find(old, beneficiary) ∧
          find(storage, auctionEndTime) = find(old, auctionEndTime) } := by
  refine total_of_ends fun σ => ends_mono (end_body σ).of_steps (holds_endReq σ) fun o _ h => ?_
  show holds (o.withOlds [] σ.net σ.storage) _
  have obs (n hn) : σ.storage.obs.word (.ref (var n hn)) = word σ.storage (var n hn) :=
    Option.some.inj (Tm.denote_eval σ (.app2 .find (.app0 .storage) (.app0 (.root n hn))) _
      (eval_word rfl rfl))
  have self : holds (o.withOlds [] σ.net σ.storage)
      cdlIn![old, oldNet]{ find(old, beneficiary) = this } ↔
      seller σ.storage = σ.tx.selfAddress :=
    (holds_eq_of_eval (eval_word rfl rfl) rfl).trans (by rw [← h.tx]; exact Iff.rfl)
  have net (a : Word) : Decide.ledgerAt o.net a = if seller σ.storage = σ.tx.selfAddress then
      Decide.ledgerAt σ.net a else if a = seller σ.storage then
        Decide.ledgerAt σ.net a - (highest σ.storage).val else Decide.ledgerAt σ.net a := by
    rw [h.net]; unfold State.pay; simp only [← Subtype.ext_iff]; split
    · rfl
    · refine (Decide.lookupBy_setBy_getD ..).trans ?_; split <;> first | rfl | (subst a; rfl)
  refine ⟨⟨(holds_eq_of_eval rfl rfl).2 h.ended, fun hs => ?_⟩, fun a ha => ?_, fun hs => ?_,
    fun k => (holds_eq_of_eval (eval_owed rfl rfl) (eval_owed rfl rfl)).2 (h.credits k),
    ?_, ?_, ?_, ?_⟩
  · show some (decide (Decide.ledgerAt o.net (σ.storage.obs.word (.ref (var "beneficiary"))) =
      Decide.ledgerAt σ.net (σ.storage.obs.word (.ref (var "beneficiary"))) -
        (σ.storage.obs.word (.ref (var "highestBid"))).val)) = some true
    rw [obs, obs, net, if_neg (mt self.2 hs), if_pos rfl, decide_eq_true rfl]
  · have ha : ¬ a = seller σ.storage := fun e => ha ((holds_eq_of_eval rfl (eval_word rfl rfl)).2 e)
    show some (decide (Decide.ledgerAt o.net a = Decide.ledgerAt σ.net a)) = some true
    rw [net, if_neg ha, ite_self, decide_eq_true rfl]
  · show some (decide (Decide.ledgerAt o.net _ = Decide.ledgerAt σ.net _)) = some true
    rw [net, if_pos (self.1 hs), decide_eq_true rfl]
  all_goals exact (holds_eq_of_eval (eval_word rfl rfl) (eval_word rfl rfl)).2 (h.words _ _)
/-- **A second `auctionEnd` reverts**: after one that returned, from any state with the storage it
left, whatever the sender, time and balance. -/
theorem auctionEnd_once {σ τ : State EnglishAuction []} {o} (first : Prog.run σ endP = .ok o)
    (later : τ.storage = o.st.storage) : Prog.run τ endP = .error .revert :=
  (auctionEnd_ends τ).reverts fun h => nomatch
    (later ▸ h.2.1 : ended o.st.storage = false).symm.trans ((auctionEnd_ends σ).ok first).2.ended

/-! ## Control: the time checks overlap at `auctionEndTime` -/
/-- **At exactly `auctionEndTime` neither time check excludes a call**: what is left of the two
return conditions does not mention the time. -/
theorem overlap {σ : State EnglishAuction []} (now : σ.tx.timestamp = endTime σ.storage) :
    ((∃ o, Prog.run σ bidP = .ok o) ↔ (highest σ.storage).val < σ.tx.msgValue.val ∧
      ((highest σ.storage).val ≠ 0 →
        (owed σ.storage (leader σ.storage)).val + (highest σ.storage).val < Semantics.uintBound)) ∧
    ((∃ o, Prog.run σ endP = .ok o) ↔ ended σ.storage = false ∧
      (highest σ.storage).val ≤ σ.selfBalance.val ∧
      RecipientAccepts σ (seller σ.storage) (highest σ.storage)) :=
  ⟨(bid_ends σ).iff.trans (and_iff_right (Int.le_of_eq (congrArg _ now))),
    (auctionEnd_ends σ).iff.trans (and_iff_right (Int.le_of_eq (congrArg _ now.symm)))⟩
/-- `sender` calls with `value` at time 5, the end time. Account 2 leads with 1, the beneficiary 1
is owed `credit`, and the contract holds 3. -/
def atEnd (sender value credit : Word) : State EnglishAuction [] :=
  { storage := .cons (.prim ⟨1, rfl⟩) (.cons (.prim ⟨5, rfl⟩) (.cons (.prim ⟨2, rfl⟩)
      (.cons (.prim ⟨1, rfl⟩) (.cons (.map (.cons ⟨1, rfl⟩ (.prim credit) .nil) (.prim ⟨0, rfl⟩))
        (.cons (.prim (p := .bool) false) .nil)))))
    H := [], heap := Heap.empty, env := (), selfBalance := ⟨3, rfl⟩
    tx := { msgSender := sender, msgValue := value, timestamp := ⟨5, rfl⟩ } }
/-- **Both return at `auctionEndTime`**, from one state. -/
theorem both_return : let σ := atEnd ⟨3, rfl⟩ ⟨2, rfl⟩ ⟨0, rfl⟩
    σ.tx.timestamp = endTime σ.storage ∧ (∃ o, Prog.run σ bidP = .ok o) ∧
      ∃ o, Prog.run σ endP = .ok o :=
  ⟨rfl, (overlap rfl).1.2 ⟨by decide +kernel, fun _ => by decide +kernel⟩,
    (overlap rfl).2.2 ⟨rfl, by decide +kernel, rfl⟩⟩
/-- **A bid after the end**: after a returning `auctionEnd` (which paid `highestBid`, `Closed`), a
higher bid no later than `auctionEndTime` returns if the refund credit fits; `ended` stays. -/
theorem bid_after_end {σ τ : State EnglishAuction []} {o} (first : Prog.run σ endP = .ok o)
    (later : τ.storage = o.st.storage) (now : τ.tx.timestamp.val ≤ (endTime σ.storage).val)
    (higher : (highest σ.storage).val < τ.tx.msgValue.val)
    (fits : (owed σ.storage (leader σ.storage)).val + (highest σ.storage).val <
      Semantics.uintBound) :
    ∃ o', Prog.run τ bidP = .ok o' ∧ ended o'.st.storage = true := by
  have c := ((auctionEnd_ends σ).ok first).2
  have ok : BidOk τ := by
    unfold BidOk endTime highest leader; rw [later, c.words, c.words, c.words, c.credits]
    exact ⟨now, higher, fun _ => fits⟩
  obtain ⟨o', h⟩ := (bid_ends τ).iff.2 ok
  exact ⟨o', h, ((bid_ends τ).ok h).2.ended.trans (later ▸ c.ended)⟩
/-- **Both results of `withdraw` happen**: the beneficiary is owed 3 and the contract holds 3, so
it is paid; owed 4, it is not. -/
theorem withdraw_unpaid : (∃ o, Prog.run (atEnd ⟨1, rfl⟩ ⟨0, rfl⟩ ⟨3, rfl⟩) withdrawP = .ok o ∧
      o.st.env.1 = true) ∧
    ∃ o, Prog.run (atEnd ⟨1, rfl⟩ ⟨0, rfl⟩ ⟨4, rfl⟩) withdrawP = .ok o ∧ o.st.env.1 = false := by
  obtain ⟨o, h, w⟩ := withdraw_returns (atEnd ⟨1, rfl⟩ ⟨0, rfl⟩ ⟨3, rfl⟩)
  obtain ⟨o', h', w'⟩ := withdraw_returns (atEnd ⟨1, rfl⟩ ⟨0, rfl⟩ ⟨4, rfl⟩)
  exact ⟨⟨o, h, w.result.2 (.inr (by decide +kernel))⟩,
    o', h', Bool.eq_false_iff.2 fun hr => absurd (w'.result.1 hr) (by decide +kernel)⟩
/-- Uses every theorem it names, so that one pin covers their axioms. -/
theorem pinned : True := by
  have := @bid_total; have := @bid_ends; have := @withdraw_total; have := @withdraw_returns
  have := @auctionEnd_total; have := @auctionEnd_ends; have := @auctionEnd_once; have := @overlap
  have := both_return; have := @bid_after_end; have := withdraw_unpaid; trivial
/-- info: 'Solidity.Examples.TotalSpecs.EnglishAuction.pinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pinned
end Solidity.Examples.TotalSpecs.EnglishAuction

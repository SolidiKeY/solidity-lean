import Solidity.Examples.Benchmark.Governance.EnglishAuction
import Solidity.Examples.SumInvariants.RefundEscrow
import Solidity.Examples.SumInvariants.WrappedEther
import Solidity.Examples.TotalSpecs.Support

/-!
# English auction: when `bid`, `withdraw` and `auctionEnd` return

HEADER
-/

namespace Solidity.MappingSum
/-- A plain value written where a value is stored. -/
theorem assign_ok {C : Contract} {Γ : Ctx} {σ : State C Γ} {p : PrimTy} {l : Loc C Γ (.prim p)}
    {e : Simple C Γ p} {r : SRef C (.prim p)} {t : Storage C} (hl : l.resolveT σ = .ok r)
    (ht : σ.storage.save r (.prim (e.evalT σ)) = some t) :
    TRun.assign l (.val (.simple e)) σ = .ok ⟨σ.withStorage t, List.prefix_refl _⟩ := by
  have h₁ : (Src.val (.simple e) : Src C Γ (.prim p)).valueT σ = .ok (.prim (e.evalT σ)) := by
    simp only [Src.valueT, Val.evalT]; rfl
  have h₂ : σ.storage.write r (.prim (e.evalT σ)) = some t := ht
  unfold TRun.assign; rw [h₁, ok_bind, hl, ok_bind, h₂]; rfl
/-- A sum below `2^256` is a `uint`. -/
theorem sum_fits {x v : Word} (h : x.val + v.val < Semantics.uintBound) :
    ∃ n : Word, PrimTy.uint.ofInt? (x.val + v.val) = some n ∧ n.val = x.val + v.val :=
  have hr := decide_eq_true (And.intro (Int.add_nonneg (word_bounds x).1 (word_bounds v).1) h)
  ⟨⟨_, hr⟩, dif_pos hr, rfl⟩
/-- Any other is none. -/
theorem sum_unfit {x v : Word} (h : ¬ x.val + v.val < Semantics.uintBound) :
    PrimTy.uint.ofInt? (x.val + v.val) = none := dif_neg fun hr => h (of_decide_eq_true hr).2
/-- Checked `m[k] += e` reads, adds and saves. -/
theorem creditMap_run {C : Contract} {Γ : Ctx} {σ : State C Γ} {name : Name}
    {hm : C.rootType name = some MapTy} {k : Simple C Γ .uint} {e : Val C Γ .uint} {v : Word}
    (he : e.evalT σ = .ok v) :
    TRun.opAssign .add (.index .map (.loc (.root name hm)) k) e σ =
      (TRes.ofOpt (PrimTy.uint.ofInt? (((MapSlot.mk name hm).entry σ.storage (k.evalT σ)).val + v.val)) >>=
        fun n => TRes.ofOpt (σ.storage.save ((MapSlot.mk name hm).cell (k.evalT σ)) (.prim n)) >>= fun t =>
          pure ⟨σ.withStorage t, List.prefix_refl _⟩) := by
  unfold TRun.opAssign; rw [he]
  show (TRes.ofOpt (σ.storage.find ((MapSlot.mk name hm).cell (k.evalT σ))) >>= _) = _
  rw [MapSlot.find_entry]; rfl
end Solidity.MappingSum
namespace Solidity.MappingSum.Ends
attribute [local semireducible] Path.append Path.index
variable {C : Contract} {Γ Δ Ξ : Ctx} {σ : State C Γ} {step : TStep C Γ Ξ} {next : TStep C Ξ Δ} {b : Bool}
/-- A step, then a rest that always returns. -/
theorem andThen (hs : Ends σ step b) (h : ∀ τ : State C Ξ, Ends τ next true) :
    Ends σ (TRun.seq step next) b := by
  cases hr : step σ with
  | ok o => unfold Ends at hs; rw [hr] at hs; exact hs ▸ seq hr (h o.st)
  | error e => unfold Ends TRun.seq at *; rw [hr] at hs ⊢; exact hs
/-- The branch taken decides. -/
theorem ite {c : Val C Γ .bool} {v : Bool} {h₁ : Ext Γ Δ} {h₂ : Ext Γ Ξ} {thn : TStep C Γ Δ}
    {els : TStep C Γ Ξ} (hc : c.evalT σ = .ok v)
    (h : if v then Ends σ thn b else Ends σ els b) : Ends σ (TRun.ite c h₁ thn h₂ els) b := by
  unfold Ends TRun.ite at *; rw [hc, ok_bind]
  cases v <;> dsimp only [boolT, if_true, Bool.false_eq_true, if_false] at h ⊢ <;> revert h
  · cases els σ <;> exact id
  · cases thn σ <;> exact id
/-- A plain value written to a state variable: always possible. -/
theorem assignRoot {p : PrimTy} {name : Name} {hp : C.rootType name = some (.prim p)}
    {e : Simple C Γ p} : Ends σ (TRun.assign (.root name hp) (.val (.simple e))) true := by
  obtain ⟨t, ht⟩ := Storage.save_of_find (st := σ.storage) (r := .ofRoot name hp)
    (x := σ.storage.get hp) rfl (.prim (e.evalT σ))
  unfold Ends; rw [assign_ok rfl ht]
/-- Checked `m[k] += e`: possible exactly when the sum fits. -/
theorem creditMap {name : Name} {hm : C.rootType name = some MapTy} {k : Simple C Γ .uint}
    {e : Val C Γ .uint} {v : Word} (he : e.evalT σ = .ok v) :
    Ends σ (TRun.opAssign .add (.index .map (.loc (.root name hm)) k) e)
      (decide (((MapSlot.mk name hm).entry σ.storage (k.evalT σ)).val + v.val < Semantics.uintBound)) := by
  unfold Ends; rw [creditMap_run he]
  by_cases h : ((MapSlot.mk name hm).entry σ.storage (k.evalT σ)).val + v.val < Semantics.uintBound
  · obtain ⟨n, hn, _⟩ := sum_fits h
    obtain ⟨t, ht⟩ := Storage.save_of_find (MapSlot.find_entry ⟨name, hm⟩ σ.storage (k.evalT σ)) (.prim n)
    rw [hn]; simp only [TRes.ofOpt, ok_bind, ht]; exact decide_eq_true h
  · rw [sum_unfit h]; exact ⟨decide_eq_false h, rfl⟩
end Solidity.MappingSum.Ends

namespace Solidity.MappingSum
variable {C : Contract} {Γ Δ Ξ : Ctx} {σ : State C Γ} {step : TStep C Γ Ξ} {next : TStep C Ξ Δ}
/-- `step` returns, in a state where `Q` holds. -/
def Returns (σ : State C Γ) (step : TStep C Γ Δ) (Q : State C Δ → Prop) : Prop :=
  ∃ o, step σ = .ok o ∧ Q o.st
namespace Returns
theorem seq {Q : State C Δ → Prop} (h : Returns σ step fun t => Returns t next Q) :
    Returns σ (TRun.seq step next) Q := by
  obtain ⟨o, ho, o', ho', hq⟩ := h
  exact ⟨_, Runs.seq_ok ho ho', hq⟩
theorem last {Q : State C Ξ → Prop} (h : Returns σ step Q) :
    Returns σ (TRun.seq step TRun.nil) Q :=
  seq (h.imp fun _ h => ⟨h.1, _, rfl, h.2⟩)
theorem ite {Q : State C Γ → Prop} {c : Val C Γ .bool} {v : Bool} {h₁ : Ext Γ Δ} {h₂ : Ext Γ Ξ}
    {thn : TStep C Γ Δ} {els : TStep C Γ Ξ} (hc : c.evalT σ = .ok v)
    (h : if v then Returns σ thn (fun t => Q (t.drop h₁)) else Returns σ els fun t => Q (t.drop h₂)) :
    Returns σ (TRun.ite c h₁ thn h₂ els) Q := by
  unfold Returns TRun.ite; rw [hc, ok_bind]
  cases v <;> obtain ⟨o, ho, hq⟩ := h
  · exact ⟨_, congrArg (Except.map _) ho, hq⟩
  · exact ⟨_, congrArg (Except.map _) ho, hq⟩
theorem saved {T : PrimTy} {l : Loc C Γ (.prim T)} {e : Simple C Γ T} {r : SRef C (.prim T)}
    {x : SVal (.prim T)} {Q : State C Γ → Prop} (hl : l.resolveT σ = .ok r)
    (hf : σ.storage.find r = some x)
    (h : ∀ t, σ.storage.save r (.prim (e.evalT σ)) = some t → Q (σ.withStorage t)) :
    Returns σ (TRun.assign l (.val (.simple e))) Q := by
  obtain ⟨t, ht⟩ := Storage.save_of_find hf (.prim (e.evalT σ))
  exact ⟨_, assign_ok hl ht, h t ht⟩
theorem require {Q : State C Γ → Prop} {c : Val C Γ .bool} (hc : c.evalT σ = .ok true) (h : Q σ) :
    Returns σ (TRun.require c) Q :=
  ⟨⟨σ, List.prefix_refl _⟩, by unfold TRun.require; rw [hc]; rfl, h⟩
theorem creditMap {Q : State C Γ → Prop} {name : Name} {hm : C.rootType name = some MapTy}
    {k : Simple C Γ .uint} {e : Val C Γ .uint} {v : Word} (he : e.evalT σ = .ok v)
    (fits : ((MapSlot.mk name hm).entry σ.storage (k.evalT σ)).val + v.val < Semantics.uintBound)
    (h : ∀ (n : Word) t, n.val = ((MapSlot.mk name hm).entry σ.storage (k.evalT σ)).val + v.val →
      σ.storage.save ((MapSlot.mk name hm).cell (k.evalT σ)) (.prim n) = some t → Q (σ.withStorage t)) :
    Returns σ (TRun.opAssign .add (.index .map (.loc (.root name hm)) k) e) Q := by
  obtain ⟨n, hn, hv⟩ := sum_fits fits
  obtain ⟨t, ht⟩ := Storage.save_of_find (MapSlot.find_entry ⟨name, hm⟩ σ.storage (k.evalT σ)) (.prim n)
  refine ⟨⟨σ.withStorage t, List.prefix_refl _⟩, ?_, h n t hv ht⟩
  rw [creditMap_run he, hn]; simp only [TRes.ofOpt, ok_bind, ht]; rfl
end Returns
end Solidity.MappingSum


namespace Solidity.Examples.TotalSpecs.EnglishAuction
open Solidity.Examples.Benchmark.Governance.EnglishAuction MappingSum
attribute [local semireducible] Path.append Path.index
local instance : InContract := ⟨EnglishAuction⟩
open scoped Scoped

/-! ## The state variables -/
/-- A state variable's value. -/
def stored (s : Storage EnglishAuction) (name : Name) {p : PrimTy}
    (hp : EnglishAuction.rootType name = some (.prim p)) : p.Denote := (s.get hp).view
theorem evalStored {Γ : Ctx} {σ : State EnglishAuction Γ} {name : Name} {p : PrimTy}
    {hp : EnglishAuction.rootType name = some (.prim p)} :
    (Val.read (.root name hp) : Val _ Γ p).evalT σ = .ok (stored σ.storage name hp) := rfl
/-- `pendingReturns`. -/
abbrev pending : MapSlot EnglishAuction := ⟨"pendingReturns", rfl⟩
theorem diverge {U W : Ty} {r : SRef EnglishAuction U} {q : SRef EnglishAuction W}
    (ne : r.root ≠ q.root) : Theory.diverges r.labels q.labels = true := by
  rw [SRef.labels_eq, SRef.labels_eq, Theory.diverges, if_neg]
  simp only [Semantics.Selector.root.injEq]; exact ne
theorem stored_save {U : Ty} {s t : Storage EnglishAuction} {r : SRef EnglishAuction U} {v : SVal U}
    (h : s.save r v = some t) {name : Name} {p : PrimTy} {hp : EnglishAuction.rootType name = some (.prim p)}
    (ne : r.root ≠ name) : stored t name hp = stored s name hp :=
  congrArg SVal.view (Option.some.inj
    (Storage.find_save_frame (q := .ofRoot name hp) (diverge ne) h :))
theorem credit_other {U : Ty} {s t : Storage EnglishAuction} {r : SRef EnglishAuction U} {v : SVal U}
    (h : s.save r v = some t) (ne : r.root ≠ "pendingReturns") (k : Word) : pending.entry t k = pending.entry s k :=
  Subtype.ext (read_frame (diverge (q := pending.cell k) ne) h)
abbrev endTime (s : Storage EnglishAuction) : Word := stored s "auctionEndTime" rfl
abbrev high (s : Storage EnglishAuction) : Word := stored s "highestBid" rfl
abbrev bidder (s : Storage EnglishAuction) : Word := stored s "highestBidder" rfl
abbrev beneficiary (s : Storage EnglishAuction) : Word := stored s "beneficiary" rfl
abbrev isEnded (s : Storage EnglishAuction) : Bool := stored s "ended" rfl
abbrev credit (s : Storage EnglishAuction) (k : Word) : Word :=
  pending.entry s k

theorem credit_save {s t : Storage EnglishAuction} {k v : Word}
    (h : s.save ((MapSlot.mk "pendingReturns" rfl).cell k) (.prim v) = some t) (j : Word) :
    credit t j = if j = k then v else credit s j := by
  apply Subtype.ext
  split
  · subst j; exact read_save h
  · refine read_frame ?_ h
    rename_i ne; unfold SRef.labels
    show Theory.diverges [.root _, .key ⟨.uint, k⟩] [.root _, .key ⟨.uint, j⟩] = true
    simp [Theory.diverges, Ne.symm ne]


/-! ## `bid` -/
abbrev bidP : Prog EnglishAuction [] [] := sol{ bid(); }
def bidCall : Fml EnglishAuction [] := dl!{ [ bid(); ] true }
theorem bid_ends (σ : State EnglishAuction []) :
    Ends (Γ := [] ++ []) σ (Prog.runC (call_part% 2 bidCall))
      (decide (σ.tx.timestamp.val ≤ (endTime σ.storage).val) &&
        (decide (σ.tx.msgValue.val > (high σ.storage).val) &&
          (decide ((high σ.storage).val = 0) || decide ((credit σ.storage (bidder σ.storage)).val +
            (high σ.storage).val < Semantics.uintBound)))) := by
  refine Ends.require rfl (Ends.require rfl (Ends.andThen (Ends.ite (v := !decide ((high σ.storage).val = 0)) rfl ?_) fun τ =>
    Ends.andThen Ends.assignRoot fun τ => Ends.last Ends.assignRoot))
  by_cases h : (high σ.storage).val = 0
  · simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, if_false, Bool.true_or]
    exact rfl
  · simp only [h, decide_false, Bool.not_false, if_true, Bool.false_or]
    exact Ends.seq (o := ⟨σ.push (t := .val .uint) (bidder σ.storage), List.prefix_refl _⟩) rfl
      (Ends.last (Ends.creditMap rfl))

/-- `a + b <= type(uint).max` as a formula: the sum, read as a `uint`, exists. -/
theorem holds_sum_fits {C : Contract} {Γ : Ctx} {σ : State C Γ} {a b : Tm C Γ (.val .uint)} {x y M : Word}
    (ha : a.eval σ = some x) (hb : b.eval σ = some y) (hM : M.val + 1 = Semantics.uintBound) :
    holds σ (.eq (.app2 (.binop .le rfl) (.app2 (.binop .add rfl) a b) (.app0 (.lit M)))
      (.app0 (.lit (p := .bool) true))) ↔ x.val + y.val < Semantics.uintBound := by
  rw [holds_eq]
  show (((a.denote σ).bind fun x => binopT .add rfl x (b.denote σ)).bind fun z =>
    binopT .le rfl z (some M)) = some (true : Bool) ↔ _
  rw [Tm.denote_eval σ a x ha, Tm.denote_eval σ b y hb]
  show ((PrimTy.uint.ofInt? (x.val + y.val)).bind fun z => some (decide (z.val ≤ M.val) : Bool)) = _ ↔ _
  by_cases h : x.val + y.val < Semantics.uintBound
  · obtain ⟨n, hn, e⟩ := sum_fits h
    rw [hn]; exact ⟨fun _ => h, fun _ => congrArg some (decide_eq_true (by omega))⟩
  · rw [sum_unfit h]; exact ⟨nofun, fun h' => absurd h' h⟩

/-- `requires` of `bid`. -/
def bidReq : Fml EnglishAuction [] := cdlIn![]{
  block.timestamp <= auctionEndTime ∧ msg.value > highestBid ∧
    (highestBid != 0 → pendingReturns[highestBidder] + highestBid <=
      115792089237316195423570985008687907853269984665640564039457584007913129639935) }
theorem holds_bidReq (σ : State EnglishAuction []) : holds σ bidReq ↔
    (decide (σ.tx.timestamp.val ≤ (endTime σ.storage).val) &&
        (decide (σ.tx.msgValue.val > (high σ.storage).val) &&
          (decide ((high σ.storage).val = 0) || decide ((credit σ.storage (bidder σ.storage)).val +
            (high σ.storage).val < Semantics.uintBound)))) = true := by
  simp only [Bool.and_eq_true]
  refine and_congr ?_ (and_congr ?_ ?_)
  · exact holds_eq_of_eval (p := .bool) (y := (true : Bool)) rfl rfl
  · exact holds_eq_of_eval (p := .bool) (y := (true : Bool)) rfl rfl
  · have hh : holds σ cdlIn![]{ highestBid = 0 } ↔ (high σ.storage).val = 0 :=
      (holds_eq_of_eval (x := high σ.storage) (y := ⟨0, rfl⟩) rfl rfl).trans Subtype.ext_iff
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    refine (imp_congr (not_congr hh) (holds_sum_fits (x := credit σ.storage (bidder σ.storage))
      ?_ rfl rfl)).trans Decidable.or_iff_not_imp_left.symm
    show ((σ.storage.find ((MapSlot.mk "pendingReturns" rfl).cell (bidder σ.storage))).bind
      fun v => some v.view) = _
    rw [MapSlot.find_entry]; rfl


/-- The state `bid` leaves. -/
def bidEns : Fml EnglishAuction [.oldNet, .old] := cdlIn![old, oldNet]{
        find(storage, highestBid) = msg.value ∧ find(storage, highestBidder) = msg.sender ∧
          (¬ find(old, highestBid) = 0 →
            find(storage, pendingReturns[find(old, highestBidder)]) =
              find(old, pendingReturns[find(old, highestBidder)]) + find(old, highestBid)) }
/-- What `bid` keeps. -/
def bidFrame : Fml EnglishAuction [.oldNet, .old] := cdlIn![old, oldNet]{
        (find(old, highestBid) = 0 →
            ∀ uint k; find(storage, pendingReturns[k]) = find(old, pendingReturns[k])) ∧
          (∀ uint k; (¬ k = find(old, highestBidder) →
            find(storage, pendingReturns[k]) = find(old, pendingReturns[k]))) ∧
          find(storage, beneficiary) = find(old, beneficiary) ∧
          find(storage, auctionEndTime) = find(old, auctionEndTime) ∧
          find(storage, ended) = find(old, ended) }
/-- What `bid` did. -/
structure Outbid (σ t : State EnglishAuction []) : Prop where
  high : high t.storage = σ.tx.msgValue
  bidder : bidder t.storage = σ.tx.msgSender
  refund : (EnglishAuction.high σ.storage).val ≠ 0 →
    (credit t.storage (EnglishAuction.bidder σ.storage)).val =
      (credit σ.storage (EnglishAuction.bidder σ.storage)).val + (EnglishAuction.high σ.storage).val
  first : (EnglishAuction.high σ.storage).val = 0 → ∀ k, credit t.storage k = credit σ.storage k
  others : ∀ k, k ≠ EnglishAuction.bidder σ.storage → credit t.storage k = credit σ.storage k
  kept : beneficiary t.storage = beneficiary σ.storage ∧ endTime t.storage = endTime σ.storage ∧
    isEnded t.storage = isEnded σ.storage

theorem bid_body {σ : State EnglishAuction []} (h : holds σ bidReq) :
    ∃ o, Prog.run (Γ := [] ++ []) σ (call_part% 2 bidCall) = .ok o ∧ Outbid σ o.st := by
  have h := (holds_bidReq σ).1 h
  simp only [Bool.and_eq_true] at h
  obtain ⟨h₁, h₂, h₃⟩ := h
  unfold Prog.run; rw [Prog.runR_eq]
  refine Returns.seq (Returns.require (congrArg _ h₁) (Returns.seq (Returns.require (congrArg _ h₂)
    (Returns.seq (Returns.ite (v := !decide ((high σ.storage).val = 0)) rfl ?_)))))
  -- The two last assignments, from any storage with the old state variables.
  have rest : ∀ s : Storage EnglishAuction, stored s "beneficiary" rfl = beneficiary σ.storage →
      endTime s = endTime σ.storage → isEnded s = isEnded σ.storage →
      ((high σ.storage).val ≠ 0 → (credit s (bidder σ.storage)).val =
        (credit σ.storage (bidder σ.storage)).val + (high σ.storage).val) →
      ((high σ.storage).val = 0 → ∀ k, credit s k = credit σ.storage k) →
      (∀ k, k ≠ bidder σ.storage → credit s k = credit σ.storage k) →
      Returns (σ.withStorage s) (TRun.seq (TRun.assign (.root "highestBidder" rfl)
        (.val (.simple (.env .msgSender rfl)))) (TRun.seq (TRun.assign (.root "highestBid" rfl)
        (.val (.simple (.env .msgValue rfl)))) TRun.nil)) (Outbid σ) := by
    intro s b e d r f o
    refine Returns.seq (Returns.saved (r := .ofRoot "highestBidder" rfl) (x := s.get rfl) rfl rfl fun t ht =>
      Returns.last (Returns.saved (r := .ofRoot "highestBid" rfl) (x := t.get rfl) rfl rfl fun u hu => ?_))
    have c : ∀ k, credit u k = credit s k := fun k =>
      (credit_other hu (by decide) k).trans (credit_other ht (by decide) k)
    have g : ∀ {name p} {hp : EnglishAuction.rootType name = some (.prim p)},
        "highestBid" ≠ name → "highestBidder" ≠ name → stored u name hp = stored s name hp :=
      fun h₁ h₂ => (stored_save hu h₁).trans (stored_save ht h₂)
    exact ⟨congrArg SVal.view (Option.some.inj (Storage.find_save_same hu)),
      (stored_save hu (by decide)).trans (congrArg SVal.view (Option.some.inj (Storage.find_save_same ht))),
      fun h => (congrArg Subtype.val (c _)).trans (r h), fun h k => (c k).trans (f h k),
      fun k h => (c k).trans (o k h), (g (by decide) (by decide)).trans b,
      (g (by decide) (by decide)).trans e, (g (by decide) (by decide)).trans d⟩
  by_cases h0 : (high σ.storage).val = 0
  · rw [if_neg (by simp [h0])]
    exact ⟨_, rfl, rest σ.storage rfl rfl rfl (absurd h0) (fun _ _ => rfl) fun _ _ => rfl⟩
  · rw [if_pos (by simp [h0])]
    have fits := of_decide_eq_true ((Bool.or_eq_true _ _ ▸ h₃).resolve_left (by simpa using h0))
    refine Returns.seq ⟨⟨σ.push (t := .val .uint) (bidder σ.storage), List.prefix_refl _⟩, rfl,
      Returns.last (Returns.creditMap (v := high σ.storage) rfl fits fun n t hn ht => ?_)⟩
    have c := credit_save ht
    exact rest t (stored_save ht (by decide)) (stored_save ht (by decide)) (stored_save ht (by decide))
      (fun _ => (congrArg Subtype.val ((c _).trans (if_pos rfl))).trans hn) (absurd · h0)
      fun k hk => (c k).trans (if_neg hk)

/-- `find(st, pendingReturns[k])` reads the credit. -/
theorem eval_credit {Γ : Ctx} {τ : State EnglishAuction Γ} {st : Tm EnglishAuction Γ .st}
    {k : Tm EnglishAuction Γ (.val .uint)} {s : Storage EnglishAuction} {w : Word}
    (hs : st.eval τ = some s) (hk : k.eval τ = some w) :
    (Tm.app2 .find st (.app2 (.at .map) (.app0 (.root "pendingReturns" rfl)) k)).eval τ =
      some (credit s w) := by
  show Op2.eval _ .find (st.eval τ) (Op2.eval _ (.at .map) (some _) (k.eval τ)) = _
  rw [hs, hk]
  show ((s.find (pending.cell w)).bind fun v => some v.view) = _
  rw [MapSlot.find_entry]; rfl

theorem Outbid.holds {σ t : State EnglishAuction []} (h : Outbid σ t) :
    Solidity.holds (t.withOlds [] σ.net σ.storage) (.and bidEns bidFrame) := by
  have zero : ∀ x : Word, x = ⟨0, rfl⟩ ↔ x.val = 0 := fun x => Subtype.ext_iff
  refine ⟨⟨?_, ?_, fun h0 => ?_⟩, fun h0 k => ?_, fun k hk => ?_, ?_, ?_, ?_⟩
  · exact (holds_eq_of_eval rfl rfl).2 h.high
  · exact (holds_eq_of_eval rfl rfl).2 h.bidder
  · sorry
  · sorry
  · sorry
  · exact (holds_eq_of_eval rfl rfl).2 h.kept.1
  · exact (holds_eq_of_eval rfl rfl).2 h.kept.2.1
  · exact (holds_eq_of_eval rfl rfl).2 h.kept.2.2

theorem bid_total {Γ : Ctx} :
    TotalSpec (CallRet.none (Γ := Γ)) (call_part% 2 bidCall) bidReq bidEns bidFrame := by
  refine ⟨fun σ hq => ?_, fun σ hn => ⟨.revert, ?_, .inl rfl⟩⟩
  · obtain ⟨o, ho, h⟩ := bid_body hq
    show Modality.diamond.afterRunTR _ ((Prog.run (Γ := [] ++ []) σ _).map _)
    rw [ho]; exact ⟨h.holds, nofun⟩
  have h := (bid_ends σ).iff
  unfold Prog.run; rw [Prog.runR_eq]
  exact h.2 fun hr => hn ((holds_bidReq σ).2 (h.1.1 hr))

theorem bid_returns (σ : State EnglishAuction []) :
    ((∃ o, Prog.run σ bidP = .ok o) ↔
      σ.tx.timestamp.val ≤ (endTime σ.storage).val ∧ σ.tx.msgValue.val > (high σ.storage).val ∧
        ((high σ.storage).val ≠ 0 → (credit σ.storage (bidder σ.storage)).val +
          (high σ.storage).val < Semantics.uintBound)) ∧
    ((¬ ∃ o, Prog.run σ bidP = .ok o) → Prog.run σ bidP = .error .revert) := by
  unfold Prog.run; rw [Prog.runR_eq]
  have h := (Ends.last (Ends.callVoid (ext := .refl) (ps := []) (a := ()) rfl (bid_ends (σ.withEnv ())))).iff
  refine ⟨h.1.trans ?_, h.2⟩
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Decidable.or_iff_not_imp_left, ne_eq]

/-! ## `withdraw` -/
abbrev withdrawP : Prog EnglishAuction [] [.val .bool] := sol{ bool r = withdraw(); }
def withdrawCall : Fml EnglishAuction [] := dl!{ [ bool r = withdraw(); ] true }
/-- What one returning `withdraw` leaves. -/
structure Withdrew (σ : State EnglishAuction []) (t : State EnglishAuction [.val .bool]) : Prop where
  result : t.env.1 = (decide ((credit σ.storage σ.tx.msgSender).val = 0) ||
    σ.canPay σ.tx.msgSender (credit σ.storage σ.tx.msgSender))
  cleared : t.env.1 = true → (credit t.storage σ.tx.msgSender).val = 0
  others : ∀ k, k ≠ σ.tx.msgSender → credit t.storage k = credit σ.storage k
  kept : t.env.1 = false → ∀ k, credit t.storage k = credit σ.storage k

theorem withdraw_run (σ : State EnglishAuction []) :
    ∃ o, Prog.run σ withdrawP = .ok o ∧ Withdrew σ o.st := by
  unfold Prog.run; rw [Prog.runR_eq]
  let q := credit σ.storage σ.tx.msgSender
  refine Returns.seq ⟨⟨σ.push (t := .val .bool) false, List.prefix_refl _⟩, rfl, Returns.last ?_⟩
  suffices h : Returns ((σ.push (t := .val .bool) false).withEnv (Δ := [.val .bool]) (false, ()))
      (Prog.runC (call_part% 2 withdrawCall)) fun t =>
        Withdrew σ (t.withEnv (Δ := [.val .bool]) (t.env.2.1, ())) by
    obtain ⟨o, ho, hq⟩ := h
    exact ⟨_, Runs.call_ok rfl ho, hq⟩
  refine Returns.seq ⟨⟨State.push (t := .val .uint) _ q, List.prefix_refl _⟩, ?_, Returns.last
    (Returns.ite (v := decide (q.val > 0)) rfl ?_)⟩
  · show (Val.evalT _ _ >>= _) = _
    rw [MapSlot.evalEntry]; rfl
  have hq := (word_bounds q).1
  by_cases h0 : q.val = 0
  · rw [if_neg (by simp [h0])]
    refine Returns.last ⟨_, rfl, ?_⟩
    exact ⟨by simp only [show (credit σ.storage σ.tx.msgSender).val = 0 from h0]; rfl, fun _ => h0, fun _ _ => rfl, nofun⟩
  rw [if_pos (by simp; omega)]
  refine Returns.seq (Returns.saved (r := pending.cell σ.tx.msgSender) rfl (MapSlot.find_entry _ _ _) fun t ht => ?_)
  change σ.storage.save (pending.cell _) (.prim ⟨0, rfl⟩) = some t at ht
  refine Returns.seq ⟨_, rfl, Returns.seq ⟨_, rfl, Returns.last
    (Returns.ite (v := !σ.canPay σ.tx.msgSender q) ?_ ?_)⟩⟩
  · rfl
  cases hp : σ.canPay σ.tx.msgSender q with
  | true =>
    rw [if_neg (by simp)]
    refine Returns.last ⟨_, rfl, ?_⟩
    refine ⟨by rw [hp, Bool.or_true]; rfl, fun _ => ?_, fun k hk => ?_, nofun⟩
    · exact congrArg Subtype.val ((credit_save ht _).trans (if_pos rfl))
    · exact (credit_save ht k).trans (if_neg hk)
  | false =>
    rw [if_pos (by simp)]
    refine Returns.seq (Returns.saved (r := pending.cell σ.tx.msgSender) rfl (MapSlot.find_entry _ _ _) fun u hu => ?_)
    change t.save (pending.cell _) (.prim q) = some u at hu
    refine Returns.last ⟨_, rfl, ?_⟩
    have same : ∀ k, credit u k = credit σ.storage k := fun k => by
      rw [credit_save hu k, credit_save ht k]; split
      · subst k; rfl
      · rfl
    exact ⟨by rw [hp, decide_eq_false h0]; rfl, nofun, fun k _ => same k, fun _ => same⟩

theorem withdraw_total :
    TotalSpec (call_part% 1 withdrawCall) (call_part% 2 withdrawCall) .tt
      cdlIn![old, oldNet, bool r]{
        (r = true → find(storage, pendingReturns[msg.sender]) = 0) ∧
          (r = false → find(storage, pendingReturns[msg.sender]) = find(old, pendingReturns[msg.sender])) }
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
abbrev endP : Prog EnglishAuction [] [] := sol{ auctionEnd(); }
theorem canPay_iff {Γ : Ctx} (σ : State EnglishAuction Γ) (a v : Word) : σ.canPay a v = true ↔
    v.val ≤ σ.selfBalance.val ∧
      ∀ r, Semantics.lookupBy (sendKey a v) σ.tx.ext = some r → ∃ d, r = .ok d := by
  unfold State.canPay; rw [Bool.and_eq_true, decide_eq_true_eq]
  refine and_congr_right fun _ => ?_
  cases Semantics.lookupBy (sendKey a v) σ.tx.ext with
  | none => simp
  | some r => cases r <;> simp

theorem auctionEnd_ends (σ : State EnglishAuction []) : Ends σ (Prog.runC endP)
    (decide (σ.tx.timestamp.val ≥ (endTime σ.storage).val) && (!isEnded σ.storage &&
      σ.canPay (beneficiary σ.storage) (high σ.storage))) := by
  obtain ⟨t, ht⟩ := Storage.save_of_find (st := σ.storage) (r := .ofRoot "ended" rfl)
    (x := σ.storage.get rfl) rfl (.prim (p := .bool) true)
  refine Ends.last (Ends.callVoid (ext := .refl) rfl (Ends.require rfl (Ends.require rfl
    (Ends.seq (o := ⟨σ.withStorage t, List.prefix_refl _⟩) ?_ (Ends.last
      (Ends.transfer (σ := σ.withStorage t) (addr := beneficiary σ.storage) (amt := high σ.storage) ?_ ?_))))))
  · exact assign_ok rfl ht
  · exact evalStored.trans (congrArg Except.ok (stored_save ht (by decide)))
  · exact evalStored.trans (congrArg Except.ok (stored_save ht (by decide)))


theorem auctionEnd_returns (σ : State EnglishAuction []) :
    ((∃ o, Prog.run σ endP = .ok o) ↔
      σ.tx.timestamp.val ≥ (endTime σ.storage).val ∧ isEnded σ.storage = false ∧
        (high σ.storage).val ≤ σ.selfBalance.val ∧
        ∀ r, Semantics.lookupBy (sendKey (beneficiary σ.storage) (high σ.storage)) σ.tx.ext = some r →
          ∃ d, r = .ok d) ∧
    ((¬ ∃ o, Prog.run σ endP = .ok o) → Prog.run σ endP = .error .revert) := by
  unfold Prog.run; rw [Prog.runR_eq]
  refine ⟨(auctionEnd_ends σ).iff.1.trans ?_, (auctionEnd_ends σ).iff.2⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq, canPay_iff, Bool.not_eq_true']

structure Closed (σ t : State EnglishAuction []) : Prop where
  ended : isEnded t.storage = true
  paid : t.selfBalance = (σ.pay (beneficiary σ.storage) (high σ.storage).val).selfBalance ∧
    t.net = (σ.pay (beneficiary σ.storage) (high σ.storage).val).net
  kept : endTime t.storage = endTime σ.storage ∧ high t.storage = high σ.storage ∧
    bidder t.storage = bidder σ.storage ∧ beneficiary t.storage = beneficiary σ.storage
  credits : ∀ k, credit t.storage k = credit σ.storage k

theorem auctionEnd_closes {σ : State EnglishAuction []} {o} (h : Prog.run σ endP = .ok o) :
    Closed σ o.st := by
  refine Runs.runs (Q := Closed σ) (seq (Runs.invokeAt fun a _ => ?_)) h
  refine seq (requireTrue fun _ => seq (requireTrue fun _ => seq (assignVal ?_)))
  intro r v t hr hv ht; cases hr; cases hv
  refine seq (transferPaid ?_)
  intro b w hb hw _
  have eb : b = beneficiary σ.storage := (Except.ok.inj hb).symm.trans (stored_save ht (by decide))
  have ew : w = high σ.storage := (Except.ok.inj hw).symm.trans (stored_save ht (by decide))
  subst eb ew
  refine done fun _ => done ⟨congrArg SVal.view (Option.some.inj (Storage.find_save_same ht)), ⟨rfl, rfl⟩,
    ⟨stored_save ht (by decide), stored_save ht (by decide), stored_save ht (by decide), stored_save ht (by decide)⟩,
    credit_other ht (by decide)⟩

theorem auctionEnd_once {σ τ : State EnglishAuction []} {o} (h : Prog.run σ endP = .ok o)
    (later : τ.storage = o.st.storage) : Prog.run τ endP = .error .revert := by
  refine (auctionEnd_returns τ).2 fun hr => ?_
  have := ((auctionEnd_returns τ).1.1 hr).2.1
  rw [later, (auctionEnd_closes h).ended] at this; cases this

/-! ## The two time checks overlap -/
theorem overlap {σ : State EnglishAuction []} (now : σ.tx.timestamp.val = (endTime σ.storage).val) :
    ((∃ o, Prog.run σ bidP = .ok o) ↔ σ.tx.msgValue.val > (high σ.storage).val ∧
      ((high σ.storage).val ≠ 0 → (credit σ.storage (bidder σ.storage)).val +
        (high σ.storage).val < Semantics.uintBound)) ∧
    ((∃ o, Prog.run σ endP = .ok o) ↔ isEnded σ.storage = false ∧
      (high σ.storage).val ≤ σ.selfBalance.val ∧
      ∀ r, Semantics.lookupBy (sendKey (beneficiary σ.storage) (high σ.storage)) σ.tx.ext = some r →
        ∃ d, r = .ok d) :=
  ⟨(bid_returns σ).1.trans (and_iff_right (Int.le_of_eq now)),
    (auctionEnd_returns σ).1.trans (and_iff_right (Int.le_of_eq now.symm))⟩

/-- Account 3 with value 2, at time 5: the auction ends at 5, account 2 leads with 1, and the
contract holds 3. -/
def atEnd : State EnglishAuction [] :=
  let u (n : Nat) (h : PrimTy.uint.inRange n = true := by decide) : Word := ⟨n, h⟩
  { storage := .cons (.prim (u 1)) (.cons (.prim (u 5)) (.cons (.prim (u 2)) (.cons (.prim (u 1))
      (.cons (.map .nil (.prim (u 0))) (.cons (.prim (p := .bool) false) .nil)))))
    H := [], heap := Heap.empty, env := (), selfBalance := u 3
    tx := { msgSender := u 3, msgValue := u 2, timestamp := u 5 } }

theorem both_return : atEnd.tx.timestamp = endTime atEnd.storage ∧
    (∃ o, Prog.run atEnd bidP = .ok o) ∧ ∃ o, Prog.run atEnd endP = .ok o :=
  ⟨rfl, (overlap rfl).1.2 ⟨by decide +kernel, fun _ => by decide +kernel⟩,
    (overlap rfl).2.2 ⟨rfl, by decide +kernel, nofun⟩⟩

theorem bid_after_end {σ τ : State EnglishAuction []} {o} (h : Prog.run σ endP = .ok o)
    (later : τ.storage = o.st.storage) (now : τ.tx.timestamp.val = (endTime σ.storage).val)
    (higher : τ.tx.msgValue.val > (high σ.storage).val)
    (fits : (credit σ.storage (bidder σ.storage)).val + (high σ.storage).val < Semantics.uintBound) :
    ∃ o', Prog.run τ bidP = .ok o' := by
  have c := auctionEnd_closes h
  obtain ⟨h₁, h₂, h₃, _⟩ := c.kept
  refine (bid_returns τ).1.2 ?_
  rw [later, h₁, h₂, h₃, c.credits]
  exact ⟨Int.le_of_eq now, higher, fun _ => fits⟩

/-- Every fact above, for one axiom pin. -/
def facts :=
  And.intro (@bid_total []) <| And.intro bid_returns <| And.intro withdraw_run <|
  And.intro withdraw_total <| And.intro auctionEnd_returns <| And.intro @auctionEnd_closes <|
  And.intro @auctionEnd_once <| And.intro @overlap <| And.intro both_return @bid_after_end

#print axioms facts

end Solidity.Examples.TotalSpecs.EnglishAuction

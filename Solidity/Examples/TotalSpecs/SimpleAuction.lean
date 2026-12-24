import Solidity.Examples.Benchmark.SolkeyBench.SimpleAuction
import Solidity.Examples.SumInvariants.WrappedEther
import Solidity.Examples.TotalSpecs.Support

namespace Solidity.Examples.TotalSpecs.SimpleAuction
open Solidity.MappingSum Solidity.MappingSum.Runs Solidity.Examples.Benchmark.SolkeyBench.SimpleAuction
open Semantics (uintBound)
open scoped Scoped
local instance : InContract := ⟨SimpleAuction⟩

/-! ## Exact outcomes of a step -/
section Steps
variable {C : Contract} {Γ Δ Ξ : Ctx} {p : PrimTy} {s t : Storage C} {σ : State C Γ}

/-- `step` from `σ` returns a state in `Q (some ·)`, or it reverts and `Q none`. -/
def Ends (step : TStep C Γ Δ) (σ : State C Γ) (Q : Option (State C Δ) → Prop) : Prop :=
  match step σ with
  | .ok o => Q (some o.st)
  | .error e => e = .revert ∧ Q none

theorem Ends.ok {step : TStep C Γ Δ} {Q : Option (State C Δ) → Prop} {o}
    (h : step σ = .ok o) (hq : Q (some o.st)) : Ends step σ Q := by unfold Ends; rw [h]; exact hq
theorem Ends.revert {step : TStep C Γ Δ} {Q : Option (State C Δ) → Prop}
    (h : step σ = .error .revert) (hq : Q none) : Ends step σ Q := by
  unfold Ends; rw [h]; exact ⟨rfl, hq⟩
theorem Ends.mono {step : TStep C Γ Δ} {Q Q' : Option (State C Δ) → Prop} (h : Ends step σ Q)
    (hq : ∀ r, Q r → Q' r) : Ends step σ Q' := by
  unfold Ends at *; revert h; cases step σ with
  | ok o => exact hq _
  | error e => exact fun h => ⟨h.1, hq _ h.2⟩
theorem Ends.seq {P : TStep C Γ Δ} {P' : TStep C Δ Ξ} {Q : Option (State C Ξ) → Prop}
    (h : Ends P σ fun r => r.elim (Q none) fun t => Ends P' t Q) : Ends (TRun.seq P P') σ Q := by
  unfold Ends TRun.seq at *
  cases hs : P σ with
  | error e => rw [hs] at h; exact h
  | ok o =>
    rw [hs] at h; dsimp only [Option.elim] at h ⊢
    cases hp : P' o.st <;> rw [hp] at h <;> exact h
theorem Ends.ite {c : Val C Γ .bool} {v : Bool} {a : Ext Γ Δ} {b : Ext Γ Ξ} {P : TStep C Γ Δ}
    {P' : TStep C Γ Ξ} {Q : Option (State C Γ) → Prop} (hc : c.evalT σ = .ok v)
    (yes : v = true → Ends P σ fun r => Q (r.map (·.drop a)))
    (no : v = false → Ends P' σ fun r => Q (r.map (·.drop b))) :
    Ends (TRun.ite c a P b P') σ Q := by
  have hr : TRun.ite c a P b P' σ = if v then (P σ).map fun o => ⟨o.st.drop a, o.ext⟩
      else (P' σ).map fun o => ⟨o.st.drop b, o.ext⟩ := by unfold TRun.ite; rw [hc]; rfl
  unfold Ends at *; rw [hr]
  cases v with
  | true => have h := yes rfl; revert h; cases P σ <;> exact id
  | false => have h := no rfl; revert h; cases P' σ <;> exact id
/-- After a step that returned. -/
theorem Ends.step {P : TStep C Γ Δ} {P' : TStep C Δ Ξ} {Q : Option (State C Ξ) → Prop} {o}
    (h : P σ = .ok o) (k : Ends P' o.st Q) : Ends (TRun.seq P P') σ Q := .seq (.ok h k)
/-- `if (c) { revert(); }`, then the rest. -/
theorem Ends.guard {c : Val C Γ .bool} {v : Bool} {a : Ext Γ Γ} {P : TStep C Γ Δ}
    {Q : Option (State C Δ) → Prop} (hc : c.evalT σ = .ok v) (yes : v = true → Q none)
    (no : v = false → Ends P σ Q) : Ends (TRun.seq (TRun.ite c a
      (TRun.seq (fun _ => .error .revert) TRun.nil) .refl TRun.nil) P) σ Q :=
  .seq (.ite hc (fun h => .revert rfl (yes h)) fun h => .ok rfl (no h))
/-- A conditional, then the rest. -/
theorem Ends.branch {Θ : Ctx} {c : Val C Γ .bool} {v : Bool} {a : Ext Γ Δ} {b : Ext Γ Ξ}
    {P : TStep C Γ Δ} {P' : TStep C Γ Ξ} {R : TStep C Γ Θ} {Q : Option (State C Θ) → Prop}
    (hc : c.evalT σ = .ok v)
    (yes : v = true → Ends P σ fun r => r.elim (Q none) fun t => Ends R (t.drop a) Q)
    (no : v = false → Ends P' σ fun r => r.elim (Q none) fun t => Ends R (t.drop b) Q) :
    Ends (TRun.seq (TRun.ite c a P b P') R) σ Q := by
  refine .seq (.ite hc (fun h => ?_) fun h => ?_)
  · have := yes h; unfold Ends at *; split <;> simp_all only [Option.map, Option.elim, and_self]
  · have := no h; unfold Ends at *; split <;> simp_all only [Option.map, Option.elim, and_self]
/-- A call, then the rest. -/
theorem Ends.call {ps rs Γf : Ctx} {args : Args C Γ ps} {ret : CallRet Γ rs Δ}
    {ext : Ext (rs ++ ps) Γf} {body : TStep C (rs ++ ps) Γf} {P : TStep C Δ Ξ}
    {Q : Option (State C Ξ) → Prop} {a}
    (ha : args.evalT σ = .ok a) (h : Ends body (ret.enterT (σ.withEnv a)).st fun r =>
      r.elim (Q none) fun u => ∀ x : σ.H <+: u.H, Ends P (u.withEnv
        (ret.leaveT (TEnv.wk x Γ σ.env) (TEnv.take rs (TEnv.drop ext u.env)))) Q) :
    Ends (TRun.seq (TRun.call args ret ext body) P) σ Q := by
  refine .seq ?_
  unfold Ends at h ⊢; rw [TRun.call_eq, ha]
  change match TRun.callFrom ret ext body σ _ with | .ok o => _ | .error e => _
  rw [TRun.callFrom_eq]; revert h
  cases body (ret.enterT (σ.withEnv a)).st with
  | ok o => exact fun h => h _
  | error e => exact id

/-- The scalar at `r`. -/
def cur (s : Storage C) (r : SRef C (.prim p)) : p.Denote :=
  match s.find r with | some (.prim v) => v | none => PrimTy.dflt p
theorem find_cur {r : SRef C (.prim p)} (h : r.path.total = true) :
    s.find r = some (.prim (cur s r)) := by
  unfold cur; cases hf : s.find r with
  | none => exact absurd hf (Storage.find_ne_none_total s r h)
  | some x => cases x; rfl
theorem cur_save {r : SRef C (.prim p)} {v : p.Denote} (h : s.save r (.prim v) = some t) :
    cur t r = v := by unfold cur; rw [Storage.find_save_same h]
theorem cur_congr {r : SRef C (.prim p)} (h : t.find r = s.find r) : cur t r = cur s r := by
  unfold cur; rw [h]
theorem readWord_cur {r : SRef C (.prim .uint)} : readWord s r = (cur s r).val := by
  unfold readWord cur; cases s.find r with | none => rfl | some x => cases x; rfl
/-- A save leaves every reference at another root. -/
theorem find_other {T U : Ty} {r : SRef C T} {q : SRef C U} {v : SVal T}
    (h : s.save r v = some t) (hne : q.root ≠ r.root) : t.find q = s.find q := by
  refine Storage.find_save_frame ?_ h
  rw [SRef.labels_eq, SRef.labels_eq, Theory.diverges, if_neg]
  simp only [Semantics.Selector.root.injEq]; exact fun e => hne e.symm
/-- A save of one mapping entry leaves the others. -/
theorem cell_other {m : MapSlot C} {k j v : Word} (h : s.save (m.cell k) (.prim v) = some t)
    (hne : j ≠ k) : cur t (m.cell j) = cur s (m.cell j) := by
  refine cur_congr (Storage.find_save_frame ?_ h); unfold SRef.labels
  change Theory.diverges [.root m.name, .key ⟨.uint, k⟩] [.root m.name, .key ⟨.uint, j⟩] = true
  simp [Theory.diverges, hne.symm]

theorem eval_read {l : Loc C Γ (.prim p)} {r : SRef C (.prim p)} (hl : l.resolveT σ = .ok r)
    (h : r.path.total = true) : (Val.read l).evalT σ = .ok (cur σ.storage r) := by
  show (do let x ← l.resolveT σ; _) = _
  rw [hl]; show (do let x ← TRes.ofOpt (σ.storage.find r); _) = _
  rw [find_cur h]; rfl
theorem eval_binop {q : PrimTy} {op : BinOp} {ho : op.accepts q = true} {a b : Val C Γ q}
    {x y : q.Denote} {w} (ha : a.evalT σ = .ok x) (hb : b.evalT σ = .ok y)
    (hs : op.shortT x = none) (hw : op.evalT ho x y = some w) :
    (Val.binop op ho rfl a b).evalT σ = .ok w := by
  show (do let x ← a.evalT σ; _) = _
  rw [ha]; show (match op.shortT x with | some y => _ | none => _) = _
  rw [hs]; show (do let y ← b.evalT σ; _) = _
  rw [hb]; show TRes.ofOpt (op.evalT ho x y) = _
  rw [hw]; rfl
theorem Ends.decl {e : Val C Γ p} {v : p.Denote} {P : TStep C (.val p :: Γ) Δ}
    {Q : Option (State C Δ) → Prop} (he : e.evalT σ = .ok v) (k : Ends P (σ.push (t := .val p) v) Q) :
    Ends (TRun.seq (TRun.declLocal p (some e)) P) σ Q := by
  refine .step (o := ⟨σ.push (t := .val p) v, List.prefix_refl _⟩) ?_ k
  show (do let v ← e.evalT σ; _) = _
  rw [he]; rfl
/-- `l = e;`, then the rest. -/
theorem Ends.assign {l : Loc C Γ (.prim p)} {r : SRef C (.prim p)} {e : Val C Γ p} {v : p.Denote}
    {P : TStep C Γ Δ} {Q : Option (State C Δ) → Prop} (hl : l.resolveT σ = .ok r)
    (hr : r.path.total = true) (he : e.evalT σ = .ok v)
    (h : ∀ t, σ.storage.save r (.prim v) = some t → Ends P (σ.withStorage t) Q) :
    Ends (TRun.seq (TRun.assign l (.val e)) P) σ Q := by
  obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 (Storage.save_ne_none_total σ.storage r hr (.prim v))
  refine Ends.step (o := ⟨σ.withStorage t, List.prefix_refl _⟩) ?_ (h t ht)
  show (do let x ← (do let v ← e.evalT σ; _); _) = _
  rw [he]; show (do let r ← l.resolveT σ; _) = _
  rw [hl]; show (do let t ← TRes.ofOpt (σ.storage.save r (.prim v)); _) = _
  rw [ht]; rfl
/-- `r += v;`, then the rest: it reverts exactly where the sum leaves the word. -/
theorem Ends.credit {P : TStep C Γ Γ} {P' : TStep C Γ Δ} {r : SRef C (.prim .uint)} {v : Word}
    {Q : Option (State C Δ) → Prop} (hP : P σ = opStoreT σ .add r v) (hr : r.path.total = true)
    (fits : ∀ (w : Word) t, w.val = (cur σ.storage r).val + v.val →
      σ.storage.save r (.prim w) = some t → Ends P' (σ.withStorage t) Q)
    (over : uintBound ≤ (cur σ.storage r).val + v.val → Q none) :
    Ends (TRun.seq P P') σ Q := by
  have hs : P σ = (do
      let new ← TRes.ofOpt (PrimTy.uint.ofInt? ((cur σ.storage r).val + v.val))
      let st ← TRes.ofOpt (σ.storage.save r (.prim new))
      pure ⟨σ.withStorage st, List.prefix_refl _⟩) := by
    rw [hP]; unfold opStoreT; rw [find_cur hr]; rfl
  cases hc : PrimTy.uint.ofInt? ((cur σ.storage r).val + v.val) with
  | none =>
    refine Ends.seq (.revert (by rw [hs, hc]; rfl) (over ?_))
    have a := word_bounds (cur σ.storage r); have b := word_bounds v
    refine Int.not_lt.mp fun hl => ?_
    have hn : PrimTy.uint.inRange ((cur σ.storage r).val + v.val) = true :=
      decide_eq_true (p := 0 ≤ _ ∧ _ < uintBound) ⟨by omega, hl⟩
    exact nomatch hc.symm.trans (dif_pos hn)
  | some w =>
    obtain ⟨t, ht⟩ :=
      Option.ne_none_iff_exists'.1 (Storage.save_ne_none_total σ.storage r hr (.prim w))
    refine Ends.step (o := ⟨σ.withStorage t, List.prefix_refl _⟩)
      (by rw [hs, hc]; show (do let t ← TRes.ofOpt (σ.storage.save r (.prim w)); _) = _; rw [ht]; rfl) (fits w t (Examples.SumInvariants.Accounting.checked hc) ht)

/-- `r.transfer(a);` at the end: it reverts exactly where the payment does not go through. -/
theorem Ends.transfer {r a : Val C Γ .uint} {to n : Word} {Q : Option (State C Γ) → Prop}
    (hr : r.evalT σ = .ok to) (ha : a.evalT σ = .ok n)
    (yes : σ.canPay to n = true → Q (some (σ.pay to n.val))) (no : σ.canPay to n = false → Q none) :
    Ends (TRun.seq (TRun.transfer r a) TRun.nil) σ Q := by
  have hs : TRun.transfer r a σ = if σ.canPay to n then .ok ⟨σ.pay to n.val, List.prefix_refl _⟩
      else .error .revert := by
    show (do let x ← r.evalT σ; _) = _
    rw [hr]; show (do let y ← a.evalT σ; _) = _
    rw [ha]; rfl
  cases hc : σ.canPay to n with
  | true => exact .step (hs.trans (if_pos hc)) (.ok rfl (yes hc))
  | false => exact .seq (.revert (hs.trans (if_neg (by simp [hc]))) (no hc))

/-- **The exact behaviour of a run**: it returns exactly where `R`, then with `E`, and
reverts (no other halt) everywhere else. -/
structure Exact (P : Prog C Γ Δ) (σ : State C Γ) (R : Prop) (E : State C Δ → Prop) : Prop where
  returns : (∃ o, Prog.run σ P = .ok o) ↔ R
  effect : ∀ o, Prog.run σ P = .ok o → E o.st
  reverts : ¬ R → Prog.run σ P = .error .revert
theorem Exact.of {P : Prog C Γ Δ} {R : Prop} {E : State C Δ → Prop}
    (h : Ends P.runC σ fun r => r.elim (¬ R) fun t => R ∧ E t) : Exact P σ R E := by
  unfold Ends at h; rw [← Prog.runR_eq] at h
  cases hr : P.runR σ with
  | ok o =>
    rw [hr] at h
    exact ⟨⟨fun _ => h.1, fun _ => ⟨o, hr⟩⟩, fun o' h' => by cases hr.symm.trans h'; exact h.2,
      fun hn => absurd h.1 hn⟩
  | error e =>
    rw [hr] at h; obtain ⟨rfl, hn⟩ := h
    exact ⟨⟨fun ⟨o, h'⟩ => (nomatch hr.symm.trans h'), fun hR => absurd hR hn⟩,
      (fun o h' => nomatch hr.symm.trans h'), fun _ => hr⟩

/-- `t` is `σ` after a payment of `n` to `to`: the ledger entry of `to` alone goes down
and the funds with it; a payment to the contract itself moves nothing. -/
structure Paid (σ : State C Γ) (t : State C Δ) (to : Word) (n : Int) : Prop where
  net : ∀ a, netAt t a = if a = to ∧ to ≠ σ.tx.selfAddress then netAt σ a - n else netAt σ a
  funds : t.selfBalance.val =
    if to = σ.tx.selfAddress then σ.selfBalance.val else σ.selfBalance.val - n
theorem Paid.of {τ : State C Δ} {to n : Word} (h : σ.canPay to n = true)
    (hn : τ.net = (σ.pay to n.val).net) (hb : τ.selfBalance = (σ.pay to n.val).selfBalance) :
    Paid σ τ to n.val := by
  have hf : n.val ≤ σ.selfBalance.val := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
  have a := word_bounds n; have b := word_bounds σ.selfBalance
  unfold uintBound at a b
  refine ⟨fun k => ?_, ?_⟩
  · unfold netAt; rw [hn]; unfold State.pay; dsimp only
    by_cases hs : to = σ.tx.selfAddress
    · rw [if_pos (congrArg Subtype.val hs), if_neg fun e => e.2 hs]
    · rw [if_neg fun e => hs (Subtype.ext e), Decide.lookupBy_setBy_getD]
      by_cases hk : k = to
      · rw [if_pos hk, if_pos ⟨hk, hs⟩, hk]
      · rw [if_neg hk, if_neg fun e => hk e.1]
  · rw [hb]; unfold State.pay; dsimp only
    by_cases hs : to = σ.tx.selfAddress
    · rw [if_pos (congrArg Subtype.val hs), if_pos hs]
    · rw [if_neg fun e => hs (Subtype.ext e), if_neg hs, uintOfNat_val (by omega)]; omega
theorem Paid.nothing {τ : State C Δ} {to : Word} {n : Int} (h0 : n = 0)
    (hn : τ.net = σ.net) (hb : τ.selfBalance = σ.selfBalance) : Paid σ τ to n := by
  subst h0; exact ⟨fun k => by unfold netAt; rw [hn]; simp, by rw [hb]; simp⟩
end Steps

/-- The end of a run: nothing left but the postcondition. -/
local macro "run_done" : tactic =>
  `(tactic| (repeat (refine Ends.ok rfl ?_; dsimp only [Option.elim])))

/-! ## The contract's storage -/
abbrev Store := Storage SimpleAuction
abbrev beneficiary (s : Store) : Word := cur s (.ofRoot "beneficiary" rfl)
abbrev endTime (s : Store) : Word := cur s (.ofRoot "auctionEndTime" rfl)
abbrev bidder (s : Store) : Word := cur s (.ofRoot "highestBidder" rfl)
abbrev highest (s : Store) : Word := cur s (.ofRoot "highestBid" rfl)
abbrev owedSlot : MapSlot SimpleAuction := ⟨"pendingReturns", rfl⟩
abbrev owed (s : Store) (k : Word) : Word := cur s (owedSlot.cell k)
abbrev ended (s : Store) : Bool := cur s (.ofRoot "ended" rfl)
abbrev timeNow (s : Store) : Word := cur s (.ofRoot "timeNow" rfl)

abbrev bidBody := call_part% 2 dl!{ [ bid(); ] true }
abbrev withdrawBody := call_part% 2 dl!{ [ bool r = withdraw(); ] true }
abbrev auctionEndBody := call_part% 2 dl!{ [ auctionEnd(); ] true }

variable {Γ Δ : Ctx}
attribute [local semireducible] Path.append Path.index

/-! ## `bid` -/

structure BidReturns (σ : State SimpleAuction Γ) : Prop where
  open_ : (timeNow σ.storage).val ≤ (endTime σ.storage).val
  higher : (highest σ.storage).val < σ.tx.msgValue.val
  fits : (highest σ.storage).val ≠ 0 →
    (owed σ.storage (bidder σ.storage)).val + (highest σ.storage).val < uintBound

structure BidEffect (σ t : State SimpleAuction Γ) : Prop where
  bidder : bidder t.storage = σ.tx.msgSender
  highest : highest t.storage = σ.tx.msgValue
  credit : (SimpleAuction.highest σ.storage).val ≠ 0 →
    (owed t.storage (SimpleAuction.bidder σ.storage)).val =
      (owed σ.storage (SimpleAuction.bidder σ.storage)).val + (SimpleAuction.highest σ.storage).val
  others : ∀ k, (SimpleAuction.highest σ.storage).val = 0 ∨ k ≠ SimpleAuction.bidder σ.storage →
    owed t.storage k = owed σ.storage k
  frame : ∀ {T : Ty} (r : SRef SimpleAuction T), r.root ≠ "highestBidder" → r.root ≠ "highestBid" →
    r.root ≠ "pendingReturns" → t.storage.find r = σ.storage.find r
  rest : t.net = σ.net ∧ t.selfBalance = σ.selfBalance ∧ t.tx = σ.tx

/-- The writes `highestBidder = msg.sender; highestBid = msg.value;` after the credit. -/
theorem BidEffect.of {σ : State SimpleAuction Γ} {s₁ s₂ s₃ : Store}
    (credit : (SimpleAuction.highest σ.storage).val ≠ 0 →
      (owed s₁ (SimpleAuction.bidder σ.storage)).val =
        (owed σ.storage (SimpleAuction.bidder σ.storage)).val + (SimpleAuction.highest σ.storage).val)
    (others : ∀ k, (SimpleAuction.highest σ.storage).val = 0 ∨ k ≠ SimpleAuction.bidder σ.storage →
      owed s₁ k = owed σ.storage k)
    (frame : ∀ {T : Ty} (r : SRef SimpleAuction T), r.root ≠ "pendingReturns" →
      s₁.find r = σ.storage.find r)
    (h₂ : s₁.save (.ofRoot "highestBidder" rfl) (.prim σ.tx.msgSender) = some s₂)
    (h₃ : s₂.save (.ofRoot "highestBid" rfl) (.prim σ.tx.msgValue) = some s₃) :
    BidEffect σ (σ.withStorage s₃) := by
  have ho : ∀ k, owed s₃ k = owed s₁ k := fun k =>
    cur_congr ((find_other h₃ (show ("pendingReturns" : Name) ≠ "highestBid" by decide)).trans
      (find_other h₂ (show ("pendingReturns" : Name) ≠ "highestBidder" by decide)))
  exact ⟨(cur_congr (find_other h₃ (by decide))).trans (cur_save h₂), cur_save h₃,
    fun h => (congrArg Subtype.val (ho _)).trans (credit h), fun k h => (ho k).trans (others k h),
    fun r a b c => ((find_other h₃ b).trans (find_other h₂ a)).trans (frame r c), rfl, rfl, rfl⟩

theorem bid_ends (σ : State SimpleAuction []) : Ends bidBody.runC σ fun r =>
    r.elim (¬ BidReturns σ) fun t => BidReturns σ ∧ BidEffect σ (t.drop bidBody.ext) := by
  simp only [Prog.runC, Stmt.runC]
  refine .guard (v := decide ((endTime σ.storage).val < (timeNow σ.storage).val)) ?_ (fun h hb => ?_) fun h => ?_
  · exact eval_binop (eval_read rfl rfl) (eval_read rfl rfl) rfl rfl
  · have := hb.open_; have := of_decide_eq_true h; omega
  have h1 := of_decide_eq_false h
  refine .guard (v := decide (σ.tx.msgValue.val ≤ (highest σ.storage).val)) ?_ (fun h hb => ?_) fun h => ?_
  · exact eval_binop rfl (eval_read rfl rfl) rfl rfl
  · have := hb.higher; have := of_decide_eq_true h; omega
  have h2 := of_decide_eq_false h
  refine .branch (v := !decide ((highest σ.storage).val = 0)) ?_ (fun h => ?_) fun h => ?_
  · exact eval_binop (eval_read rfl rfl) rfl rfl rfl
  · have h3 : (highest σ.storage).val ≠ 0 := by simpa using h
    refine .decl (eval_read rfl rfl) (.decl (eval_read rfl rfl) ?_)
    refine .credit (r := owedSlot.cell (bidder σ.storage)) (v := highest σ.storage) (by rfl) rfl
      (fun w s₁ hw hs₁ => .ok rfl ?_) fun ho hb => absurd (hb.fits h3) (Int.not_lt.mpr ho)
    dsimp only [Option.elim]
    refine .assign (r := .ofRoot "highestBidder" rfl) (v := σ.tx.msgSender) rfl rfl rfl fun s₂ hs₂ => ?_
    refine .assign (r := .ofRoot "highestBid" rfl) (v := σ.tx.msgValue) rfl rfl rfl fun s₃ hs₃ => ?_
    refine .ok rfl ⟨⟨by omega, by omega, fun _ => ?_⟩, ?_⟩
    · exact hw ▸ (word_bounds w).2
    · exact .of (s₁ := s₁) (fun _ => (congrArg Subtype.val (cur_save hs₁)).trans hw)
        (fun k hk => cell_other hs₁ (hk.resolve_left h3)) (fun r hr => find_other hs₁ hr) hs₂ hs₃
  · have h3 : (highest σ.storage).val = 0 := by simpa using h
    refine .ok rfl ?_
    dsimp only [Option.elim]
    refine .assign (r := .ofRoot "highestBidder" rfl) (v := σ.tx.msgSender) rfl rfl rfl fun s₂ hs₂ => ?_
    refine .assign (r := .ofRoot "highestBid" rfl) (v := σ.tx.msgValue) rfl rfl rfl fun s₃ hs₃ => ?_
    refine .ok rfl ⟨⟨by omega, by omega, fun h => absurd h3 h⟩, ?_⟩
    exact .of (s₁ := σ.storage) (fun h => absurd h3 h) (fun _ _ => rfl) (fun _ _ => rfl) hs₂ hs₃

/-! ## `withdraw` -/

/-- What every successful end of `withdraw` keeps: all but the caller's entry. -/
structure WithdrawFrame (σ : State SimpleAuction Γ) (t : State SimpleAuction Δ) : Prop where
  others : ∀ k, k ≠ σ.tx.msgSender → owed t.storage k = owed σ.storage k
  frame : ∀ {T : Ty} (r : SRef SimpleAuction T), r.root ≠ "pendingReturns" →
    t.storage.find r = σ.storage.find r
  rest : t.tx = σ.tx

/-- `success`: nothing was owed, or the payment went through. -/
structure Withdrawn (σ : State SimpleAuction Γ) (t : State SimpleAuction Δ) : Prop extends
    WithdrawFrame σ t where
  cleared : (owed t.storage σ.tx.msgSender).val = 0
  paid : Paid σ t σ.tx.msgSender (owed σ.storage σ.tx.msgSender).val

/-- `!success`: the payment was refused, the entry restored, nothing paid. -/
structure Refused (σ : State SimpleAuction Γ) (t : State SimpleAuction Δ) : Prop extends
    WithdrawFrame σ t where
  restored : owed t.storage σ.tx.msgSender = owed σ.storage σ.tx.msgSender
  unpaid : t.net = σ.net ∧ t.selfBalance = σ.selfBalance

/-- Nothing is owed to the caller, or the contract can pay it and the callee accepts. -/
def WithdrawPays (σ : State SimpleAuction Γ) : Prop :=
  (owed σ.storage σ.tx.msgSender).val = 0 ∨
    σ.canPay σ.tx.msgSender (owed σ.storage σ.tx.msgSender) = true

/-- The end of `withdraw`, `res` its result. -/
def WithdrawEffect (σ : State SimpleAuction Γ) (t : State SimpleAuction Δ) (res : Bool) : Prop :=
  (WithdrawPays σ ∧ res = true ∧ Withdrawn σ t) ∨ (¬ WithdrawPays σ ∧ res = false ∧ Refused σ t)

theorem withdraw_ends (σ : State SimpleAuction [.val .bool]) : Ends withdrawBody.runC σ fun r =>
    r.elim False fun t => WithdrawEffect σ (t.drop withdrawBody.ext) (t.drop withdrawBody.ext).env.1 := by
  simp only [Prog.runC, Stmt.runC]
  refine .decl (eval_read rfl rfl) ?_
  have hn := (word_bounds (owed σ.storage σ.tx.msgSender)).1
  refine .branch (v := decide (0 < (owed σ.storage σ.tx.msgSender).val)) ?_ (fun h => ?_) fun h => ?_
  · exact eval_binop rfl rfl rfl rfl
  · have h0 := of_decide_eq_true h
    refine .assign (r := owedSlot.cell σ.tx.msgSender) (v := uintOfNat 0) rfl rfl rfl fun s₁ hs₁ => ?_
    refine .step rfl (.step rfl ?_)
    refine .branch (v := !σ.canPay σ.tx.msgSender (owed σ.storage σ.tx.msgSender)) rfl
      (fun h => ?_) fun h => ?_
    · have hc : σ.canPay σ.tx.msgSender (owed σ.storage σ.tx.msgSender) = false := by simpa using h
      refine .assign (r := owedSlot.cell σ.tx.msgSender) (v := owed σ.storage σ.tx.msgSender) rfl rfl
        rfl fun s₂ hs₂ => .step rfl ?_
      run_done
      refine .inr ⟨fun h => h.elim (by omega) (by rw [hc]; exact nofun), rfl, ⟨fun k hk => (cell_other hs₂ hk).trans (cell_other hs₁ hk),
        fun r hr => (find_other hs₂ hr).trans (find_other hs₁ hr), rfl⟩, cur_save hs₂, ?_, ?_⟩
      · exact if_neg (by rw [Bool.not_eq_true]; exact hc)
      · exact if_neg (by rw [Bool.not_eq_true]; exact hc)
    · have hc : σ.canPay σ.tx.msgSender (owed σ.storage σ.tx.msgSender) = true := by simpa using h
      refine .step rfl ?_
      run_done
      refine .inl ⟨.inr hc, rfl, ⟨fun k hk => cell_other hs₁ hk, fun r hr => find_other hs₁ hr, rfl⟩,
        congrArg Subtype.val (cur_save hs₁), .of hc ?_ ?_⟩
      · exact if_pos hc
      · exact if_pos hc
  · have h0 : (owed σ.storage σ.tx.msgSender).val = 0 := by
      have := of_decide_eq_false h; omega
    refine .step rfl ?_
    run_done
    exact .inl ⟨.inl h0, rfl, ⟨fun _ _ => rfl, fun _ _ => rfl, rfl⟩, h0, .nothing h0 rfl rfl⟩

/-! ## `auctionEnd` -/

structure EndReturns (σ : State SimpleAuction Γ) : Prop where
  due : (endTime σ.storage).val ≤ (timeNow σ.storage).val
  running : ended σ.storage = false
  accepted : σ.canPay (beneficiary σ.storage) (highest σ.storage) = true

structure EndEffect (σ t : State SimpleAuction Γ) : Prop where
  ended : ended t.storage = true
  paid : Paid σ t (beneficiary σ.storage) (highest σ.storage).val
  frame : ∀ {T : Ty} (r : SRef SimpleAuction T), r.root ≠ "ended" →
    t.storage.find r = σ.storage.find r
  rest : t.tx = σ.tx

theorem auctionEnd_ends (σ : State SimpleAuction []) : Ends auctionEndBody.runC σ fun r =>
    r.elim (¬ EndReturns σ) fun t => EndReturns σ ∧ EndEffect σ (t.drop auctionEndBody.ext) := by
  simp only [Prog.runC, Stmt.runC]
  refine .guard (v := decide ((timeNow σ.storage).val < (endTime σ.storage).val)) ?_ (fun h hb => ?_) fun h => ?_
  · exact eval_binop (eval_read rfl rfl) (eval_read rfl rfl) rfl rfl
  · have := hb.due; have := of_decide_eq_true h; omega
  have h1 := of_decide_eq_false h
  refine .guard (v := ended σ.storage) (eval_read rfl rfl) (fun h hb => ?_) fun h2 => ?_
  · exact nomatch h.symm.trans hb.running
  refine .assign (r := .ofRoot "ended" rfl) (p := .bool) (v := (true : Bool)) rfl rfl rfl fun s₁ hs₁ => ?_
  have eb : beneficiary s₁ = beneficiary σ.storage := cur_congr (find_other hs₁ (by decide))
  have eh : highest s₁ = highest σ.storage := cur_congr (find_other hs₁ (by decide))
  refine .transfer (to := beneficiary σ.storage) (n := highest σ.storage)
    ((eval_read rfl rfl).trans (congrArg _ eb)) ((eval_read rfl rfl).trans (congrArg _ eh))
    (fun hc => ?_) fun hc hb => nomatch hb.accepted.symm.trans hc
  exact ⟨⟨by omega, h2, hc⟩, cur_save hs₁, .of hc rfl rfl, fun r hr => find_other hs₁ hr, rfl⟩

/-! ## The calls -/

abbrev bidCall := sumCall[SimpleAuction]{ bid }
abbrev withdrawCall := sumCall[SimpleAuction]{ withdraw }
abbrev auctionEndCall := sumCall[SimpleAuction]{ auctionEnd }

theorem bid_exact (σ : State SimpleAuction [.old]) : Exact bidCall σ (BidReturns σ)
    fun t => BidEffect σ t ∧ t.env.1 = σ.env.1 := by
  refine .of ?_
  simp only [Prog.runC, Stmt.runC]
  refine .call (a := ()) rfl ((bid_ends (σ.withEnv ())).mono fun r h => ?_)
  cases r with
  | none => exact fun hb => h ⟨hb.open_, hb.higher, hb.fits⟩
  | some u =>
    obtain ⟨⟨a, b, c⟩, ⟨d, e, f, g, i, j⟩⟩ := h
    exact fun x => .ok rfl ⟨⟨a, b, c⟩, ⟨d, e, f, g, i, j⟩, rfl⟩

theorem withdraw_exact (σ : State SimpleAuction [.oldNet, .old]) : Exact withdrawCall σ True
    fun t => WithdrawEffect σ t t.env.2.1 ∧ t.env.2.2.1 = σ.env.1 ∧ t.env.2.2.2.1 = σ.env.2.1 := by
  refine .of ?_
  simp only [Prog.runC, Stmt.runC]
  refine .step rfl (.call (a := ()) rfl ((withdraw_ends _).mono fun r h => ?_))
  cases r with
  | none => exact h.elim
  | some u =>
    refine fun x => .step rfl (.ok rfl ⟨trivial, ?_, rfl, rfl⟩)
    obtain ⟨a, b, ⟨c, d, e⟩, f, g⟩ | ⟨a, b, ⟨c, d, e⟩, f, g⟩ := h
    · exact .inl ⟨a, b, ⟨c, d, e⟩, f, ⟨g.net, g.funds⟩⟩
    · exact .inr ⟨a, b, ⟨c, d, e⟩, f, g⟩

theorem auctionEnd_exact (σ : State SimpleAuction [.oldNet, .old]) :
    Exact auctionEndCall σ (EndReturns σ)
      fun t => EndEffect σ t ∧ t.env.1 = σ.env.1 ∧ t.env.2.1 = σ.env.2.1 := by
  refine .of ?_
  simp only [Prog.runC, Stmt.runC]
  refine .call (a := ()) rfl ((auctionEnd_ends (σ.withEnv ())).mono fun r h => ?_)
  cases r with
  | none => exact fun hb => h ⟨hb.due, hb.running, hb.accepted⟩
  | some u =>
    obtain ⟨⟨a, b, c⟩, ⟨d, e, f, g⟩⟩ := h
    exact fun x => .ok rfl ⟨⟨a, b, c⟩, ⟨d, ⟨e.net, e.funds⟩, f, g⟩, rfl, rfl⟩

end Solidity.Examples.TotalSpecs.SimpleAuction

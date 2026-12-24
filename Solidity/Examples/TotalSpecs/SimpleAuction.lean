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
/-- After a step that returned. -/
theorem Ends.step {P : TStep C Γ Δ} {P' : TStep C Δ Ξ} {Q : Option (State C Ξ) → Prop} {o}
    (h : P σ = .ok o) (k : Ends P' o.st Q) : Ends (TRun.seq P P') σ Q := .seq (.ok h k)
/-- A conditional whose branches both end in `J`, then the rest. -/
theorem Ends.branch {Θ : Ctx} {c : Val C Γ .bool} {v : Bool} {a : Ext Γ Δ} {b : Ext Γ Ξ}
    {P : TStep C Γ Δ} {P' : TStep C Γ Ξ} {R : TStep C Γ Θ} {Q : Option (State C Θ) → Prop}
    (J : State C Γ → Prop) (hc : c.evalT σ = .ok v)
    (yes : v = true → Ends P σ fun r => r.elim (Q none) fun t => J (t.drop a))
    (no : v = false → Ends P' σ fun r => r.elim (Q none) fun t => J (t.drop b))
    (k : ∀ t, J t → Ends R t Q) : Ends (TRun.seq (TRun.ite c a P b P') R) σ Q := by
  have hr : TRun.ite c a P b P' σ = if v then (P σ).map fun o => ⟨o.st.drop a, o.ext⟩
      else (P' σ).map fun o => ⟨o.st.drop b, o.ext⟩ := by unfold TRun.ite; rw [hc]; rfl
  refine .seq ?_; unfold Ends at yes no ⊢; rw [hr]; cases v with
  | true => have h := yes rfl; revert h; cases P σ <;> first | exact id | exact k _
  | false => have h := no rfl; revert h; cases P' σ <;> first | exact id | exact k _
/-- `if (c) { revert(); }`, then the rest. -/
theorem Ends.guard {c : Val C Γ .bool} {v : Bool} {a : Ext Γ Γ} {P : TStep C Γ Δ}
    {Q : Option (State C Δ) → Prop} (hc : c.evalT σ = .ok v) (yes : v = true → Q none)
    (no : v = false → Ends P σ Q) : Ends (TRun.seq (TRun.ite c a
      (TRun.seq (fun _ => .error .revert) TRun.nil) .refl TRun.nil) P) σ Q :=
  .branch (Ends P · Q) hc (fun h => .revert rfl (yes h)) (fun h => .ok rfl (no h)) fun _ => id
/-- A call, then the rest. -/
theorem Ends.call {ps rs Γf : Ctx} {args : Args C Γ ps} {ret : CallRet Γ rs Δ}
    {ext : Ext (rs ++ ps) Γf} {body : TStep C (rs ++ ps) Γf} {P : TStep C Δ Ξ}
    {Q : Option (State C Ξ) → Prop} {a}
    (ha : args.evalT σ = .ok a) (h : Ends body (ret.enterT (σ.withEnv a)).st fun r =>
      r.elim (Q none) fun u => ∀ x : σ.H <+: u.H, Ends P (u.withEnv
        (ret.leaveT (TEnv.wk x Γ σ.env) (TEnv.take rs (TEnv.drop ext u.env)))) Q) :
    Ends (TRun.seq (TRun.call args ret ext body) P) σ Q := by
  refine .seq ?_; unfold Ends at h ⊢; rw [TRun.call_eq, ha]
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
  refine Storage.find_save_frame ?_ h; rw [SRef.labels_eq, SRef.labels_eq, Theory.diverges, if_neg]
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
  rw [hl]; show (do let x ← TRes.ofOpt (σ.storage.find r); _) = _; rw [find_cur h]; rfl
theorem eval_binop {q : PrimTy} {op : BinOp} {ho : op.accepts q = true} {a b : Val C Γ q}
    {x y : q.Denote} {w} (ha : a.evalT σ = .ok x) (hb : b.evalT σ = .ok y)
    (hs : op.shortT x = none) (hw : op.evalT ho x y = some w) :
    (Val.binop op ho rfl a b).evalT σ = .ok w := by
  show (do let x ← a.evalT σ; _) = _
  rw [ha]; show (match op.shortT x with | some y => _ | none => _) = _
  rw [hs]; show (do let y ← b.evalT σ; _) = _; rw [hb]; show TRes.ofOpt (op.evalT ho x y) = _
  rw [hw]; rfl
theorem Ends.decl {e : Val C Γ p} {v : p.Denote} {P : TStep C (.val p :: Γ) Δ}
    {Q : Option (State C Δ) → Prop} (he : e.evalT σ = .ok v) (k : Ends P (σ.push (t := .val p) v) Q) :
    Ends (TRun.seq (TRun.declLocal p (some e)) P) σ Q := by
  refine .step (o := ⟨σ.push (t := .val p) v, List.prefix_refl _⟩) ?_ k
  show (do let v ← e.evalT σ; _) = _; rw [he]; rfl
/-- `l = e;`, then the rest. -/
theorem Ends.assign {l : Loc C Γ (.prim p)} {r : SRef C (.prim p)} {e : Val C Γ p} {v : p.Denote}
    {P : TStep C Γ Δ} {Q : Option (State C Δ) → Prop} (hl : l.resolveT σ = .ok r)
    (hr : r.path.total = true) (he : e.evalT σ = .ok v)
    (h : ∀ t, σ.storage.save r (.prim v) = some t → Ends P (σ.withStorage t) Q) :
    Ends (TRun.seq (TRun.assign l (.val e)) P) σ Q := by
  obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 (Storage.save_ne_none_total σ.storage r hr (.prim v))
  refine Ends.step (o := ⟨σ.withStorage t, List.prefix_refl _⟩) ?_ (h t ht)
  show (do let x ← (do let v ← e.evalT σ; _); _) = _; rw [he]; show (do let r ← l.resolveT σ; _) = _
  rw [hl]; show (do let t ← TRes.ofOpt (σ.storage.save r (.prim v)); _) = _; rw [ht]; rfl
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
    show (do let x ← r.evalT σ; _) = _; rw [hr]; show (do let y ← a.evalT σ; _) = _; rw [ha]; rfl
  cases hc : σ.canPay to n with
  | true => exact .step (hs.trans (if_pos hc)) (.ok rfl (yes hc))
  | false => exact .seq (.revert (hs.trans (if_neg (by simp [hc]))) (no hc))
/-- **The exact behaviour of a run**: it returns exactly where `R`, then with `E`, and
reverts (no other halt) everywhere else. -/
structure Exact (P : Prog C Γ Δ) (σ : State C Γ) (R : Prop) (E : State C Δ → Prop) : Prop where
  returns : (∃ o, Prog.run σ P = .ok o) ↔ R
  effect : ∀ o, Prog.run σ P = .ok o → E o.st
  reverts : ¬ R → Prog.run σ P = .error .revert
theorem Ends.run {P : Prog C Γ Δ} {Q : Option (State C Δ) → Prop} (h : Ends P.runC σ Q) :
    (∃ o, P.runR σ = .ok o ∧ Q (some o.st)) ∨ (P.runR σ = .error .revert ∧ Q none) := by
  unfold Ends at h; rw [← Prog.runR_eq] at h; cases hr : P.runR σ <;> rw [hr] at h
  · exact .inr ⟨congrArg _ h.1, h.2⟩
  · exact .inl ⟨_, rfl, h⟩
theorem Exact.of {P : Prog C Γ Δ} {R : Prop} {E : State C Δ → Prop}
    (h : Ends P.runC σ fun r => r.elim (¬ R) fun t => R ∧ E t) : Exact P σ R E := by
  obtain ⟨o, hr, h⟩ | ⟨hr, h⟩ := h.run
  · exact ⟨⟨fun _ => h.1, fun _ => ⟨o, hr⟩⟩, fun _ h' => by cases hr.symm.trans h'; exact h.2,
      fun hn => absurd h.1 hn⟩
  · exact ⟨⟨fun ⟨_, h'⟩ => (nomatch hr.symm.trans h'), fun hR => absurd hR h⟩,
      fun _ h' => (nomatch hr.symm.trans h'), fun _ => hr⟩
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
  have a := word_bounds n; have b := word_bounds σ.selfBalance; unfold uintBound at a b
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
/-- Runs the steps that cannot fail, to the postcondition. -/
local macro "run_end" : tactic => `(tactic| repeat first
  | refine Ends.step rfl ?_ | refine Ends.ok rfl ?_ | intro _ | dsimp only [Option.elim])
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
abbrev bidCall := sumCall[SimpleAuction]{ bid }
abbrev withdrawCall := sumCall[SimpleAuction]{ withdraw }
abbrev auctionEndCall := sumCall[SimpleAuction]{ auctionEnd }
variable {Γ Δ : Ctx}
attribute [local semireducible] Path.append Path.index
/-! ## `bid` -/
structure BidReturns (σ : State SimpleAuction Γ) : Prop where
  open_ : (timeNow σ.storage).val ≤ (endTime σ.storage).val
  higher : (highest σ.storage).val < σ.tx.msgValue.val
  fits : (highest σ.storage).val ≠ 0 →
    (owed σ.storage (bidder σ.storage)).val + (highest σ.storage).val < uintBound
structure BidEffect (σ : State SimpleAuction Γ) (t : State SimpleAuction Δ) : Prop where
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
theorem bid_ends (σ : State SimpleAuction []) : Ends bidBody.runC σ fun r =>
    r.elim (¬ BidReturns σ) fun t => BidReturns σ ∧ BidEffect σ (t.drop bidBody.ext) := by
  simp only [Prog.runC, Stmt.runC]
  refine .guard (v := decide ((endTime σ.storage).val < (timeNow σ.storage).val))
    (eval_binop (eval_read rfl rfl) (eval_read rfl rfl) rfl rfl)
    (fun h hb => Int.not_lt.mpr hb.open_ (of_decide_eq_true h)) fun h1 => ?_
  refine .guard (v := decide (σ.tx.msgValue.val ≤ (highest σ.storage).val))
    (eval_binop rfl (eval_read rfl rfl) rfl rfl)
    (fun h hb => Int.not_le.mpr hb.higher (of_decide_eq_true h)) fun h2 => ?_
  have hR := BidReturns.mk (Int.not_lt.mp (of_decide_eq_false h1))
    (Int.not_le.mp (of_decide_eq_false h2))
  refine .branch (v := !decide ((highest σ.storage).val = 0)) (fun t => ∃ s, t = σ.withStorage s ∧
      BidReturns σ ∧ ((highest σ.storage).val ≠ 0 → (owed s (bidder σ.storage)).val =
        (owed σ.storage (bidder σ.storage)).val + (highest σ.storage).val) ∧
      (∀ k, (highest σ.storage).val = 0 ∨ k ≠ bidder σ.storage → owed s k = owed σ.storage k) ∧
      ∀ {T : Ty} (r : SRef SimpleAuction T), r.root ≠ "pendingReturns" →
        s.find r = σ.storage.find r)
    (eval_binop (eval_read rfl rfl) rfl rfl rfl) (fun h => ?_) (fun h => ?_) ?_
  · have h3 : (highest σ.storage).val ≠ 0 := by simpa using h
    refine .decl (eval_read rfl rfl) (.decl (eval_read rfl rfl) (.credit
      (r := owedSlot.cell (bidder σ.storage)) (v := highest σ.storage) (by rfl) rfl
      (fun w s hw hs => .ok rfl ⟨s, rfl, hR fun _ => hw ▸ (word_bounds w).2, ?_, ?_, ?_⟩)
      fun ho hb => absurd (hb.fits h3) (Int.not_lt.mpr ho)))
    · exact fun _ => (congrArg Subtype.val (cur_save hs)).trans hw
    · exact fun k hk => cell_other hs (hk.resolve_left h3)
    · exact fun r hr => find_other hs hr
  · have h3 : (highest σ.storage).val = 0 := by simpa using h
    exact .ok rfl ⟨_, rfl, hR fun h => absurd h3 h, fun h => absurd h3 h, fun _ _ => rfl,
      fun _ _ => rfl⟩
  · rintro _ ⟨s₁, rfl, hR, credit, others, frame⟩
    refine .assign (r := .ofRoot "highestBidder" rfl) (v := σ.tx.msgSender) rfl rfl rfl
      fun s₂ h₂ => .assign (r := .ofRoot "highestBid" rfl) (v := σ.tx.msgValue) rfl rfl rfl
      fun s₃ h₃ => .ok rfl ⟨hR, ?_⟩
    have ho : ∀ k, owed s₃ k = owed s₁ k := fun k =>
      cur_congr ((find_other h₃ (show ("pendingReturns" : Name) ≠ "highestBid" by decide)).trans
        (find_other h₂ (show ("pendingReturns" : Name) ≠ "highestBidder" by decide)))
    exact ⟨(cur_congr (find_other h₃ (by decide))).trans (cur_save h₂), cur_save h₃,
      fun h => (congrArg Subtype.val (ho _)).trans (credit h), fun k h => (ho k).trans (others k h),
      fun r a b c => ((find_other h₃ b).trans (find_other h₂ a)).trans (frame r c), rfl, rfl, rfl⟩
theorem bid_exact (σ : State SimpleAuction [.old]) : Exact bidCall σ (BidReturns σ)
    fun t => BidEffect σ t ∧ t.env.1 = σ.env.1 := by
  refine .of ?_; simp only [Prog.runC, Stmt.runC]
  refine .call (a := ()) rfl ((bid_ends (σ.withEnv ())).mono fun r h => ?_)
  cases r with
  | none => exact fun hb => h ⟨hb.open_, hb.higher, hb.fits⟩
  | some u =>
    obtain ⟨⟨a, b, c⟩, ⟨d, e, f, g, i, j⟩⟩ := h
    exact fun x => .ok rfl ⟨⟨a, b, c⟩, ⟨d, e, f, g, i, j⟩, rfl⟩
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
def WithdrawPays (σ : State SimpleAuction Γ) : Prop := (owed σ.storage σ.tx.msgSender).val = 0 ∨
    σ.canPay σ.tx.msgSender (owed σ.storage σ.tx.msgSender) = true
/-- The end of `withdraw`, `res` its result. -/
def WithdrawEffect (σ : State SimpleAuction Γ) (t : State SimpleAuction Δ) (res : Bool) : Prop :=
  (WithdrawPays σ ∧ res = true ∧ Withdrawn σ t) ∨ (¬ WithdrawPays σ ∧ res = false ∧ Refused σ t)
theorem withdraw_exact (σ : State SimpleAuction [.oldNet, .old]) : Exact withdrawCall σ True
    fun t => WithdrawEffect σ t t.env.2.1 ∧ t.env.2.2.1 = σ.env.1 ∧ t.env.2.2.2.1 = σ.env.2.1 := by
  refine .of ?_; simp only [Prog.runC, Stmt.runC]
  refine .step rfl (.call (a := ()) rfl (.decl (eval_read rfl rfl) ?_))
  have hn := (word_bounds (owed σ.storage σ.tx.msgSender)).1
  refine .branch (Ends _ · _) (v := decide (0 < (owed σ.storage σ.tx.msgSender).val)) 
    (eval_binop rfl rfl rfl rfl) (fun h => ?_) (fun h => ?_) fun _ => id
  · have h0 := of_decide_eq_true h
    refine .assign (r := owedSlot.cell σ.tx.msgSender) (v := uintOfNat 0) rfl rfl rfl fun s₁ hs₁ => ?_
    refine .step rfl (.step rfl ?_)
    refine .branch (Ends _ · _) (v := !σ.canPay σ.tx.msgSender (owed σ.storage σ.tx.msgSender)) rfl
      (fun h => ?_) (fun h => ?_) fun _ => id
    · have hc : ¬ σ.canPay σ.tx.msgSender (owed σ.storage σ.tx.msgSender) = true := by simpa using h
      refine .assign (r := owedSlot.cell σ.tx.msgSender) (v := owed σ.storage σ.tx.msgSender) rfl rfl
        rfl fun s₂ hs₂ => ?_
      run_end
      exact ⟨trivial, .inr ⟨fun h => h.elim (by omega) hc, rfl,
        ⟨fun k hk => (cell_other hs₂ hk).trans (cell_other hs₁ hk),
          fun r hr => (find_other hs₂ hr).trans (find_other hs₁ hr), rfl⟩,
        cur_save hs₂, if_neg hc, if_neg hc⟩, rfl, rfl⟩
    · have hc : σ.canPay σ.tx.msgSender (owed σ.storage σ.tx.msgSender) = true := by simpa using h
      run_end
      exact ⟨trivial, .inl ⟨.inr hc, rfl,
        ⟨fun k hk => cell_other hs₁ hk, fun r hr => find_other hs₁ hr, rfl⟩,
        congrArg Subtype.val (cur_save hs₁), .of hc (if_pos hc) (if_pos hc)⟩, rfl, rfl⟩
  · have h0 : (owed σ.storage σ.tx.msgSender).val = 0 := by
      have := of_decide_eq_false h; omega
    run_end
    exact ⟨trivial, .inl ⟨.inl h0, rfl, ⟨fun _ _ => rfl, fun _ _ => rfl, rfl⟩, h0,
      .nothing h0 rfl rfl⟩, rfl, rfl⟩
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
theorem auctionEnd_exact (σ : State SimpleAuction [.oldNet, .old]) :
    Exact auctionEndCall σ (EndReturns σ)
      fun t => EndEffect σ t ∧ t.env.1 = σ.env.1 ∧ t.env.2.1 = σ.env.2.1 := by
  refine .of ?_; simp only [Prog.runC, Stmt.runC]; refine .call (a := ()) rfl ?_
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
  exact fun _ => .ok rfl ⟨⟨by omega, h2, hc⟩,
    ⟨cur_save hs₁, .of hc rfl rfl, fun r hr => find_other hs₁ hr, rfl⟩, rfl, rfl⟩
/-! ## The targets the port records as unknown -/
section Clauses
variable {C : Contract} {σ : State C Γ} {p : PrimTy} {s : Storage C}
theorem eval_find {st : Tm C Γ .st} {l : Tm C Γ (.path (.prim p))} {r : SRef C (.prim p)}
    (hs : st.eval σ = some s) (hl : l.eval σ = some r) (hr : r.path.total = true) :
    (Tm.app2 .find st l).eval σ = some (cur s r) := by
  show ((st.eval σ).bind fun a => (l.eval σ).bind fun b => (a.find b).bind fun v => some v.view) = _
  rw [hs, hl]; dsimp only [Option.bind]; rw [find_cur hr]; rfl
theorem eval_bin {a b : Tm C Γ (.val .uint)} {x y : Word} {op : BinOp} {hp : _}
    (ha : a.eval σ = some x) (hb : b.eval σ = some y) :
    (Tm.app2 (.binop op hp) a b).eval σ = binopT op hp x (some y) := by
  show (a.eval σ).bind (fun a => binopT op hp a (b.eval σ)) = _; rw [ha, hb]; rfl
theorem holds_dec {t : Tm C Γ (.val .bool)} {P : Prop} [Decidable P]
    (h : t.eval σ = some (decide P)) : holds σ (.eq t (.app0 (.lit (true : Bool)))) ↔ P :=
  (holds_eq_of_eval (p := .bool) (x := decide P) h rfl).trans decide_eq_true_iff
theorem holds_nonneg {t : Tm C Γ (.val .uint)} {v : Word} (ht : t.eval σ = some v) :
    holds σ (.eq (.app2 (.binop .ge rfl) t (.app0 (.lit (PrimTy.uint.ofLit 0 rfl))))
      (.app0 (.lit true))) :=
  (holds_dec (P := 0 ≤ v.val) (by rw [eval_bin ht (y := PrimTy.uint.ofLit 0 rfl) rfl]; rfl)).mpr (word_bounds v).1
/-- `net(k) = net(oldNet, k') - n`. -/
theorem holds_net {k k' n : Tm C Γ (.val .uint)} {i : Idx Γ .oldNet} {a a' v : Word}
    (hk : k.eval σ = some a) (hk' : k'.eval σ = some a') (hn : n.eval σ = some v)
    (h : netAt σ a = (Semantics.lookupBy a' (TEnv.get i σ.env : Ledger)).getD 0 - v.val) :
    holds σ (.eq (.app2 (.zcmp .eqB rfl) (.app1 .net k)
      (.app2 (.zbin .sub rfl) (.netOf i k') (.app1 .toInt n))) (.app0 (.lit true))) := by
  show Option.bind ((k.denote σ).map _) (fun _ => Option.bind (Option.bind ((k'.denote σ).map _)
    fun _ => Option.bind ((n.denote σ).map _) _) _) = _
  rw [Tm.denote_eval σ k a hk, Tm.denote_eval σ k' a' hk', Tm.denote_eval σ n v hn]
  exact congrArg some (decide_eq_true h)
/-- The entry `{ old := storage ‖ oldNet := net }`. -/
theorem holds_entry {σ : State C []} {φ : Fml C [.oldNet, .old]}
    (h : ∀ τ : State C [.oldNet, .old], τ.storage = σ.storage → τ.net = σ.net → τ.tx = σ.tx →
      τ.selfBalance = σ.selfBalance → τ.env.1 = σ.net → τ.env.2.1 = σ.storage → holds τ φ) :
    holds σ (.upd .box snapOld φ) := by
  show Upd.afterT _ _ _ _; unfold Upd.afterT; split
  · exact .inl trivial
  rename_i g hg; intro τ hL; cases hg
  exact h τ (congrArg State.storage hL.2.1) (congrArg State.net hL.2.1) (congrArg State.tx hL.2.1)
    (congrArg State.selfBalance hL.2.1) (Option.some.inj (hL.2.2 .here)).symm
    (Option.some.inj (hL.2.2 (.there .here))).symm
end Clauses
theorem eval_owed {σ : State SimpleAuction Γ} {k : Tm SimpleAuction Γ (.val .uint)} {v : Word}
    (hk : k.eval σ = some v) : (Tm.app2 (.at .map) (.app0 (.root "pendingReturns" rfl)) k).eval σ =
      some (owedSlot.cell v) :=
  Option.bind_eq_some_iff.mpr ⟨v, hk, rfl⟩
/-- A scalar state variable read in the storage `st`. -/
abbrev rd {p : PrimTy} (st : Tm SimpleAuction Γ .st) (n : Name)
    (h : SimpleAuction.rootType n = some (.prim p)) : Tm SimpleAuction Γ (.val p) :=
  .app2 .find st (.app0 (.root n h))
/-- The `ensures` clauses of `bid`, `i` the snapshot `old`. -/
theorem BidEffect.clauses {σ : State SimpleAuction Γ} {t : State SimpleAuction Δ}
    (hd : BidEffect σ t) (i : Idx Δ .old) (ho : TEnv.get i t.env = σ.storage) :
    holds t (.and (.and (.eq (rd (.app0 .storage) "highestBidder" rfl) (.app0 (.env .msgSender)))
        (.eq (rd (.app0 .storage) "highestBid" rfl) (.app0 (.env .msgValue))))
      (.imp (.not (.eq (rd (.pvS i) "highestBid" rfl) (.app0 (.lit (PrimTy.uint.ofLit 0 rfl)))))
        (.eq (.app2 .find (.app0 .storage) (.app2 (.at .map) (.app0 (.root "pendingReturns" rfl))
            (rd (.pvS i) "highestBidder" rfl)))
          (.app2 (.binop .add rfl) (.app2 .find (.pvS i) (.app2 (.at .map)
              (.app0 (.root "pendingReturns" rfl)) (rd (.pvS i) "highestBidder" rfl)))
            (rd (.pvS i) "highestBid" rfl))))) := by
  have hx := hd.rest.2.2; have hi : (Tm.pvS i).eval t = some σ.storage := congrArg some ho
  refine ⟨⟨(holds_eq_of_eval (eval_find rfl rfl rfl) rfl).mpr
      (hd.bidder.trans (congrArg TTx.msgSender hx).symm),
    (holds_eq_of_eval (eval_find rfl rfl rfl) rfl).mpr
      (hd.highest.trans (congrArg TTx.msgValue hx).symm)⟩, fun h => ?_⟩
  refine holds_read_add rfl hi (eval_owed (eval_find hi rfl rfl))
    (fun s => owedSlot.total s _) (eval_find hi rfl rfl) ?_
  rw [readWord_cur, readWord_cur]; exact hd.credit fun e =>
    h ((holds_eq_of_eval (eval_find hi rfl rfl) rfl).mpr (Subtype.ext e))
theorem bid_valid : Fml.Valid bid_obligation := by
  intro σ hpre; show Upd.afterT _ _ _ _; unfold Upd.afterT; split
  · exact .inl trivial
  rename_i g hg; intro τ hL; have hold : σ.storage = τ.env.1 := Option.some.inj (hL.2.2 .here)
  have hs : τ.storage = σ.storage := by
    obtain ⟨b, _, hg⟩ := Option.bind_eq_some_iff.mp (show Option.bind _ _ = some g from hg)
    cases hg; exact congrArg State.storage hL.2.1
  refine box_of_runs rfl fun o hr => ?_; obtain ⟨hd, he⟩ := (bid_exact τ).effect o hr
  exact ⟨holds_nonneg (eval_find rfl rfl rfl), fun _ => holds_nonneg (eval_find rfl rfl rfl),
    hd.clauses .here (he.trans (hold.symm.trans hs.symm))⟩
theorem auctionEnd_valid : Fml.Valid auctionEnd_obligation := by
  refine fun σ ⟨_, _, _, _, _, _, _, _, _, _, hthis⟩ => holds_entry fun τ hs hn ht _ e1 e2 => box_of_runs rfl fun o hr => ?_
  obtain ⟨hd, e1', e2'⟩ := (auctionEnd_exact τ).effect o hr
  have eb : beneficiary o.st.storage = beneficiary τ.storage := cur_congr (hd.frame _ (by decide))
  have hne : beneficiary τ.storage ≠ τ.tx.selfAddress := by
    rw [hs, ht]; exact fun e => hthis ((holds_eq_of_eval (eval_find rfl rfl rfl) rfl).mpr e)
  have ho : o.st.env.2.1 = τ.storage := e2'.trans (e2.trans hs.symm)
  have hn' : o.st.env.1 = τ.net := e1'.trans (e1.trans hn.symm)
  refine ⟨holds_nonneg (eval_find rfl rfl rfl), fun _ => holds_nonneg (eval_find rfl rfl rfl),
    (holds_eq_of_eval (eval_find rfl rfl rfl) rfl).mpr hd.ended,
    holds_net (eval_find rfl rfl rfl) (eval_find rfl rfl rfl) (eval_find rfl rfl rfl) ?_⟩
  show netAt o.st (beneficiary _) = (Semantics.lookupBy (beneficiary o.st.env.2.1) o.st.env.1).getD 0 - (highest o.st.env.2.1).val
  rw [show beneficiary o.st.glob.storage = _ from eb, ho, hn', hd.paid.net, if_pos ⟨rfl, hne⟩]; rfl
/-- `withdraw_obligation` holds of every state but one where the contract calls itself. -/
theorem withdraw_meets {σ : State SimpleAuction []} (hne : σ.tx.msgSender ≠ σ.tx.selfAddress) :
    holds σ withdraw_obligation := by
  refine fun _ => holds_entry fun τ hs hn ht _ e1 e2 => box_of_runs rfl fun o hr => ?_
  obtain ⟨hd, e1', e2'⟩ := (withdraw_exact τ).effect o hr
  have ho : o.st.env.2.2.2.1 = τ.storage := e2'.trans (e2.trans hs.symm)
  have hn' : o.st.env.2.2.1 = τ.net := e1'.trans (e1.trans hn.symm); have hx : o.st.tx = τ.tx := by
    obtain ⟨_, _, w⟩ | ⟨_, _, w⟩ := hd <;> exact w.rest
  refine ⟨holds_nonneg (eval_find rfl rfl rfl), fun _ => holds_nonneg (eval_find rfl rfl rfl),
    fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨_, _, w⟩ | ⟨_, e, _⟩ := hd
    · refine (holds_eq_of_eval (eval_find rfl rfl rfl) rfl).mpr (Subtype.ext ?_)
      show (owed o.st.storage o.st.tx.msgSender).val = 0; rw [hx]; exact w.cleared
    · exact nomatch ((holds_eq_of_eval rfl rfl).mp h).symm.trans e
  · obtain ⟨_, _, w⟩ | ⟨_, e, _⟩ := hd
    · refine holds_net rfl rfl (eval_find rfl rfl rfl) ?_
      show netAt o.st o.st.tx.msgSender = (Semantics.lookupBy o.st.tx.msgSender o.st.env.2.2.1).getD 0
        - (owed o.st.env.2.2.2.1 o.st.tx.msgSender).val
      rw [hx, ho, hn', w.paid.net, if_pos ⟨rfl, by rw [ht]; exact hne⟩]; rfl
    · exact nomatch ((holds_eq_of_eval rfl rfl).mp h).symm.trans e
  · obtain ⟨_, e, _⟩ | ⟨_, _, w⟩ := hd
    · exact absurd ((holds_eq_of_eval rfl rfl).mpr e) h
    · refine (holds_eq_of_eval (eval_find rfl rfl rfl) (eval_find rfl rfl rfl)).mpr ?_
      show owed o.st.storage o.st.tx.msgSender = owed o.st.env.2.2.2.1 o.st.tx.msgSender
      rw [hx, ho]; exact w.restored
/-- A store with `credit` owed to account `1` and a highest bid of `high` by account `1`. -/
def store (high credit : Nat) : Store :=
  .cons (.prim (uintOfNat 0)) (.cons (.prim (uintOfNat 0)) (.cons (.prim (uintOfNat 1))
    (.cons (.prim (uintOfNat high)) (.cons (.map (.cons (uintOfNat 1) (.prim (uintOfNat credit)) .nil)
      (.prim (uintOfNat 0))) (.cons (.prim false) (.cons (.prim (uintOfNat 0)) .nil))))))
/-- **Counterexample.** -/
theorem withdraw_refuted : ¬ Fml.Valid withdraw_obligation := by
  refine Fml.not_valid_of_peel [] { State.ofStorage (store 0 5) with
      selfBalance := uintOfNat 5, tx := { msgSender := uintOfNat 1, selfAddress := uintOfNat 1 } }
    (Fml.not_holds_imp_of_eval3 (Tools.poolDom []) ?_ (by decide +kernel))
  repeat
    first
    | sol_decl_facts
    | exact fun _ => holds_nonneg (eval_find rfl rfl rfl)
    | exact Fml.eval3_tt (dom := Tools.poolDom []) (by decide +kernel)
    | apply Fml.holds_and_intro
/-! ## `bid` as a total specification -/
/-- What `bid` needs: the port's `requires`, and room for the credit. -/
abbrev bidRequires : Fml SimpleAuction [] := cdlIn![]{ (timeNow <= auctionEndTime ∧
  msg.value > highestBid) ∧ (¬ highestBid = 0 → pendingReturns[highestBidder] <=
    115792089237316195423570985008687907853269984665640564039457584007913129639935 - highestBid) }
theorem bidRequires_iff (σ : State SimpleAuction []) : holds σ bidRequires ↔ BidReturns σ := by
  have b := word_bounds (highest σ.storage)
  let w : Word := ⟨uintBound - 1 - (highest σ.storage).val, decide_eq_true
    (p := 0 ≤ _ ∧ _ < uintBound) ⟨by omega, by omega⟩⟩
  have h1 : holds σ cdlIn![]{ timeNow <= auctionEndTime } ↔ _ := holds_dec
    (P := (timeNow σ.storage).val ≤ (endTime σ.storage).val)
    (eval_bin (eval_find rfl rfl rfl) (eval_find rfl rfl rfl))
  have h2 : holds σ cdlIn![]{ msg.value > highestBid } ↔ _ := holds_dec
    (P := (highest σ.storage).val < σ.tx.msgValue.val) (eval_bin rfl (eval_find rfl rfl rfl))
  have h3 : holds σ cdlIn![]{ highestBid = 0 } ↔ _ := holds_eq_of_eval (eval_find rfl rfl rfl) rfl
  have hw : (Tm.eval σ (.app2 (.binop .sub rfl) (.app0 (.lit (PrimTy.uint.ofLit
      115792089237316195423570985008687907853269984665640564039457584007913129639935 (by decide +kernel))))
      (rd (.app0 .storage) "highestBid" rfl))) = some w := by
    rw [eval_bin rfl (eval_find rfl rfl rfl)]; exact dif_pos w.property
  have h4 : holds σ cdlIn![]{ pendingReturns[highestBidder] <=
      115792089237316195423570985008687907853269984665640564039457584007913129639935 - highestBid } ↔ _ :=
    holds_dec (P := (owed σ.storage (bidder σ.storage)).val ≤ w.val)
      (eval_bin (eval_find rfl (eval_owed (eval_find rfl rfl rfl)) rfl) hw)
  have hz : highest σ.storage = PrimTy.uint.ofLit 0 rfl ↔ (highest σ.storage).val = 0 :=
    ⟨fun h => by rw [h]; rfl, fun h => Subtype.ext h⟩
  have hv : w.val = uintBound - 1 - (highest σ.storage).val := rfl
  constructor
  · exact fun ⟨⟨a, b⟩, c⟩ => ⟨h1.mp a, h2.mp b, fun h => by
      have := h4.mp (c fun e => h (hz.mp (h3.mp e))); omega⟩
  · exact fun ⟨a, b, c⟩ => ⟨⟨h1.mpr a, h2.mpr b⟩, fun h => h4.mpr (by
      have := c fun e => h (h3.mpr (hz.mpr e)); omega)⟩
theorem bid_total : TotalSpec (CallRet.rets (Γ := Γ) .nil) bidBody bidRequires
    cdlIn![old, oldNet]{ (find(storage, highestBidder) = msg.sender ∧ find(storage, highestBid) = msg.value) ∧
      (¬ find(old, highestBid) = 0 → find(storage, pendingReturns[find(old, highestBidder)]) = find(old, pendingReturns[find(old, highestBidder)]) + find(old, highestBid)) }
    cdlIn![old, oldNet]{ find(storage, beneficiary) = find(old, beneficiary) ∧ find(storage, auctionEndTime) = find(old, auctionEndTime) ∧ find(storage, ended) = find(old, ended) ∧ find(storage, timeNow) = find(old, timeNow) ∧
      (∀ uint k; (¬ k = find(old, highestBidder) → find(storage, pendingReturns[k]) = find(old, pendingReturns[k]))) } := by
  constructor <;> intro σ hq <;> obtain ⟨o, hr, h⟩ | ⟨hr, h⟩ := (bid_ends σ).run
  · show Modality.diamond.afterRunTR _ ((bidBody.runR σ).map _)
    rw [hr]; obtain ⟨_, a, b, c, d, e, f⟩ := h
    refine ⟨⟨BidEffect.clauses (t := (o.st.drop bidBody.ext).withOlds [] σ.net σ.storage)
      ⟨a, b, c, d, e, f⟩ (.there .here) rfl, ?_, ?_, ?_, ?_, fun k hk => ?_⟩, nofun⟩
    iterate 4
      exact (holds_eq_of_eval (eval_find rfl rfl rfl) (eval_find rfl rfl rfl)).mpr
        (cur_congr (e _ (by decide) (by decide) (by decide)))
    refine (holds_eq_of_eval (eval_find rfl (eval_owed rfl) rfl) (eval_find rfl (eval_owed rfl)
      rfl)).mpr (d k (.inr fun he => hk ?_))
    exact (holds_eq_of_eval rfl (eval_find rfl rfl rfl)).mpr he
  · exact absurd ((bidRequires_iff σ).mp hq) h
  · exact absurd ((bidRequires_iff σ).mpr h.1) hq
  · exact ⟨_, hr, .inl rfl⟩
/-! ## Controls -/
/-- Called by `sender` with `value`; the contract is account `2`, holding `funds`. -/
def start (s : Store) (sender value funds : Nat) : State SimpleAuction [] :=
  { State.ofStorage s with
    selfBalance := uintOfNat funds
    tx := { msgSender := uintOfNat sender, msgValue := uintOfNat value, selfAddress := uintOfNat 2 } }
theorem bid_control : let σ := start (store 1 (2 ^ 256 - 1)) 3 2 2
    Prog.run (σ.withEnv (Δ := [.old]) (σ.storage, ())) bidCall = .error .revert :=
  (bid_exact _).reverts fun h => absurd (h.fits (by decide +kernel)) (by decide +kernel)
theorem auctionEnd_control :
    Prog.run (start (store 1 0) 3 0 0).snap auctionEndCall = .error .revert :=
  (auctionEnd_exact _).reverts fun h => absurd h.accepted (by decide +kernel)
theorem withdraw_control :
    ∃ o, Prog.run (start (store 0 5) 1 0 0).snap withdrawCall = .ok o ∧ o.st.env.2.1 = false := by
  obtain ⟨o, ho⟩ := (withdraw_exact (start (store 0 5) 1 0 0).snap).returns.mpr trivial
  refine ⟨o, ho, ?_⟩; obtain ⟨h, _⟩ | ⟨_, h, _⟩ := ((withdraw_exact _).effect o ho).1
  · exact absurd h (by unfold WithdrawPays; decide +kernel)
  · exact h
theorem withdraw_never_reverts (σ : State SimpleAuction [.oldNet, .old]) :
    Prog.run σ withdrawCall ≠ .error .revert := fun h => by
  obtain ⟨o, ho⟩ := (withdraw_exact σ).returns.mpr trivial; exact nomatch h.symm.trans ho
theorem auctionEnd_self {σ : State SimpleAuction [.oldNet, .old]}
    (h : beneficiary σ.storage = σ.tx.selfAddress) : Exact auctionEndCall σ (EndReturns σ)
      fun t => ended t.storage = true ∧ (∀ a, netAt t a = netAt σ a) ∧ t.selfBalance = σ.selfBalance := by
  obtain ⟨a, b, c⟩ := auctionEnd_exact σ
  exact ⟨a, fun o ho => ⟨(b o ho).1.ended, fun k => ((b o ho).1.paid.net k).trans (if_neg fun e => e.2 h),
    Subtype.ext ((b o ho).1.paid.funds.trans (if_pos h))⟩, c⟩
end Solidity.Examples.TotalSpecs.SimpleAuction

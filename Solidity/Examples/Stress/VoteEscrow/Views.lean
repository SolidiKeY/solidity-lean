import Solidity.Examples.Stress.VoteEscrow.Cells

/-! `extendLock`, `votingPowerAt` and `votingPower` of the vote escrow: what
the body leaves (`*_run`), then the NatSpec obligation (`*_spec`, `[f(…);] (invariant && ensures)`
under `invariant && requires`). A guard appears as an `ensures` clause, since the box says
nothing about a run that reverts. -/
namespace Solidity.Examples.Stress.VoteEscrow
open MappingSum Solidity.Examples.SumInvariants.Accounting
open scoped Scoped
local instance : InContract := ⟨VoteEscrowTry⟩
variable {t o n : Word} {p e : Bool} {L L' : Locks} {H : HTy} {hh : Heap H} {net : Ledger} {sb : Word} {tx : TTx}
/-- The invariant: no lock ends more than `MAX_TIME` after `now`. -/ def Inv (L : Locks) (now : Word) : Prop := ∀ a, now.val < (en L a).val → (en L a).val - now.val ≤ 126144000
/-- The invariant, as its formula is read. -/ theorem inv_iff {now : Word} :
    (∀ (k : Int) (h₀ : 0 ≤ k) (h₁ : k < B), (decide (now.val < (en L ⟨k, decide_eq_true ⟨h₀, h₁⟩⟩).val) : PrimTy.bool.Denote) = (true : PrimTy.bool.Denote) →
    (((if 0 ≤ (en L ⟨k, decide_eq_true ⟨h₀, h₁⟩⟩).val - now.val ∧ (en L ⟨k, decide_eq_true ⟨h₀, h₁⟩⟩).val - now.val < B then
      some (CloseS.uintOf ((en L ⟨k, decide_eq_true ⟨h₀, h₁⟩⟩).val - now.val)) else none).bind fun x => some (decide (x.val ≤ 126144000) : PrimTy.bool.Denote)) =
    some (true : PrimTy.bool.Denote))) ↔ Inv L now := by
  constructor
  · intro h a ha
    exact ((chk (· ≤ 126144000)).1 (h a.val (word_bounds a).1 (word_bounds a).2 (decide_eq_true ha))).2
  · intro h k h₀ h₁ hk
    have := h _ (of_decide_eq_true hk); have hk := of_decide_eq_true hk
    exact (chk (· ≤ 126144000)).2 ⟨⟨by omega, by unfold B; omega⟩, this⟩
/-- One lock changed keeps the invariant, if the new end is near enough. -/ theorem Cells.inv {a x y now : Word} (h : Cells L L' a x y) (hi : Inv L now)
    (hy : now.val < y.val → y.val - now.val ≤ 126144000) :
    Inv L' now := by
  intro b hb
  by_cases e : b = a
  · subst e; rw [h.1.2] at hb ⊢; exact hy hb
  · rw [(h.2 b e).2] at hb ⊢; exact hi b hb
/-- The other locks, as `\forall` reads them. -/ theorem Cells.all {a x y : Word} (h : Cells L L' a x y) :
    ∀ (k : Int) (h₀ : 0 ≤ k) (h₁ : k < B), ¬ k = a.val → (am L' ⟨k, decide_eq_true ⟨h₀, h₁⟩⟩).val = (am L ⟨k, decide_eq_true ⟨h₀, h₁⟩⟩).val ∧
      (en L' ⟨k, decide_eq_true ⟨h₀, h₁⟩⟩).val = (en L ⟨k, decide_eq_true ⟨h₀, h₁⟩⟩).val := fun k _ _ hk =>
  have := h.2 ⟨k, _⟩ (fun e => hk (congrArg Subtype.val e)); ⟨congrArg _ this.1, congrArg _ this.2⟩
/-- A write of `end` keeps every amount. -/ theorem Cells.amounts {a y : Word} (h : Cells L L' a (am L a) y) (b) : am L' b = am L b := by
  by_cases e : b = a
  · subst e; exact h.1.1
  · exact (h.2 b e).1
/-- What `extendLock(d)` leaves, and the guards it passed. -/ theorem extendLock_run {x : Word} :
    After (Γ := [.val .uint]) ⟨S t o p e n L, H, hh, (x, ()), net, sb, tx⟩ body!{ extendLock } fun u => u.tx = tx ∧
      e = false ∧ p = false ∧ (am L tx.msgSender).val ≠ 0 ∧ tx.timestamp.val < (en L tx.msgSender).val ∧
      (en L tx.msgSender).val < x.val ∧ x.val ≤ tx.timestamp.val + 126144000 ∧ tx.timestamp.val + 126144000 < 2^256 ∧
      ∃ L', u.storage = S t o p false n L' ∧ Cells L L' tx.msgSender (am L tx.msgSender) x := by
  dsimp only [callee, Prog.runC, Stmt.runC]
  refine guard e rfl norev fun he => ?_
  refine setE true (.ofRoot "entered" rfl) rfl rfl fun _ h => ?_; cases save_e h
  refine guard p rfl norev fun hp => ?_
  refine declA (lockRef tx.msgSender) ev ?_
  refine declE (en L tx.msgSender) (ev_read ev find_en) ?_
  refine declE (am L tx.msgSender) (ev_read ev find_am) ?_
  refine call (en L tx.msgSender, am L tx.msgSender, ()) ev ?_
  refine guard (decide ((am L tx.msgSender).val = 0)) ev norev fun ha => ?_
  refine guard (decide ((en L tx.msgSender).val ≤ tx.timestamp.val)) ev (fun _ h => by cases h) fun hn => ?_
  refine done fun _ => ?_
  refine call (x, en L tx.msgSender, ()) ev ?_
  refine guard (decide (x.val ≤ (en L tx.msgSender).val)) ev (fun _ h => by cases h) fun hx => ?_
  refine declE N ev (declV fun mx hm => ?_)
  refine guard (decide (x.val > mx.val)) ev (fun _ h => by cases h) fun hl => ?_
  refine done fun _ => ?_
  refine setE x (endRef tx.msgSender) ev ev fun _ h => ?_; obtain ⟨L', rfl, hc⟩ := save_en h
  refine setE false (.ofRoot "entered" rfl) ev ev fun _ h => ?_; cases save_e h
  have hm := add_val (a := tx.timestamp) (b := N) hm
  simp only [decide_eq_false_iff_not] at ha hn hx hl
  refine done ⟨rfl, he, hp, ha, by omega, by omega, ?_, ?_, L', rfl, hc⟩
  · show x.val ≤ tx.timestamp.val + N.val; omega
  · show tx.timestamp.val + N.val < 2^256; have := (word_bounds mx).2; unfold Semantics.uintBound at this; omega
/-- `r` is `locks[a].amount * (locks[a].end - ts) / MAX_TIME`, and `0` from `locks[a].end` on. -/ def Power (L : Locks) (a ts r : Word) : Prop :=
  ((en L a).val ≤ ts.val → r.val = 0) ∧ (ts.val < (en L a).val →
  (am L a).val * ((en L a).val - ts.val) < Semantics.uintBound ∧ r.val = (am L a).val * ((en L a).val - ts.val) / 126144000)
/-- What `votingPowerAt(a, ts)` returns; the storage is kept. -/ theorem votingPowerAt_run {r₀ a ts : Word} :
    After (Γ := [.val .uint, .val .uint, .val .uint]) ⟨S t o p e n L, H, hh, (r₀, ts, a, ()), net, sb, tx⟩ body!{ votingPowerAt }
      fun u => u.tx = tx ∧ u.storage = S t o p e n L ∧ tx.timestamp.val ≤ ts.val ∧ Power L a ts (TEnv.get (.there (.there .here)) u.env) := by
  dsimp only [callee, Prog.runC, Stmt.runC]
  refine declE (decide (tx.timestamp.val ≤ ts.val)) rfl ?_
  refine seq (fork (decide (tx.timestamp.val ≤ ts.val)) rfl (fun h => done ?_) fun _ => ?_)
  rotate_left
  · exact fun o h => by cases h
  have h := of_decide_eq_true h
  refine declA (lockRef a) ev ?_
  refine seq (fork (decide ((en L a).val ≤ ts.val)) ?_ (fun h' => ?_) fun h' => ?_)
  · refine (bin_eq rfl (ev_read (r := (lockRef a).field rfl) (field_eq rfl) (by with_unfolding_all exact find_en (t := t) (o := o) (p := p) (e := e) (n := n))) rfl).trans rfl
  · have h' := of_decide_eq_true h'
    refine setV fun r hr => done (done ?_)
    cases hr; exact ⟨rfl, rfl, h, fun _ => rfl, fun h => by omega⟩
  have h' := of_decide_eq_false h'
  refine seq (fun o' ho => ?_); cases ho
  refine setV fun r hr => ?_
  rw [bin_eq (x := en L a) (y := ts) (ev_read (r := (lockRef a).field rfl) (field_eq rfl) (by with_unfolding_all exact find_en (t := t) (o := o) (p := p) (e := e) (n := n))) rfl rfl] at hr
  refine declE N rfl ?_
  refine setV fun q hq => ?_
  refine done (done ⟨rfl, rfl, h, fun h => by omega, fun _ => ?_⟩)
  have he := (word_bounds (en L a)).2; have ht := (word_bounds ts).1; have ha := (word_bounds (am L a)).1
  have hr := checked (TRes.ofOpt_ok hr)
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at hr
  obtain ⟨m, hm, hq⟩ := bin_inv (y := N) rfl (fun _ => rfl) hq
  rw [bin_eq (x := am L a) (y := r) (ev_read (r := (lockRef a).field rfl) (field_eq rfl) (by with_unfolding_all exact find_am (t := t) (o := o) (p := p) (e := e) (n := n))) rfl rfl] at hm
  have hm := checked (TRes.ofOpt_ok hm)
  have hq := checked (TRes.ofOpt_ok hq)
  have hq : (q : Word).val = Int.tdiv m.val 126144000 := hq
  have hb := (word_bounds m).2
  rw [Int.tdiv_eq_ediv_of_nonneg (word_bounds m).1, hm, hr] at hq
  rw [hm, hr] at hb; exact ⟨hb, hq⟩
/-- What `votingPower(a)` returns; the storage is kept. -/ theorem votingPower_run {r₀ a : Word} :
    After (Γ := [.val .uint, .val .uint]) ⟨S t o p e n L, H, hh, (r₀, a, ()), net, sb, tx⟩ body!{ votingPower }
      fun u => u.tx = tx ∧ u.storage = S t o p e n L ∧ Power L a tx.timestamp (TEnv.get .here u.env) := by
  dsimp only [callee, Prog.runC, Stmt.runC]
  refine call (tx.timestamp, a, ()) rfl (After.mono votingPowerAt_run ?_)
  rintro u ⟨h₁, h₂, _, h₃⟩ _
  exact done ⟨h₁, h₂, h₃⟩
/-- Power is at most the locked amount when the lock ends within `MAX_TIME`. -/ theorem Power.le {a ts r : Word} (h : Power L a ts r)
    (hi : ts.val < (en L a).val → (en L a).val - ts.val ≤ 126144000) : r.val ≤ (am L a).val := by
  have ha := (word_bounds (am L a)).1
  by_cases ht : (en L a).val ≤ ts.val
  · rw [h.1 ht]; exact ha
  · rw [(h.2 (by omega)).2]
    exact Int.ediv_le_of_le_mul (by decide) (Int.mul_le_mul_of_nonneg_left (hi (by omega)) ha)
/-- Power is the checked quotient of the specification. -/ theorem Power.eq {a ts r : Word} (h : Power L a ts r) (ht : ts.val < (en L a).val) :
    some r = ((if 0 ≤ (en L a).val - ts.val ∧ (en L a).val - ts.val < B then some (CloseS.uintOf ((en L a).val - ts.val)) else none).bind fun b =>
      if 0 ≤ (am L a).val * b.val ∧ (am L a).val * b.val < B then some (CloseS.uintOf ((am L a).val * b.val)) else none).bind fun x =>
      if 0 ≤ x.val.tdiv 126144000 ∧ x.val.tdiv 126144000 < B then some (CloseS.uintOf (x.val.tdiv 126144000)) else none := by
  have hb : 0 ≤ (en L a).val - ts.val ∧ (en L a).val - ts.val < B :=
    ⟨by omega, by have := (word_bounds (en L a)).2; have := (word_bounds ts).1; unfold Semantics.uintBound at *; unfold B; omega⟩
  obtain ⟨hm, hr⟩ := h.2 ht
  have hm : 0 ≤ (am L a).val * ((en L a).val - ts.val) ∧ (am L a).val * ((en L a).val - ts.val) < B := ⟨Int.mul_nonneg (word_bounds _).1 hb.1, hm⟩
  rw [if_pos hb, Option.bind_some, CloseS.uintOf_val hb, if_pos hm, Option.bind_some, CloseS.uintOf_val hm]
  exact sum_eq (hr.trans (Int.tdiv_eq_ediv_of_nonneg hm.1).symm)
/-- `extendLock(newEnd)`: only the caller's `end` moves, later and at most `MAX_TIME` ahead. -/
theorem extendLock_spec : ⊨ᶠ spec!{ extendLock } := by
  rintro ⟨s, H, hh, _, net, sb, tx⟩ x hp; obtain ⟨t, o, p, e, n, L, rfl⟩ := storage_eq s
  refine old_box (box_after rfl ?_)
  dsimp only [Prog.runC, Stmt.runC]
  refine call (x, ()) rfl (After.mono (extendLock_run (tx := tx)) ?_)
  rintro ⟨_, H₂, hh₂, _, _, _, tx'⟩ ⟨ht, rfl, rfl, ha, hn, hx, hl, hb, L', rfl, hc⟩ _
  cases (show tx' = tx from ht); refine done ?_
  show holds (State.mk (Γ := [.old, .val .uint]) (S _ _ _ _ _ _) H₂ hh₂ (S _ _ _ _ _ _, (x : Word), ()) _ _ _) _
  reads at hp ⊢
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hi⟩ := hp
  have := word_bounds (am L tx.msgSender); have := word_bounds tx.timestamp
  refine ⟨inv_iff.2 (hc.inv (inv_iff.1 hi) fun _ => by omega), decide_eq_true (by omega), decide_eq_true hn, decide_eq_true hx,
    (chk (x.val ≤ ·)).2 ⟨⟨by omega, by unfold B; omega⟩, hl⟩, congrArg _ hc.1.2, fun k _ _ => congrArg _ (hc.amounts _), fun k h₀ h₁ h => (hc.all k h₀ h₁ h).2⟩
/-- `votingPowerAt(account, timestamp)`: the decayed amount, `0` from the end on, never above the amount. -/
theorem votingPowerAt_spec : ⊨ᶠ spec!{ votingPowerAt } := by
  rintro ⟨s, H, hh, _, net, sb, tx⟩ a ts hp; obtain ⟨t, o, p, e, n, L, rfl⟩ := storage_eq s
  refine box_after rfl ?_
  dsimp only [Prog.runC, Stmt.runC]; refine seq (fun o' ho => ?_); cases ho
  refine call (ts, a, ()) rfl (After.mono (votingPowerAt_run (tx := tx)) ?_)
  rintro ⟨_, H₂, hh₂, env, _, _, tx'⟩ ⟨ht, hs, hn, hw⟩ _
  cases (show tx' = tx from ht); cases hs
  refine seq (fun o' ho => ?_); cases ho; refine done ?_
  show holds (State.mk (Γ := [.val .uint, .val .uint, .val .uint, .val .uint]) (S _ _ _ _ _ _) H₂ hh₂
    ((TEnv.get (.there (.there .here)) env : Word), (TEnv.get (.there (.there .here)) env : Word), (ts : Word), (a : Word), ()) _ _ _) _
  generalize (TEnv.get (.there (.there .here)) env : Word) = r at hw ⊢
  reads at hp ⊢
  have hi := inv_iff.1 (by repeat (first | exact hp | replace hp := hp.2))
  exact ⟨inv_iff.2 hi, decide_eq_true hn, decide_eq_true (hw.le fun h => by have := hi a (by omega); omega), fun h => hw.1 (of_decide_eq_true h),
    fun h => hw.eq (of_decide_eq_true h)⟩
/-- `votingPower(account)`: the same at `block.timestamp`. -/
theorem votingPower_spec : ⊨ᶠ spec!{ votingPower } := by
  rintro ⟨s, H, hh, _, net, sb, tx⟩ a hp; obtain ⟨t, o, p, e, n, L, rfl⟩ := storage_eq s
  refine box_after rfl ?_
  dsimp only [Prog.runC, Stmt.runC]; refine seq (fun o' ho => ?_); cases ho
  refine call (a, ()) rfl (After.mono (votingPower_run (tx := tx)) ?_)
  rintro ⟨_, H₂, hh₂, env, _, _, tx'⟩ ⟨ht, hs, hw⟩ _
  cases (show tx' = tx from ht); cases hs
  refine seq (fun o' ho => ?_); cases ho; refine done ?_
  show holds (State.mk (Γ := [.val .uint, .val .uint, .val .uint]) (S _ _ _ _ _ _) H₂ hh₂ ((TEnv.get .here env : Word), (TEnv.get .here env : Word), (a : Word), ()) _ _ _) _
  generalize (TEnv.get .here env : Word) = r at hw ⊢
  reads at hp ⊢
  have hi := inv_iff.1 (by repeat (first | exact hp | replace hp := hp.2))
  exact ⟨inv_iff.2 hi, decide_eq_true (hw.le (hi a)), fun h => hw.1 (of_decide_eq_true h), fun h => hw.eq (of_decide_eq_true h)⟩
end Solidity.Examples.Stress.VoteEscrow

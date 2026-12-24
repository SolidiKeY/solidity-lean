import Solidity.Examples.Benchmark.Governance.Timelock
import Solidity.Calculus.ExactRun
import Solidity.Examples.TotalSpecs.Support

/-!
# Timelock: total specifications of `schedule` and `cancel`

The benchmark timelock (`Examples/Benchmark/Governance/Timelock.lean`) through
`TotalSpec`: where `requires` holds the call returns with `ensures` and the
frame, otherwise it reverts.  `schedule_total` and `cancel_total` are the two
specifications; `schedule_cancel_returns` and `schedule_cancel_schedule_returns`
use them at a caller by `total_contract`; `schedule_not_total_without_bound` is
the control.  `execute` makes an external value call and is out of scope.

The overflow bound of `block.timestamp + delay` is written
`block.timestamp <= type(uint256).max - delay`, whose subtraction cannot
underflow: clause arithmetic is checked.

`sol_close` runs out of heartbeats on the leaf of `schedule` that has all four
stores, at the diamond and for `¬ requires`, so `schedule_returns` proves by
hand that the body returns exactly where `requires` holds.  `Stmt.revOnly` has
no case for a storage `=`, so neither function goes through `TotalSpec.ofValid'`.
-/

namespace Solidity.Examples.TotalSpecs.Timelock

open scoped Scoped
open Solidity.Examples.Benchmark.Governance.Timelock
local instance : InContract := ⟨Timelock⟩

/-! ## Runs of `require`s and stores -/

section Returns

variable {C : Contract} {Γ Γ' Γ'' : Ctx}

/-- The program returns from `σ`. -/
def Returns (σ : State C Γ) (P : Prog C Γ Γ') : Prop := ∃ o, Prog.run σ P = .ok o

/-- `require(c); P` returns iff `c` evaluates to true and `P` returns. -/
theorem returns_require {σ : State C Γ} {c : Val C Γ .bool} {P : Prog C Γ Γ'} :
    Returns σ (.cons (.require c) P) ↔ c.evalT σ = .ok true ∧ Returns σ P := by
  unfold Returns
  show (∃ o, TRun.seq (TRun.require c) P.runR σ = .ok o) ↔ _
  unfold TRun.seq TRun.require
  cases c.evalT σ with
  | error e => simp [bind, Except.bind]
  | ok v =>
    cases v
    · simp [bind, Except.bind, boolT]
    · simp only [bind, Except.bind, boolT, if_true, pure, Except.pure, true_and]
      show (∃ o, (Prog.run σ P).map _ = _) ↔ _
      cases Prog.run σ P <;> simp [Except.map]

/-- `l = r; P` returns, at a location through no array slot, iff `r` evaluates
and `P` returns, where that is `X` whatever was stored. -/
theorem returns_assign {σ : State C Γ} {T : Ty} {l : Loc C Γ T} {r : Src C Γ T}
    {P : Prog C Γ Γ'} {ref : SRef C T} {X : Prop} (hl : l.resolveT σ = .ok ref)
    (ht : ref.path.total = true) (hP : ∀ st, Returns (σ.withStorage st) P ↔ X) :
    Returns σ (.cons (.assign l r) P) ↔ (∃ v, r.valueT σ = .ok v) ∧ X := by
  unfold Returns
  show (∃ o, TRun.seq (TRun.assign l r) P.runR σ = .ok o) ↔ _
  unfold TRun.seq TRun.assign
  cases r.valueT σ with
  | error e => simp [bind, Except.bind]
  | ok v =>
    obtain ⟨st, hst⟩ := Option.ne_none_iff_exists'.1
      (Storage.write_ne_none_total σ.storage ref ht v)
    simp only [bind, Except.bind, hl, hst, TRes.ofOpt, pure, Except.pure]
    rw [← hP st]
    show (∃ o, (Prog.run (σ.withStorage st) P).map _ = _) ↔ _
    unfold Returns
    cases Prog.run (σ.withStorage st) P <;> simp [Except.map]

/-- The empty program returns. -/
theorem returns_nil (σ : State C Γ) : Returns σ .nil ↔ True :=
  ⟨fun _ => trivial, fun _ => ⟨_, rfl⟩⟩

/-- `returns_assign` where the stored value evaluates. -/
theorem returns_store {σ : State C Γ} {T : Ty} {l : Loc C Γ T} {r : Src C Γ T}
    {P : Prog C Γ Γ'} {ref : SRef C T} {X : Prop} (hl : l.resolveT σ = .ok ref)
    (ht : ref.path.total = true) (hv : ∃ v, r.valueT σ = .ok v)
    (hP : ∀ st, Returns (σ.withStorage st) P ↔ X) :
    Returns σ (.cons (.assign l r) P) ↔ X :=
  (returns_assign hl ht hP).trans (and_iff_right hv)

/-- A word at a location through no array slot is there. -/
theorem find_word (st : Storage C) {p : PrimTy} (r : SRef C (.prim p)) (h : r.path.total = true) :
    ∃ x : p.Denote, st.find r = some (.prim x) := by
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (Storage.find_ne_none_total st r h)
  cases v with | prim x => exact ⟨x, hv⟩

/-- `a + b` evaluates iff it does not overflow. -/
theorem add_ok (σ : State C Γ) (a b : Simple C Γ .uint) (h hq) :
    (∃ v, Src.valueT σ (.val (.binop (q := .uint) .add h hq (.simple a) (.simple b))) =
      .ok v) ↔
      (a.evalT σ).1 + (b.evalT σ).1 < 2 ^ 256 := by
  have ha := (a.evalT σ).2
  have hb := (b.evalT σ).2
  simp only [PrimTy.inRange, decide_eq_true_eq] at ha hb
  show (∃ v, (do
    pure (SVal.prim (← TRes.ofOpt (PrimTy.ofInt? .uint ((a.evalT σ).1 + (b.evalT σ).1)))) :
    TRes _) = .ok v) ↔ _
  simp only [PrimTy.ofInt?]
  split <;> rename_i h <;> simp only [PrimTy.inRange, decide_eq_true_eq] at h
  · exact ⟨fun _ => by omega, fun _ => ⟨_, rfl⟩⟩
  · exact ⟨fun ⟨_, hv⟩ => (by cases hv), fun _ => absurd (by omega) h⟩

/-- The location `m[k]` of a mapping state variable `m` at a parameter `k`. -/
abbrev cell {K : PrimTy} {V : Ty} (m : Name)
    (h : C.rootType m = some (.ref (.mapping K V))) (k : Idx Γ (.val K)) : Loc C Γ V :=
  .index .map (.loc (.root m h)) (.simple (.local k))

/-- `m[k]` goes through no array slot. -/
theorem cell_total {K : PrimTy} {V : Ty} {m : Name}
    {h : C.rootType m = some (.ref (.mapping K V))} (k : K.Denote) :
    ((SRef.ofRoot m h).index .map k).path.total = true := by
  simp only [SRef.index, SRef.append, SRef.ofRoot, Path.append, Path.index, Path.total]

/-- `m₁[k] = v₁; m₂[k] = v₂; m₃[k] = block.timestamp + b; m₄[k] = v₄;`
returns iff the sum does not overflow. -/
theorem returns_stores {σ : State C Γ} {K p₁ p₂ p₄ : PrimTy}
    {m₁ m₂ m₃ m₄ : Name} {h₁ h₂ h₃ h₄} {k : Idx Γ (.val K)} {v₁ : Simple C Γ p₁}
    {v₂ : Simple C Γ p₂} {b : Idx Γ (.val .uint)} {v₄ : Simple C Γ p₄} {ht h hq} :
    Returns σ (.cons (.assign (cell (V := .prim p₁) m₁ h₁ k) (.val (.simple v₁)))
      (.cons (.assign (cell (V := .prim p₂) m₂ h₂ k) (.val (.simple v₂)))
      (.cons (.assign (cell (V := .prim .uint) m₃ h₃ k)
          (.val (.binop (q := .uint) .add h hq (.simple (.env .timestamp ht)) (.simple (.local b)))))
        (.cons (.assign (cell (V := .prim p₄) m₄ h₄ k) (.val (.simple v₄))) .nil)))) ↔
      (σ.tx.timestamp).1 + (TEnv.get b σ.env : PrimTy.uint.Denote).1 < 2 ^ 256 := by
  refine returns_store rfl (cell_total _) ⟨_, rfl⟩ fun s₁ =>
    returns_store rfl (cell_total _) ⟨_, rfl⟩ fun s₂ => ?_
  refine (returns_assign (X := True) rfl (cell_total _) fun s₃ =>
    returns_store rfl (cell_total _) ⟨_, rfl⟩ fun _ => returns_nil _).trans
    ((and_iff_left trivial).trans ?_)
  exact add_ok ((σ.withStorage s₁).withStorage s₂) _ _ h hq

/-- The word a formula reads where the store has one. -/
theorem word_of_find {st : Storage C} {p : PrimTy} {r : SRef C (.prim p)} {x : p.Denote}
    (h : st.find r = some (.prim x)) : st.obs.word (.ref r) = x := by
  rw [Storage.obs_word_ref, SVal.obs_word, ← SVal.find_eq_findM]
  exact congrArg SVal.wordOf h

/-- A word state variable read by a program is the word a formula reads. -/
theorem read_root (σ : State C Γ) {p : PrimTy} (r : Name)
    (h : C.rootType r = some (.prim p)) :
    Val.evalT σ (.read (.root r h)) = .ok (σ.storage.obs.word (.ref (.ofRoot r h))) := by
  obtain ⟨x, hx⟩ := find_word σ.storage (.ofRoot r h) rfl
  rw [word_of_find hx]
  show (do let v ← TRes.ofOpt (σ.storage.find (.ofRoot r h)); pure v.view : TRes _) = _
  rw [hx]; rfl

/-- `m[k]` read by a program is the word a formula reads. -/
theorem read_cell (σ : State C Γ) {K p : PrimTy} (m : Name)
    (h : C.rootType m = some (.ref (.mapping K (.prim p)))) (k : Idx Γ (.val K)) :
    Val.evalT σ (.read (cell m h k)) =
      .ok (σ.storage.obs.word (.ref ((SRef.ofRoot m h).index .map (TEnv.get k σ.env)))) := by
  obtain ⟨x, hx⟩ := find_word σ.storage _ (cell_total (h := h) (TEnv.get k σ.env))
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1
    (Storage.find_ne_none_total σ.storage (SRef.ofRoot m h) rfl)
  rw [word_of_find hx]
  show (do
    TRes.ofOpt ((σ.storage.find (.ofRoot m h)).bind (Storage.inBounds .map (TEnv.get k σ.env)))
    let v ← TRes.ofOpt (σ.storage.find ((SRef.ofRoot m h).index .map (TEnv.get k σ.env)))
    pure v.view : TRes _) = _
  rw [hx, hy]; rfl

/-- `s; P` halts only by a revert where `s` and `P` do. -/
theorem revertOnly_cons {s : Stmt C Γ Γ'} {P : Prog C Γ' Γ''}
    (hs : ∀ σ, (Stmt.run σ s).RevertOnly) (hP : ∀ σ, (Prog.run σ P).RevertOnly) (σ : State C Γ) :
    (Prog.run σ (.cons s P)).RevertOnly := by
  have h : (s.runR σ).RevertOnly := hs σ
  show (TRun.seq s.runR P.runR σ).RevertOnly
  unfold TRun.seq
  revert h
  cases s.runR σ with
  | ok o => exact fun _ => (hP o.st).map' _
  | error e => exact fun h e' he => by cases he; exact h e rfl

/-- A storage `=` halts only by a revert. -/
theorem revertOnly_assign {T : Ty} (l : Loc C Γ T) (r : Src C Γ T) (σ : State C Γ) :
    (Stmt.run σ (.assign l r)).RevertOnly :=
  (Src.valueT_revertOnly σ r).bind fun _ => (Loc.resolveT_revertOnly σ l).bind fun _ =>
    (TRes.RevertOnly.ofOpt _).bind fun _ => TRes.RevertOnly.ok _

end Returns

/-! ## `schedule` -/

/-- `schedule(id, delay, to, value);` -/
def scheduleCall : Fml Timelock [] := dl!{ [ schedule(id, delay, to, value); ] true }
/-- `cancel(id);` -/
def cancelCall : Fml Timelock [] := dl!{ [ cancel(id); ] true }

/-- `requires msg.sender == owner && !queued[id] && !done[id] && minDelay <= delay
&& block.timestamp <= type(uint256).max - delay;` -/
def scheduleRequires : Fml Timelock [.val .uint, .val .uint, .val .uint, .val .uint] :=
  cdlIn![uint se1, uint se2, uint se3, uint se4]{
    msg.sender == owner ∧ queued[se1] = false ∧ done[se1] = false ∧ minDelay <= se2 ∧
      block.timestamp <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - se2 }
/-- `ensures recipient[id] == to && amount[id] == value && readyAt[id] ==
block.timestamp + delay && queued[id];` -/
def scheduleEnsures : Fml Timelock ([] ++ (Olds ++ [.val .uint, .val .uint, .val .uint, .val .uint])) :=
  cdlIn![uint se1, uint se2, uint se3, uint se4, old, oldNet]{
    find(storage, recipient[se1]) = se3 ∧ find(storage, amount[se1]) = se4 ∧
      find(storage, readyAt[se1]) = block.timestamp + se2 ∧ find(storage, queued[se1]) = true }
/-- `assignable recipient[id], amount[id], readyAt[id], queued[id];` -/
def scheduleFrame : Fml Timelock ([] ++ (Olds ++ [.val .uint, .val .uint, .val .uint, .val .uint])) :=
  cdlIn![uint se1, uint se2, uint se3, uint se4, old, oldNet]{
    (∀ uint k; (k != se1 → (find(storage, recipient[k]) = find(old, recipient[k]) ∧
        find(storage, amount[k]) = find(old, amount[k]) ∧
        find(storage, readyAt[k]) = find(old, readyAt[k]) ∧
        find(storage, queued[k]) = find(old, queued[k])))) ∧
      find(storage, owner) = find(old, owner) ∧ find(storage, minDelay) = find(old, minDelay) ∧
      (∀ uint k; find(storage, done[k]) = find(old, done[k])) }

/-- The body of `schedule(id, delay, to, value)` returns exactly where
`scheduleRequires` holds. -/
theorem schedule_returns (σ : State Timelock _) :
    Returns σ (call_part% 2 scheduleCall) ↔ holds σ scheduleRequires := by
  rw [returns_require, returns_require, returns_require, returns_stores]
  simp only [scheduleRequires]
  sol_close_eval
  simp only [CloseS.denote_find, CloseS.denote_storage, CloseS.denote_root, CloseS.denote_at]
  have ho := read_root σ "owner" (C := Timelock) (p := .uint) rfl
  have hd := read_root σ "minDelay" (C := Timelock) (p := .uint) rfl
  have hq := read_cell σ "queued" (C := Timelock) (K := .uint) (p := .bool) rfl
    (.there (.there (.there .here)))
  have he := read_cell σ "done" (C := Timelock) (K := .uint) (p := .bool) rfl
    (.there (.there (.there .here)))
  simp only [Val.evalT.eq_3, Val.evalT.eq_4, ho, hd, hq, he]
  change _ ↔ some _ = some (σ.storage.obs.word (SLoc.ref (SRef.ofRoot "owner" _))) ∧
    some (σ.storage.obs.word (.ref ((SRef.ofRoot "queued" _).index .map
      (TEnv.get (.there (.there (.there .here))) σ.env)))) = _ ∧
    some (σ.storage.obs.word (.ref ((SRef.ofRoot "done" _).index .map
      (TEnv.get (.there (.there (.there .here))) σ.env)))) = _ ∧ _
  generalize σ.storage.obs.word (SLoc.ref (SRef.ofRoot "owner" _)) = o
  generalize σ.storage.obs.word (SLoc.ref (SRef.ofRoot "minDelay" _)) = d
  generalize σ.storage.obs.word (SLoc.ref (SRef.index (SRef.ofRoot "queued" _) _ _)) = q
  generalize σ.storage.obs.word (SLoc.ref (SRef.index (SRef.ofRoot "done" _) _ _)) = e
  refine (and_congr (c := some σ.tx.msgSender = some o) ?_
    (and_congr (c := some q = some false ∧ some e = some false) ?_ (and_congr ?_ ?_))).trans
    (and_congr_right' and_assoc)
  · change Except.ok (decide (σ.tx.msgSender.1 = o.1)) = Except.ok true ↔ _
    simp only [Except.ok.injEq, decide_eq_true_eq, Option.some.injEq]
    exact ⟨Subtype.ext, congrArg _⟩
  · cases q <;> cases e <;> first
      | exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
      | exact ⟨fun h => (nomatch (show Except.ok false = Except.ok true from h)),
          fun h => (nomatch h.1, h.2)⟩
  · change Except.ok (decide (d.1 ≤ (TEnv.get (.there (.there .here)) σ.env : PrimTy.uint.Denote).1)) =
      Except.ok true ↔ some _ = some true
    simp only [Except.ok.injEq, Option.some.injEq]
    exact Iff.rfl
  · have hd := (TEnv.get (.there (.there .here)) σ.env : PrimTy.uint.Denote).2
    have hl : σ.locV (LTy.val PrimTy.uint) (.there (.there .here)) =
      TEnv.get (.there (.there .here)) σ.env := rfl
    simp only [PrimTy.inRange, decide_eq_true_eq] at hd
    rw [hl, if_pos (by omega), Option.bind_some,
      CloseS.uintOf_val (by simp only [Semantics.uintBound]; omega)]
    simp only [Option.some.injEq]
    exact ⟨fun h => decide_eq_true (by omega), fun h => by have := of_decide_eq_true h; omega⟩

/-- `schedule(id, delay, to, value);` halts only by a revert. -/
theorem schedule_revertOnly (σ : State Timelock _) :
    (Prog.run σ (call_part% 2 scheduleCall)).RevertOnly := by
  refine revertOnly_cons (Stmt.run_revertOnly _ rfl) (revertOnly_cons (Stmt.run_revertOnly _ rfl)
    (revertOnly_cons (Stmt.run_revertOnly _ rfl) ?_)) σ
  exact revertOnly_cons (revertOnly_assign _ _) (revertOnly_cons (revertOnly_assign _ _)
    (revertOnly_cons (revertOnly_assign _ _) (revertOnly_cons (revertOnly_assign _ _)
      (Prog.run_revertOnly .nil rfl))))

/-- `[ schedule(id, delay, to, value); ]`: the box contract. -/
theorem schedule_box : FunContract (call_part% 1 scheduleCall) (call_part% 2 scheduleCall)
    scheduleRequires (.and scheduleEnsures scheduleFrame) .box := by
  refine FunContract.ofValid' (args := call_part% 0 scheduleCall) ?_
  unfold scheduleRequires scheduleEnsures scheduleFrame
  sol_auto

/-- **`schedule(id, delay, to, value);` returns** with the four stored fields and
the frame where the owner calls it on an `id` neither queued nor done, `delay`
is at least `minDelay` and `block.timestamp + delay` does not overflow; it
reverts otherwise. -/
theorem schedule_total {Γ : Ctx} : TotalSpec (CallRet.none (Γ := Γ)) (call_part% 2 scheduleCall)
    scheduleRequires scheduleEnsures scheduleFrame where
  normal σ hσ := by
    obtain ⟨o, ho⟩ := (schedule_returns σ).2 hσ
    have hb := schedule_box σ hσ
    change Modality.afterRunTR _ _ ((Prog.run σ _).map _) at hb ⊢
    rw [ho] at hb ⊢
    exact hb
  revert σ hσ := by
    have hr := schedule_revertOnly σ
    show ∃ e, Prog.run σ _ = _ ∧ _
    cases h : Prog.run σ (call_part% 2 scheduleCall) with
    | ok o => exact absurd ((schedule_returns σ).1 ⟨o, h⟩) hσ
    | error e => exact ⟨e, rfl, .inl (hr e h)⟩

/-! ## `cancel` -/

/-- `requires msg.sender == owner && queued[id];` -/
def cancelRequires : Fml Timelock [.val .uint] :=
  cdlIn![uint se1]{ msg.sender == owner ∧ queued[se1] = true }
/-- `ensures !queued[id];` -/
def cancelEnsures : Fml Timelock ([] ++ (Olds ++ [.val .uint])) :=
  cdlIn![uint se1, old, oldNet]{ find(storage, queued[se1]) = false }
/-- `assignable queued[id];`: every other cell and variable is unchanged. -/
def cancelFrame : Fml Timelock ([] ++ (Olds ++ [.val .uint])) :=
  cdlIn![uint se1, old, oldNet]{
    (∀ uint k; (k != se1 → find(storage, queued[k]) = find(old, queued[k]))) ∧
      (∀ uint k; find(storage, recipient[k]) = find(old, recipient[k])) ∧
      (∀ uint k; find(storage, amount[k]) = find(old, amount[k])) ∧
      (∀ uint k; find(storage, readyAt[k]) = find(old, readyAt[k])) ∧
      (∀ uint k; find(storage, done[k]) = find(old, done[k])) ∧
      find(storage, owner) = find(old, owner) ∧ find(storage, minDelay) = find(old, minDelay) }

/-- `⟨ cancel(id); ⟩` where `cancelRequires` holds. -/
theorem cancel_normal : FunContract (call_part% 1 cancelCall) (call_part% 2 cancelCall)
    cancelRequires (.and cancelEnsures cancelFrame) .diamond := by
  refine FunContract.ofValid' (args := call_part% 0 cancelCall) ?_
  unfold cancelRequires cancelEnsures cancelFrame
  sol_symex; sol_close

/-- `[ cancel(id); ] false` where `cancelRequires` fails. -/
theorem cancel_reverts : FunContract (call_part% 1 cancelCall) (call_part% 2 cancelCall)
    (.not cancelRequires) .ff .box := by
  refine FunContract.ofValid' (args := call_part% 0 cancelCall) ?_
  unfold cancelRequires
  sol_symex; sol_close

/-- `cancel(id);` halts only by a revert. -/
theorem cancel_revertOnly (σ : State Timelock _) :
    (Prog.run σ (call_part% 2 cancelCall)).RevertOnly :=
  revertOnly_cons (Stmt.run_revertOnly _ rfl) (revertOnly_cons (Stmt.run_revertOnly _ rfl)
    (revertOnly_cons (revertOnly_assign _ _) (Prog.run_revertOnly .nil rfl))) σ

/-- **`cancel(id);` returns** with `id` no longer queued and no other state variable
or mapping entry changed where the owner calls it on a queued `id`; it reverts otherwise. -/
theorem cancel_total {Γ : Ctx} : TotalSpec (CallRet.none (Γ := Γ)) (call_part% 2 cancelCall)
    cancelRequires cancelEnsures cancelFrame where
  normal σ hσ := cancel_normal σ hσ
  revert σ hσ := by
    have hb := cancel_reverts σ hσ
    have hr := cancel_revertOnly σ
    change Modality.afterRunTR _ _ ((Prog.run σ _).map _) at hb
    show ∃ e, Prog.run σ _ = _ ∧ _
    cases h : Prog.run σ (call_part% 2 cancelCall) with
    | ok o => rw [h] at hb; exact absurd hb.1 (fun hf => hf trivial)
    | error e => exact ⟨e, rfl, .inl (hr e h)⟩

/-! ## A caller -/

/-- `⟨ s ⟩ ψ` and `ψ → ⟨ P ⟩ χ` give `⟨ s; P ⟩ χ`. -/
theorem holds_diamond_cons {C : Contract} {Γ Γ' Γ'' : Ctx} {σ : State C Γ} {s : Stmt C Γ Γ'}
    {P : Prog C Γ' Γ''} {ψ : Fml C Γ'} {χ : Fml C Γ''}
    (h : holds σ (.modal .diamond (.cons s .nil) .nil ψ))
    (h' : ∀ τ, holds τ ψ → holds τ (.modal .diamond P .nil χ)) :
    holds σ (.modal .diamond (.cons s P) .nil χ) := by
  rw [holds_modal_cons_iff] at h ⊢
  revert h
  cases Stmt.runSt σ s with
  | ok τ => exact fun h => ⟨h' τ h.1.1, nofun⟩
  | error e => exact id

/-- `⟨ schedule(id, delay, to, value); ⟩`, by `schedule_total`. -/
theorem schedule_step : ⊨ᶠ dl!{
  ∀ uint value; ∀ uint to; ∀ uint again; ∀ uint delay; ∀ uint id;
    (((msg.sender == owner ∧ queued[id] = false ∧ done[id] = false ∧ minDelay <= delay ∧
      block.timestamp <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - delay) ∧
      minDelay <= again ∧
        block.timestamp <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - again) →
    ⟨ schedule(id, delay, to, value); ⟩
      (msg.sender == owner ∧ queued[id] = true ∧ done[id] = false ∧
      minDelay <= again ∧
        block.timestamp <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - again)) } := by
  total_contract .nonpayable schedule_total
  all_goals (sol_symex; sol_close)

/-- `⟨ cancel(id); ⟩` of what `schedule_step` leaves, by `cancel_total`. -/
theorem cancel_step : ⊨ᶠ dl!{
  ∀ uint value; ∀ uint to; ∀ uint again; ∀ uint delay; ∀ uint id;
    ((msg.sender == owner ∧ queued[id] = true ∧ done[id] = false ∧
      minDelay <= again ∧
        block.timestamp <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - again) →
    ⟨ cancel(id); ⟩
      (msg.sender == owner ∧ queued[id] = false ∧ done[id] = false ∧ minDelay <= again ∧
      block.timestamp <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - again)) } := by
  total_contract .nonpayable cancel_total
  all_goals (sol_symex; sol_close)

/-- `⟨ schedule(id, again, to, value); ⟩` of what `cancel_step` leaves, by
`schedule_total`. -/
theorem reschedule_step : ⊨ᶠ dl!{
  ∀ uint value; ∀ uint to; ∀ uint again; ∀ uint delay; ∀ uint id;
    ((msg.sender == owner ∧ queued[id] = false ∧ done[id] = false ∧ minDelay <= again ∧
      block.timestamp <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - again) →
    ⟨ schedule(id, again, to, value); ⟩
      (readyAt[id] == block.timestamp + again ∧ queued[id] = true)) } := by
  total_contract .nonpayable schedule_total
  all_goals (sol_symex; sol_close)

/-- `scheduleRequires` at `schedule(id, again, to, value)`, in the caller's locals. -/
def requiresAgain : Fml Timelock [.val .uint, .val .uint, .val .uint, .val .uint, .val .uint] :=
  cdlIn![uint value, uint to, uint again, uint delay, uint id]{
    msg.sender == owner ∧ queued[id] = false ∧ done[id] = false ∧ minDelay <= again ∧
      block.timestamp <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - again }

/-- **`schedule(id, delay, to, value); cancel(id);` by the owner returns**, and the
`requires` of `schedule` holds again for `id`, at any delay `again` that is at
least `minDelay` and does not overflow. -/
theorem schedule_cancel_returns : ⊨ᶠ dl!{
  ∀ uint value; ∀ uint to; ∀ uint again; ∀ uint delay; ∀ uint id;
    (((msg.sender == owner ∧ queued[id] = false ∧ done[id] = false ∧ minDelay <= delay ∧
      block.timestamp <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - delay) ∧
      minDelay <= again ∧
        block.timestamp <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - again) →
    ⟨ schedule(id, delay, to, value); cancel(id); ⟩
      (msg.sender == owner ∧ queued[id] = false ∧ done[id] = false ∧ minDelay <= again ∧
      block.timestamp <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - again)) } :=
  fun σ v t a d i h => holds_diamond_cons (schedule_step σ v t a d i h) fun τ hτ =>
    cancel_step τ.glob τ.env.2.2.2.2.1 τ.env.2.2.2.1 τ.env.2.2.1 τ.env.2.1 τ.env.1 hτ

/-- …so `schedule(id, delay, to, value); cancel(id); schedule(id, again, to, value);`
returns, with `id` queued at the new time. -/
theorem schedule_cancel_schedule_returns : ⊨ᶠ dl!{
  ∀ uint value; ∀ uint to; ∀ uint again; ∀ uint delay; ∀ uint id;
    (((msg.sender == owner ∧ queued[id] = false ∧ done[id] = false ∧ minDelay <= delay ∧
      block.timestamp <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - delay) ∧
      minDelay <= again ∧
        block.timestamp <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - again) →
    ⟨ schedule(id, delay, to, value); cancel(id); schedule(id, again, to, value); ⟩
      (readyAt[id] == block.timestamp + again ∧ queued[id] = true)) } :=
  fun σ v t a d i h => holds_diamond_cons (schedule_step σ v t a d i h) fun τ hτ =>
    have h' := cancel_step τ.glob τ.env.2.2.2.2.1 τ.env.2.2.2.1 τ.env.2.2.1 τ.env.2.1 τ.env.1 hτ
    holds_diamond_cons (σ := τ) (ψ := requiresAgain) h' fun ρ hρ =>
      reschedule_step ρ.glob ρ.env.2.2.2.2.1 ρ.env.2.2.2.1 ρ.env.2.2.1 ρ.env.2.1 ρ.env.1 hρ

/-! ## Control: the overflow bound is needed -/

/-- `scheduleRequires` without `block.timestamp <= type(uint256).max - delay`. -/
def scheduleRequiresNoBound : Fml Timelock [.val .uint, .val .uint, .val .uint, .val .uint] :=
  cdlIn![uint se1, uint se2, uint se3, uint se4]{
    msg.sender == owner ∧ queued[se1] = false ∧ done[se1] = false ∧ minDelay <= se2 }

/-- `schedule(0, type(uint256).max, address(0), 0)` at `block.timestamp == 1`, by the
owner of a fresh timelock. -/
def overflowState : State Timelock [.val .uint, .val .uint, .val .uint, .val .uint] :=
  { State.init Timelock with
    env := (uintOfNat 0, uintOfNat 0, uintOfNat (2 ^ 256 - 1), uintOfNat 0, ())
    tx := { timestamp := uintOfNat 1 } }

/-- The weaker `requires` holds there. -/
theorem overflow_requires : holds overflowState scheduleRequiresNoBound := by
  unfold scheduleRequiresNoBound
  refine ⟨rfl, ?_, ?_, rfl⟩
  · exact congrArg some (show (Storage.obs (State.storage overflowState)).word
      (.ref ((SRef.ofRoot "queued" rfl).index .map (uintOfNat 0))) = (false : Bool) by decide +kernel)
  · exact congrArg some (show (Storage.obs (State.storage overflowState)).word
      (.ref ((SRef.ofRoot "done" rfl).index .map (uintOfNat 0))) = (false : Bool) by decide +kernel)

/-- `readyAt[id] = block.timestamp + delay;` overflows: the call reverts. -/
theorem overflow_reverts :
    Prog.run overflowState (call_part% 2 scheduleCall) = .error .revert := by
  have hr := schedule_revertOnly overflowState
  cases h : Prog.run overflowState (call_part% 2 scheduleCall) with
  | error e => rw [hr e h]
  | ok o =>
    have hq := (schedule_returns overflowState).1 ⟨o, h⟩
    have : false = true := Option.some.inj hq.2.2.2.2
    cases this

/-- **Without the overflow bound `schedule` has no total specification**, whatever
its `ensures` and frame. -/
theorem schedule_not_total_without_bound {Γ : Ctx} {ens frame} :
    ¬ TotalSpec (CallRet.none (Γ := Γ)) (call_part% 2 scheduleCall) scheduleRequiresNoBound
      ens frame :=
  TotalSpec.not_of_reverts overflowState overflow_requires ⟨_, overflow_reverts, .inl rfl⟩

/-- info: 'Solidity.Examples.TotalSpecs.Timelock.schedule_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms schedule_total
/-- info: 'Solidity.Examples.TotalSpecs.Timelock.cancel_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cancel_total
/-- info: 'Solidity.Examples.TotalSpecs.Timelock.schedule_cancel_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms schedule_cancel_returns
/-- info: 'Solidity.Examples.TotalSpecs.Timelock.schedule_cancel_schedule_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms schedule_cancel_schedule_returns
/-- info: 'Solidity.Examples.TotalSpecs.Timelock.schedule_not_total_without_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms schedule_not_total_without_bound

end Solidity.Examples.TotalSpecs.Timelock

import Solidity.Examples.Reentrancy.NoLock
import Solidity.Examples.Reentrancy.Locked
import Solidity.Examples.Tactics.CallerModel

/-!
# A mint limit bypassed in the receiver's callback

One account may be issued at most two tokens.  `minted` is the counter
`mint()` checks; `issued` counts the tokens actually issued.  `mint()` hands
control to the receiver, which may call `mint()` again.

**The untrusted call.** `payable(msg.sender).transfer(0)`, read with callbacks
(`TransferSem.withCallback`), stands for the token standard's receive hook
(`onERC721Received`, called by `_safeMint` after the token is issued).  Only
the hand-over of control is modelled, not gas (a real `transfer` forwards too
little to re-enter; the hook's call does not), the hook's arguments or its result.
Token ownership is not modelled either: there are no token identifiers, owners
or balances, and one counter stands for one account.

| Contract | Any callee keeping an invariant | The contract's own entry |
|---|---|---|
| `Late`: counter raised after the call, from the value read before it | refuted, trivial invariant (`late_not_any`) | refuted (`late_not_entries`) |
| `Early`: counter raised before the call | `early_any`, invariant kept (`earlyKeeps_any`) | `early_entries`, `earlyKeeps_entries`, assuming `counted`; refuted without it (`early_not_entries`) |
| `Locked`: `Late` with a lock | `locked_any`, but `mint()` does not keep that invariant (`lockedKeeps_not_any`) | `locked_entries`, `lockedKeeps_entries` |

Without callbacks `Late` keeps the limit (`late_valid`).  The models differ in
what they assume when a callee returns:

* `Early`'s positive results, under both models, assume `Early.counted` there.
  Without it the limit is refuted even for its own entry (`early_not_entries`): the
  model restricts only the outer callee to `mint()`, and the callee of that
  re-entrant `mint()` may leave any state the invariant allows.
* `locked_any` assumes `Locked.lockedInv`, which contains the limit: it bounds
  one `mint()` and does not credit the lock.  A callee keeping `lockedInv` may
  raise `issued` while the lock is held, which the late write of `minted` then
  forgets (`lockedKeeps_not_any`).
* `locked_entries` and `lockedKeeps_entries` assume nothing: the model turns a
  callee away from a guarded entry while the lock is held, and `locked_guards`
  shows that `mint()`'s own `require` does so.
-/

namespace Solidity.Examples.Reentrancy.MintLimit

open Semantics
open Tactics.CallerModel (u execOfRun execOfRunC)

/-! ## The contracts -/

/-- `mint()` raises the counter after the call, from the value read before it. -/
def Late : Contract := contract!{
  uint minted; uint issued;
  function mint() {
    uint n = minted; require(n < 2); issued = issued + 1;
    payable(msg.sender).transfer(0);
    minted = n + 1;
  }
}

/-- `mint()` raises the counter before the call. -/
def Early : Contract := contract!{
  uint minted; uint issued;
  function mint() {
    uint n = minted; require(n < 2);
    minted = n + 1; issued = issued + 1;
    payable(msg.sender).transfer(0);
  }
}

/-- `Late`, with a lock held during the call. -/
def Locked : Contract := contract!{
  uint minted; uint issued; bool locked;
  function mint() {
    require(!locked); locked = true;
    uint n = minted; require(n < 2); issued = issued + 1;
    payable(msg.sender).transfer(0);
    minted = n + 1; locked = false;
  }
}

open scoped Scoped

/-- A box valid under a caller model stays valid with a weaker postcondition. -/
theorem validM_box_imp {C : Contract} {M : CallerModel C} (hM : M ≠ .none) {ts : TransferSem C}
    {pre φ ψ : Fml C []} {P : Prog C [] []}
    (hφ : ∀ τ, holdsR M ts.inv.fml ts.pay τ φ → holdsR M ts.inv.fml ts.pay τ ψ)
    (h : ValidM M ts (.imp pre (.modal .box P .nil φ))) :
    ValidM M ts (.imp pre (.modal .box P .nil ψ)) :=
  (validM_of_ne_none hM).2 fun σ ha o ho =>
    COut.thenFM_mono (fun _ _ _ _ => id) hφ o ((validM_of_ne_none hM).1 h σ ha o ho)

/-! ## The counter raised after the call -/

section LateSec

local instance : InContract := ⟨Late⟩

/-- `Late`'s re-entrant callers: `mint()`, unguarded. -/
def Late.entries : Reentry Late where
  Entry := Unit
  body := fun _ => sol{ mint(); }
  guarded := fun _ => false
  held := fun _ => False

/-- **The limit**: from an exact counter within the limit, `mint()` leaves at
most two tokens issued. -/
def Late.limitF : Fml Late [] := dl!{
  issued == minted ∧ minted <= 2 → [ mint(); ] issued <= 2 }

/-- Without callbacks, `Late`'s `mint();` keeps `issued <= 2`. -/
theorem late_valid : ⊨ᶠ Late.limitF := by
  unfold Late.limitF; sol_prove

end LateSec

/-- `Late`'s storage: `minted`, `issued`. -/
def lateSt (m i : PrimTy.uint.Denote) : Storage Late := .cons (.prim m) (.cons (.prim i) .nil)

/-- The counterexample's start: one token issued and counted. -/
def lateStart : State Late [] :=
  { storage := lateSt (u 1) (u 1), H := [], heap := Heap.empty, env := () }

/-- **One re-entrant `mint()`**, called while the outer one has issued its
token (`issued == 2`) but not counted it (`minted == 1`): it passes the check
and issues a third token.  Its own receiver does nothing. -/
theorem late_reenter : Late.entries.Reach (Invariant.top.fml.stateInv true)
    { lateStart with storage := lateSt (u 1) (u 2) }
    { lateStart with storage := lateSt (u 2) (u 3) } :=
  .tail (.refl _) ⟨(), .inl rfl, {}, _, rfl, rfl,
    .cons (.callBody rfl
      (.cons (execOfRunC rfl rfl) (.cons (execOfRunC rfl rfl) (.cons (execOfRunC rfl rfl)
        (.cons (ExecS.transferResume (st := lateSt (u 1) (u 3)) (nt := []) (sb := u 0)
            rfl rfl (by exact trivial) (by exact trivial))
          (.cons (execOfRunC rfl rfl) .nil)))))) .nil, rfl⟩

/-- **The limit bypassed**: from `lateStart`, the receiver of `mint();` calls
`mint()` once more, and three tokens are issued. -/
theorem late_fails :
    ¬ holdsR (.nonReentrant Late.entries) Invariant.top.fml true lateStart Late.limitF := by
  intro h
  have H := h ?pre _
    (.cons (.callBody rfl
      (.cons (execOfRun rfl rfl) (.cons (execOfRun rfl rfl) (.cons (execOfRun rfl rfl)
        (.cons (ExecSM.transferResume (st := lateSt (u 2) (u 3)) (nt := []) (sb := u 0)
            rfl rfl (by exact trivial) (by exact trivial) (by exact late_reenter))
          (.cons (execOfRun rfl rfl) .nil)))))) .nil)
  have post := H _ ExecFM.nil
  simp only [COut.after, holdsR, holds] at post
  exact absurd post (by with_unfolding_all decide)
  case pre => exact ⟨rfl, by with_unfolding_all exact rfl⟩

/-- **Refuted when the receiver may call only `mint()`.** -/
theorem late_not_entries :
    ¬ ValidM (.nonReentrant Late.entries) (.withCallback .top) Late.limitF :=
  fun h => late_fails (h lateStart)

/-- **Refuted under the any-caller model** (`ValidM.weaken`). -/
theorem late_not_any : ¬ ValidM .any (.withCallback .top) Late.limitF :=
  fun h => late_not_entries (ValidM.weaken (.any _) rfl h)

/-! ## The counter raised before the call -/

section EarlySec

local instance : InContract := ⟨Early⟩

/-- `Early`'s re-entrant callers: `mint()`, unguarded. -/
def Early.entries : Reentry Early where
  Entry := Unit
  body := fun _ => sol{ mint(); }
  guarded := fun _ => false
  held := fun _ => False

/-- The counter is exact and within the limit. -/
def Early.counted : Invariant Early := ⟨dl!{ issued == minted ∧ minted <= 2 }, rfl⟩

/-- `Late.limitF` for `Early`. -/
def Early.limitF : Fml Early [] := dl!{
  issued == minted ∧ minted <= 2 → [ mint(); ] issued <= 2 }

/-- `mint();` keeps `Early.counted`. -/
def Early.keepsF : Fml Early [] := dl!{
  issued == minted ∧ minted <= 2 → [ mint(); ] (issued == minted ∧ minted <= 2) }

/-- A counter exact and within the limit bounds the tokens issued. -/
theorem Early.limit_of_counted : ⊨ᶠ dl!{ issued == minted ∧ minted <= 2 → issued <= 2 } := by
  sol_prove

/-- **`mint();` keeps `counted` against every callee that keeps it.** -/
theorem earlyKeeps_any : ValidM .any (.withCallback Early.counted) Early.keepsF :=
  validM_any.2 (show ValidC Early.counted Early.keepsF by unfold Early.keepsF; sol_prove)

/-- **The limit against every callee that keeps `counted`**, for `mint();`. -/
theorem early_any : ValidM .any (.withCallback Early.counted) Early.limitF :=
  validM_box_imp (M := .any) (by intro h; cases h)
    (fun τ h => by exact Early.limit_of_counted τ h) earlyKeeps_any

end EarlySec

/-- **The limit when the receiver may call only `mint()`** and `counted` holds
when it returns. -/
theorem early_entries :
    ValidM (.nonReentrant Early.entries) (.withCallback Early.counted) Early.limitF :=
  ValidM.weaken (.any _) rfl early_any

/-- `mint();` keeps `counted` when the receiver may call only `mint()` and
`counted` holds when it returns. -/
theorem earlyKeeps_entries :
    ValidM (.nonReentrant Early.entries) (.withCallback Early.counted) Early.keepsF :=
  ValidM.weaken (.any _) rfl earlyKeeps_any

/-- `Early`'s storage: `minted`, `issued`. -/
def earlySt (m i : PrimTy.uint.Denote) : Storage Early := .cons (.prim m) (.cons (.prim i) .nil)

/-- A fresh `Early`: nothing issued. -/
def earlyStart : State Early [] :=
  { storage := earlySt (u 0) (u 0), H := [], heap := Heap.empty, env := () }

/-- **Refuted for its own entry when nothing is assumed on return.**  From
`earlyStart` the outer `mint();` reaches `(minted, issued) = (1, 1)`, one
re-entrant `mint()` reaches `(2, 2)`, and its own callee, which the model does
not restrict, leaves `(2, 3)`. -/
theorem early_not_entries :
    ¬ ValidM (.nonReentrant Early.entries) (.withCallback .top) Early.limitF := by
  intro h
  have reenter : Early.entries.Reach (Invariant.top.fml.stateInv true)
      { earlyStart with storage := earlySt (u 1) (u 1) }
      { earlyStart with storage := earlySt (u 2) (u 3) } :=
    .tail (.refl _) ⟨(), .inl rfl, {}, _, rfl, rfl,
      .cons (.callBody rfl
        (.cons (execOfRunC rfl rfl) (.cons (execOfRunC rfl rfl) (.cons (execOfRunC rfl rfl)
          (.cons (execOfRunC rfl rfl)
            (.cons (ExecS.transferResume (st := earlySt (u 2) (u 3)) (nt := []) (sb := u 0)
              rfl rfl (by exact trivial) (by exact trivial)) .nil)))))) .nil, rfl⟩
  have H := h earlyStart ?pre _
    (.cons (.callBody rfl
      (.cons (execOfRun rfl rfl) (.cons (execOfRun rfl rfl) (.cons (execOfRun rfl rfl)
        (.cons (execOfRun rfl rfl)
          (.cons (ExecSM.transferResume (st := earlySt (u 2) (u 3)) (nt := []) (sb := u 0)
            rfl rfl (by exact trivial) (by exact trivial) (by exact reenter)) .nil)))))) .nil)
  have post := H _ ExecFM.nil
  simp only [COut.after, holdsR, holds] at post
  exact absurd post (by with_unfolding_all decide)
  case pre => exact ⟨rfl, by with_unfolding_all exact rfl⟩

/-! ## The counter raised after the call, with a lock -/

section LockedSec

local instance : InContract := ⟨Locked⟩

/-- `Locked`'s re-entrant callers: `mint()`, guarded by the lock. -/
def Locked.entries : Reentry Locked where
  Entry := Unit
  body := fun _ => sol{ mint(); }
  guarded := fun _ => true
  held := fun st =>
    holds ({ storage := st, H := [], heap := Heap.empty, env := () } : State Locked [])
      dl!{ locked == true }

/-- At most two tokens issued, and the counter exact unless the lock is held. -/
def Locked.lockedInv : Invariant Locked :=
  ⟨dl!{ issued <= 2 ∧ (locked == true ∨ issued == minted) }, rfl⟩

/-- `Late.limitF` for `Locked`. -/
def Locked.limitF : Fml Locked [] := dl!{
  issued == minted ∧ minted <= 2 → [ mint(); ] issued <= 2 }

/-- `mint();` keeps the counter exact and within the limit. -/
def Locked.keepsF : Fml Locked [] := dl!{
  issued == minted ∧ minted <= 2 → [ mint(); ] (issued == minted ∧ minted <= 2) }

/-- `mint();` keeps `Locked.lockedInv`. -/
def Locked.keepsInvF : Fml Locked [] := dl!{
  issued <= 2 ∧ (locked == true ∨ issued == minted) →
    [ mint(); ] (issued <= 2 ∧ (locked == true ∨ issued == minted)) }

/-- **One `mint();` keeps the limit against every callee that keeps `lockedInv`.** -/
theorem locked_any : ValidM .any (.withCallback Locked.lockedInv) Locked.limitF :=
  validM_any.2 (show ValidC Locked.lockedInv Locked.limitF by
    unfold Locked.limitF
    sol_derive
    · sol_leaf; sol_decide
    · refine Proves.openInv ?_
      sol_leaf; sol_close)

/-- A counter exact and within the limit bounds the tokens issued. -/
theorem Locked.limit_of_counted : ⊨ᶠ dl!{ issued == minted ∧ minted <= 2 → issued <= 2 } := by
  sol_prove

/-- Without callbacks, `Locked`'s `mint();` keeps the counter exact and within the limit. -/
theorem lockedKeeps_valid : ⊨ᶠ Locked.keepsF := by
  unfold Locked.keepsF; sol_prove

end LockedSec

/-- `Locked`'s storage: `minted`, `issued`, `locked`. -/
def lockedSt (m i : PrimTy.uint.Denote) (l : Bool) : Storage Locked :=
  .cons (.prim m) (.cons (.prim i) (.cons (.prim l) .nil))

/-- A fresh `Locked`: nothing issued, unlocked. -/
def lockedStart : State Locked [] :=
  { storage := lockedSt (u 0) (u 0) false, H := [], heap := Heap.empty, env := () }

/-- Inside `mint()` from `lockedStart`: the lock held, `n == 0`. -/
def lockedAt (m i : Int) (hm : PrimTy.uint.inRange m = true := by decide)
    (hi : PrimTy.uint.inRange i = true := by decide) : State Locked [.val .uint] :=
  { lockedStart with storage := lockedSt (u m hm) (u i hi) true, env := (u 0, ()) }

/-- **Refuted: `mint();` does not keep `lockedInv` against every callee that
does.**  From `lockedStart`, a callee leaves `minted == 1`, `issued == 2` with
the lock held; `mint()` then writes `minted = 1` and unlocks, two tokens
issued and one counted. -/
theorem lockedKeeps_not_any :
    ¬ ValidM .any (.withCallback Locked.lockedInv) Locked.keepsInvF := by
  intro h
  have H := h lockedStart ?pre _
    (.cons (.callBody rfl
      (.cons (execOfRun (o := ⟨lockedStart, by exact List.prefix_refl _⟩) rfl rfl)
      (.cons (execOfRun (o := ⟨{ lockedStart with storage := lockedSt (u 0) (u 0) true },
          by exact List.prefix_refl _⟩) rfl rfl)
      (.cons (execOfRun (o := ⟨lockedAt 0 0, by exact List.prefix_refl _⟩) rfl rfl)
      (.cons (execOfRun (o := ⟨lockedAt 0 0, by exact List.prefix_refl _⟩) rfl rfl)
      (.cons (execOfRun (o := ⟨lockedAt 0 1, by exact List.prefix_refl _⟩) rfl rfl)
        (.cons (ExecSM.transferResume (st := lockedSt (u 1) (u 2) true) (nt := []) (sb := u 0)
            rfl rfl ?left ?back (by exact trivial))
          (.cons (execOfRun (o := ⟨lockedAt 1 2, by exact List.prefix_refl _⟩) rfl rfl)
            (.cons (execOfRun rfl rfl) .nil))))))))) .nil)
  have post := H _ ExecFM.nil
  simp only [COut.after, holdsR, holds] at post
  · refine post.2 ⟨?_, ?_⟩ <;> with_unfolding_all exact fun h => nomatch h
  case pre => with_unfolding_all exact ⟨rfl, fun h => h.2 rfl⟩
  case left | back => with_unfolding_all exact ⟨rfl, fun h => h.1 rfl⟩

/-- **The lock judgment**: `mint()` never completes while the lock is held. -/
theorem locked_guards (J : StateInv Locked) : Locked.entries.Guards J := by
  intro f _ g g' hh hc
  obtain ⟨tx, o, -, -, hr, -⟩ := hc
  obtain ⟨st, H, heap, env, net, sb, tx0⟩ := g
  cases st with | cons a st => cases st with | cons b st => cases st with | cons c st =>
  cases st; cases c with | prim v =>
  cases v
  · exact absurd hh (by with_unfolding_all exact fun h => nomatch h)
  obtain ⟨o₁, h₁⟩ := Reentrancy.Locked.ExecP.ok_head hr
  generalize hc : (COut.ok o₁ : COut Locked _ []) = c at h₁
  cases h₁ with
  | det _ => revert hc; with_unfolding_all exact fun h => nomatch h
  | callArgs _ => cases hc
  | @callBody _ _ _ _ _ _ _ _ _ _ _ oc ha hb =>
    cases ha
    cases oc with
    | halt _ | violated => cases hc
    | ok o₂ =>
      obtain ⟨o₃, h₃⟩ := Reentrancy.Locked.ExecP.ok_head hb
      have e := ExecS.eq_run h₃ rfl
      revert e; with_unfolding_all exact fun h => nomatch h

/-- **A call whose body pays only where the callee can change nothing runs as
without callbacks**: `ExecPM.eq_run_inert` through one internal call. -/
theorem call_eq_run_inert {C : Contract} {M : CallerModel C} {J : StateInv C}
    {Q : Storage C → Prop} (hM : M.InertAt J Q) (hJ : ∀ x, J.holds x) {f : Name} {Γf : Ctx}
    {body : Prog C [] Γf} (hP : Prog.inertSafe J.pay body = true) {σ : State C []}
    (hL : Prog.LockedAt Q (σ.withEnv (Δ := []) ()) body) {o : COut C σ.H []}
    (h : ExecPM M J σ (.cons (.call (ps := []) (rs := []) f .nil .none body) .nil) o) :
    o = .ofRes (Prog.run σ (.cons (.call (ps := []) (rs := []) f .nil .none body) .nil)) := by
  have key : ∀ {o' : COut C σ.H []},
      ExecSM M J σ (.call (ps := []) (rs := []) f .nil .none body) o' →
        o' = .ofRes (Stmt.runR (.call (ps := []) (rs := []) f .nil .none body) σ) := by
    intro o' h'
    cases h' with
    | det _ => rfl
    | callArgs he => cases he
    | callBody ha hb =>
      cases ha
      cases ExecPM.eq_run_inert hM hJ body hP hL hb
      show _ = COut.ofRes (TRun.callFrom _ _ _ _ _)
      rw [TRun.callFrom_eq]
      exact COut.map_ofRes _ _
  show o = COut.ofRes (TRun.seq
    (Stmt.runR (.call (ps := []) (rs := []) f .nil .none body)) (Prog.runR .nil) σ)
  unfold TRun.seq
  generalize Stmt.runR (.call (ps := []) (rs := []) f .nil .none body) σ = r at key ⊢
  cases h with
  | cons hs hn => cases hn; have e := key hs; cases r <;> cases e; rfl
  | halt hs => have e := key hs; cases r <;> cases e; rfl
  | violated hs => have e := key hs; cases r <;> cases e

/-- `holdsR_box_inert` for a program that is one internal call. -/
theorem holdsR_call_inert {C : Contract} {M : CallerModel C} {I : Invariant C} {pay : Bool}
    {Q : Storage C → Prop} (hM : M.InertAt (I.fml.stateInv pay) Q)
    (hI : ∀ x : State C [], holds x I.fml) {f : Name} {Γf : Ctx} {body : Prog C [] Γf}
    (hP : Prog.inertSafe pay body = true) {σ : State C []}
    (hL : Prog.LockedAt Q (σ.withEnv (Δ := []) ()) body) {φ : Fml C []}
    (hφ : ∀ τ, holdsR M I.fml pay τ φ ↔ holds τ φ)
    (h : holds σ (.modal .box
      (.cons (.call (ps := []) (rs := []) f .nil .none body) .nil) .nil φ)) :
    holdsR M I.fml pay σ
      (.modal .box (.cons (.call (ps := []) (rs := []) f .nil .none body) .nil) .nil φ) := by
  intro o ho
  cases call_eq_run_inert hM hI hP hL ho
  change Modality.box.afterRunTR (holds · φ) (Prog.runFrames σ _ .nil) at h
  cases hr : Prog.run σ (.cons (.call (ps := []) (rs := []) f .nil .none body) .nil) with
  | error e => rwa [Prog.runFrames_error .nil hr, afterRunTR_error] at h
  | ok o =>
    rw [Prog.runFrames_ok .nil hr] at h
    intro o' hf; cases hf
    exact (hφ o.st).2 ((afterRunTR_ok Modality.box (holds · φ) o.st).1 h)

/-- A `require` that passes leaves the storage as it was. -/
theorem require_storage {C : Contract} {Γ : Ctx} {c : Val C Γ .bool} {σ : State C Γ}
    {o : Out C σ.H Γ} (h : Stmt.run σ (.require c) = .ok o) : o.st.storage = σ.storage := by
  change TRun.require c σ = _ at h
  simp only [TRun.require] at h
  obtain ⟨b, -, h⟩ := tbind_ok_inv h
  split at h <;> cases h
  rfl

/-- An assignment that completes wrote some value at its reference (the
verifier's side of `Optimizer`'s `assign_ok`, which examples here may not import). -/
theorem assign_storage {C : Contract} {Γ : Ctx} {T : Ty} {l : Loc C Γ T} {r : Src C Γ T}
    {σ : State C Γ} {o : Out C σ.H Γ} (h : Stmt.run σ (.assign l r) = .ok o) :
    ∃ sv ref, l.resolveT σ = .ok ref ∧ σ.storage.write ref sv = some o.st.storage := by
  change TRun.assign l r σ = _ at h
  simp only [TRun.assign] at h
  obtain ⟨sv, -, h⟩ := tbind_ok_inv h
  obtain ⟨ref, hr, h⟩ := tbind_ok_inv h
  obtain ⟨st, hw, h⟩ := tbind_ok_inv h
  cases h; refine ⟨sv, ref, hr, ?_⟩
  cases hs : σ.storage.write ref sv <;> rw [hs] at hw <;> cases hw
  rfl

/-- A box over `Locked`'s `mint();` that holds without callbacks holds when
the callee may call only `mint()`: the lock is held at the transfer. -/
theorem locked_box {φ : Fml Locked []} {σ : State Locked []}
    (hφ : ∀ τ, holdsR (.nonReentrant Locked.entries) Invariant.top.fml true τ φ ↔ holds τ φ)
    (h : holds σ (.modal .box (Locked.entries.body ()) .nil φ)) :
    holdsR (.nonReentrant Locked.entries) Invariant.top.fml true σ
      (.modal .box (Locked.entries.body ()) .nil φ) := by
  refine holdsR_call_inert (I := .top) (Reentry.inertAt (R := Locked.entries) fun _ => rfl)
    (fun _ => by simp only [Invariant.top, holds]) rfl ?_ hφ h
  refine ⟨fun h => (nomatch h), fun o₁ h₁ => ⟨fun h => (nomatch h), fun o₂ h₂ =>
    ⟨fun h => (nomatch h), fun o₃ h₃ => ⟨fun h => (nomatch h), fun o₄ h₄ =>
      ⟨fun h => (nomatch h), fun o₅ h₅ => ⟨fun _ => ?_, fun _ _ =>
        ⟨fun h => (nomatch h), fun _ _ => ⟨fun h => (nomatch h), fun _ _ => trivial⟩⟩⟩⟩⟩⟩⟩⟩
  injection h₂ with h₂; subst h₂
  injection h₃ with h₃; subst h₃
  obtain ⟨⟨st, H, heap, env, net, sb, tx⟩, e⟩ := o₁
  cases st with | cons a st => cases st with | cons b st => cases st with | cons c st =>
  cases st
  obtain ⟨sv, ref, hr, hw⟩ := assign_storage h₅
  rw [require_storage h₄] at hw
  cases hr; replace hw := Option.some.inj hw
  show Locked.entries.held o₅.st.storage
  rw [← hw]; with_unfolding_all exact rfl

/-- **`mint();` keeps the counter exact and within the limit when the receiver
may call only `mint()`**, no invariant assumed. -/
theorem lockedKeeps_entries :
    ValidM (.nonReentrant Locked.entries) (.withCallback .top) Locked.keepsF :=
  fun σ ha => locked_box (fun _ => Iff.rfl) (lockedKeeps_valid σ ha)

/-- **The limit when the receiver may call only `mint()`**, no invariant assumed. -/
theorem locked_entries :
    ValidM (.nonReentrant Locked.entries) (.withCallback .top) Locked.limitF :=
  validM_box_imp (M := .nonReentrant Locked.entries) (by intro h; cases h)
    (fun τ h => by exact Locked.limit_of_counted τ h) lockedKeeps_entries

/-- **The three contracts compared**: `Late`'s limit fails at `lateStart` and
under both caller models; `Early` keeps the limit and `counted` under both,
against callees that keep `counted`, and fails for its own entry when nothing is
assumed; `Locked` keeps the limit in one `mint();`
against every callee that keeps `lockedInv`, though not `lockedInv` itself, and
keeps the limit and the exact counter against its own entry, assuming nothing. -/
theorem mint_limit :
    (¬ holdsR (.nonReentrant Late.entries) Invariant.top.fml true lateStart Late.limitF ∧
      ¬ ValidM (.nonReentrant Late.entries) (.withCallback .top) Late.limitF ∧
      ¬ ValidM .any (.withCallback .top) Late.limitF) ∧
    (ValidM .any (.withCallback Early.counted) Early.limitF ∧
      ValidM (.nonReentrant Early.entries) (.withCallback Early.counted) Early.limitF ∧
      ValidM .any (.withCallback Early.counted) Early.keepsF ∧
      ValidM (.nonReentrant Early.entries) (.withCallback Early.counted) Early.keepsF ∧
      ¬ ValidM (.nonReentrant Early.entries) (.withCallback .top) Early.limitF) ∧
    ValidM .any (.withCallback Locked.lockedInv) Locked.limitF ∧
    ¬ ValidM .any (.withCallback Locked.lockedInv) Locked.keepsInvF ∧
    ValidM (.nonReentrant Locked.entries) (.withCallback .top) Locked.limitF ∧
    ValidM (.nonReentrant Locked.entries) (.withCallback .top) Locked.keepsF ∧
    ∀ J : StateInv Locked, Locked.entries.Guards J :=
  ⟨⟨late_fails, late_not_entries, late_not_any⟩,
    ⟨early_any, early_entries, earlyKeeps_any, earlyKeeps_entries, early_not_entries⟩,
    locked_any, lockedKeeps_not_any, locked_entries, lockedKeeps_entries, locked_guards⟩

/--
info: 'Solidity.Examples.Reentrancy.MintLimit.mint_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms mint_limit

end Solidity.Examples.Reentrancy.MintLimit

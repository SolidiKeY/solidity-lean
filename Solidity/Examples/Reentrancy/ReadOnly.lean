import Solidity.Examples.Reentrancy.NoLock
import Solidity.Examples.Reentrancy.Locked

/-!
# Read-only reentrancy: a view that is wrong during a callback

`remove()` burns a share, pays for it (`payable(msg.sender).transfer(1)`, a
callee that may call back) and then lowers `assets`.  Outside `remove()` every
share is backed (`assets == shares`), which `backed()` reports.

* `remove_restores`: `remove()` restores the relation when the callee keeps
  the state (`staticOnly`), and when it calls the entries
  (`remove_restores_reentrant`); `remove_completes` runs it to its end.
* `view_wrong`: at an explicit state where control leaves `remove()`, the lock
  is held, the relation fails and `backed()` returns `false`.  The lock guards
  `remove()`, not a function that only reads.
* `guarded_right`: `backedGuarded()` reverts while the lock is held; from any
  state with `assets == shares || locked` (`inv`), when it returns the
  relation holds and the answer is `true`.  It does return when the lock is
  free (`guarded_returns`); `backed()` has no such guarantee (`view_not_right`).
* `removeKeeps`, `viewKeeps`: `remove()` and `backedGuarded()` keep `inv`,
  owed at the callback too, against callees that call these two entries; the
  lock turns both away (`guards`).

**The callee matters.**  `removeKeeps` is false under the any-caller model
(`removeKeeps_not_any`): `inv` allows any `assets` and `shares` while locked,
so a callee that may leave any state in which `inv` holds breaks the relation
that `remove()` ends in.
-/

namespace Solidity.Examples.Reentrancy.ReadOnly

open Semantics
open NoLock (execOfRun)

/-- The pool, with the view and its guarded version. -/
def Pool : Contract := contract!{
  uint assets; uint shares; bool locked;
  function backed() public view returns (bool) { return assets == shares; }
  function backedGuarded() public view returns (bool) { require(!locked); return assets == shares; }
}

local instance : InContract := ⟨Pool⟩

open scoped Scoped

/-! ## The entries and the formulas -/

/-- `remove()` until it pays: the lock is taken and a share is burnt. -/
def beforeCall : Prog Pool [] [] := sol{ require(!locked); locked = true; shares -= 1; }

/-- The payment, where control leaves. -/
def pay : Prog Pool [] [] := sol{ payable(msg.sender).transfer(1); }

/-- `remove()` after the payment. -/
def afterCall : Prog Pool [] [] := sol{ assets -= 1; locked = false; }

/-- `remove()`, under a lock. -/
def remove : Prog Pool [] [] :=
  sol{ require(!locked); locked = true; shares -= 1; payable(msg.sender).transfer(1);
    assets -= 1; locked = false; }

/-- `remove()` is its three parts, in order. -/
theorem remove_parts : remove = beforeCall.join (pay.join afterCall) := rfl

/-- **The relation** outside `remove()`: every share is backed by an asset. -/
def relation : Fml Pool [] := dl!{ assets == shares }

/-- The relation, or the lock is held. -/
def inv : Invariant Pool := ⟨dl!{ assets == shares ∨ locked == true }, rfl⟩

/-- The lock is held in a storage. -/
def held (st : Storage Pool) : Prop :=
  holds ({ storage := st, H := [], heap := Heap.empty, env := () } : State Pool [])
    dl!{ locked == true }

/-- The entries that `entries` lets a callee call.  `backed()` is left out: it
takes no lock, and `view_wrong` runs it on its own. -/
inductive Entry where
  | remove
  | backedGuarded

/-- The re-entrant callers: `remove()` and the guarded view, both turned away
by a held lock (`guards`). -/
def entries : Reentry Pool where
  Entry := Entry
  body
    | .remove => remove
    | .backedGuarded => sol{ backedGuarded(); }
  guarded := fun _ => true
  held := held

/-- `remove()` takes the relation to the relation. -/
def restoresF : Fml Pool [] := dl!{
  assets == shares →
    [ require(!locked); locked = true; shares -= 1; payable(msg.sender).transfer(1);
      assets -= 1; locked = false; ] assets == shares }

/-- `remove()` keeps `inv`. -/
def removeKeepsF : Fml Pool [] := dl!{
  assets == shares ∨ locked == true →
    [ require(!locked); locked = true; shares -= 1; payable(msg.sender).transfer(1);
      assets -= 1; locked = false; ] (assets == shares ∨ locked == true) }

/-- `backedGuarded()` keeps `inv`. -/
def viewKeepsF : Fml Pool [] := dl!{
  assets == shares ∨ locked == true →
    [ backedGuarded(); ] (assets == shares ∨ locked == true) }

/-- The formulas' relation, invariant and programs are those defined above. -/
theorem formulas_body :
    restoresF = .imp relation (.modal .box remove .nil relation) ∧
    removeKeepsF = .imp inv.fml (.modal .box (entries.body .remove) .nil inv.fml) ∧
    viewKeepsF = .imp inv.fml (.modal .box (entries.body .backedGuarded) .nil inv.fml) :=
  ⟨rfl, rfl, rfl⟩

/-! ## The runs without callbacks -/

/-- `restoresF` without callbacks. -/
theorem restores_valid : ⊨ᶠ dl!{
    assets == shares →
      [ require(!locked); locked = true; shares -= 1; payable(msg.sender).transfer(1);
        assets -= 1; locked = false; ] assets == shares } := by
  sol_symex
  sol_close

/-- `removeKeepsF` without callbacks. -/
theorem removeKeeps_valid : ⊨ᶠ dl!{
    assets == shares ∨ locked == true →
      [ require(!locked); locked = true; shares -= 1; payable(msg.sender).transfer(1);
        assets -= 1; locked = false; ] (assets == shares ∨ locked == true) } := by
  sol_symex
  sol_close

/-- `viewKeepsF` without callbacks. -/
theorem viewKeeps_valid : ⊨ᶠ dl!{
    assets == shares ∨ locked == true →
      [ backedGuarded(); ] (assets == shares ∨ locked == true) } := by
  sol_symex
  sol_close

/-- **The guarded view is right whenever it returns**: from every state that
meets `inv`, the relation holds and the answer is `true`. -/
theorem guarded_right : ⊨ᶠ dl!{
    assets == shares ∨ locked == true →
      [ bool ok = backedGuarded(); ] (assets == shares ∧ ok == true) } := by
  sol_symex
  sol_close

/-- The guarded view returns `true` when the relation holds and the lock is
free: `guarded_right` is not vacuous. -/
theorem guarded_returns : ⊨ᶠ dl!{
    assets == shares ∧ locked == false → ⟨ bool ok = backedGuarded(); ⟩ ok == true } := by
  sol_symex
  sol_close

/-! ## An inert callee, with an invariant owed at the callback

`holdsR_box_inert` (`Theory/CallerModel/Static.lean`) asks for an invariant
that always holds.  Here it need only hold where `Q` does, and `Q` holds at
each transfer (`Prog.LockedAt`). -/

section Inert

variable {C : Contract} {M : CallerModel C} {J : StateInv C} {Q : Storage C → Prop}

/-- The trivial invariant, paying as `J` does. -/
abbrev free (J : StateInv C) : StateInv C := Invariant.top.fml.stateInv J.pay

/-- The trivial invariant holds. -/
theorem holds_top (x : State C []) : holds x Invariant.top.fml := by
  simp only [Invariant.top, holds]

/-- A statement's run under an inert callee is one under a callee that only
reads, with nothing owed. -/
theorem stmt_static (hM : M.InertAt J Q)
    (hJ : ∀ {Γ : Ctx} (x : State C Γ), Q x.storage → J.at x) {Γ Γ' : Ctx} (s : Stmt C Γ Γ')
    (hs : (s.isTransfer || !s.callsBack J.pay) = true) {σ : State C Γ}
    (hQ : s.isTransfer = true → Q σ.storage) {o : COut C σ.H Γ'} (h : ExecSM M J σ s o) :
    ExecSM .staticOnly (free J) σ s o := by
  cases hc : s.callsBack J.pay with
  | false =>
    rw [ExecS.eq_run (ExecSM.toExecS h) hc]
    refine (Stmt.execM_run .staticOnly (free J) s σ).resolve_right fun hv => ?_
    have e := ExecS.eq_run (ExecSM.toExecS hv) hc
    revert e
    cases s.run σ <;> exact fun e => nomatch e
  | true =>
    rw [hc] at hs
    cases s <;> simp only [Stmt.isTransfer, Bool.not_true, Bool.or_false,
      Bool.false_eq_true] at hs
    cases h with
    | det hf => exact .det hf
    | transferHalt hp he => exact .transferHalt hp he
    | transferViolated _ ht hv =>
      exact absurd (hJ _ (by rw [TRun.transfer_storage ht]; exact hQ rfl)) hv
    | transferResume hp ht _ _ hA =>
      exact .transferResume hp ht (holds_top _) (holds_top _)
        (hM _ _ _ _ (by rw [TRun.transfer_storage ht]; exact hQ rfl) hA)

/-- The same, for a program. -/
theorem prog_static (hM : M.InertAt J Q)
    (hJ : ∀ {Γ : Ctx} (x : State C Γ), Q x.storage → J.at x) :
    {Γ Γ' : Ctx} → (P : Prog C Γ Γ') → Prog.inertSafe J.pay P = true →
      ∀ {σ : State C Γ} {o : COut C σ.H Γ'}, Prog.LockedAt Q σ P →
        ExecPM M J σ P o → ExecPM .staticOnly (free J) σ P o
  | _, _, .nil, _, _, _, _, h => by cases h; exact .nil
  | _, _, .cons s P, hs, σ, _, hL, h => by
    have hs' : ((s.isTransfer || !s.callsBack J.pay) && Prog.inertSafe J.pay P) = true := hs
    rw [Bool.and_eq_true] at hs'
    cases h with
    | @cons _ _ _ _ _ _ o₁ _ h₁ hP =>
      have h₁' := stmt_static hM hJ s hs'.1 hL.1 h₁
      refine .cons h₁' (prog_static hM hJ P hs'.2 (hL.2 o₁ ?_) hP)
      have e := Stmt.eq_run_inert (M := .staticOnly) (J := free J) (Q := fun _ => True)
        (CallerModel.inert_staticOnly (free J) fun _ => True) holds_top s hs'.1
        (fun _ => trivial) h₁'
      revert e
      cases Stmt.run σ s with
      | error _ => exact fun e => nomatch e
      | ok _ => intro e; cases e; rfl
    | halt h₁ => exact .halt (stmt_static hM hJ s hs'.1 hL.1 h₁)
    | violated h₁ => exact .violated (stmt_static hM hJ s hs'.1 hL.1 h₁)

/-- **`holdsR_box_inert` for an invariant that holds where `Q` does.** -/
theorem box_inert {I : Invariant C} {pay : Bool} (hM : M.InertAt (I.fml.stateInv pay) Q)
    (hI : ∀ {Γ : Ctx} (x : State C Γ), Q x.storage → (I.fml.stateInv pay).at x) {Γ Γ₁ : Ctx}
    {σ : State C Γ} {P : Prog C Γ Γ₁} (hP : Prog.inertSafe pay P = true)
    (hL : Prog.LockedAt Q σ P) {φ : Fml C Γ₁}
    (hφ : ∀ (M : CallerModel C) I τ, holdsR M I pay τ φ ↔ holds τ φ)
    (h : holds σ (.modal .box P .nil φ)) : holdsR M I.fml pay σ (.modal .box P .nil φ) := by
  intro o ho
  have H := holdsR_box_inert (I := .top) (CallerModel.inert_staticOnly _ fun _ => True) holds_top
    hP (Prog.lockedAt_true _ _) (hφ _ _) h o (prog_static hM hI P hP hL ho)
  cases o with
  | ok o => intro o' hf; cases hf; exact (hφ _ _ _).2 ((hφ _ _ _).1 (H _ .nil))
  | halt _ => exact H
  | violated => exact H

/-- A prefix that calls nobody back asks nothing of the lock. -/
theorem lockedAt_join : {Γ Δ Ε : Ctx} → {σ : State C Γ} → (P : Prog C Γ Δ) → {R : Prog C Δ Ε} →
    P.callsBack true = false → (∀ o, Prog.run σ P = .ok o → Prog.LockedAt Q o.st R) →
    Prog.LockedAt Q σ (P.join R)
  | _, _, _, σ, .nil, _, _, h => h ⟨σ, List.prefix_refl _⟩ rfl
  | _, _, _, σ, .cons s P, _, hc, h => by
    rw [Prog.callsBack_cons, Bool.or_eq_false_iff] at hc
    refine ⟨fun ht => ?_, fun o₁ h₁ => lockedAt_join P hc.2 fun o ho =>
      h ⟨o.st, o₁.ext.trans o.ext⟩ (by rw [Prog.run_cons_ok h₁, ho]; rfl)⟩
    have hc₁ := hc.1
    cases s <;> first | (cases ht; done) | cases hc₁

end Inert

/-! ## `remove()` -/

/-- A held lock gives `inv`. -/
theorem inv_of_held {Γ : Ctx} (x : State Pool Γ) (h : held x.storage) :
    (inv.fml.stateInv true).at x := fun hn => hn.2 h

/-- The lock is held once `remove()` is about to pay. -/
theorem beforeCall_locked : ⊨ᶠ dl!{
    [ require(!locked); locked = true; shares -= 1; ] locked == true } := by
  sol_symex
  sol_close

/-- `remove()` holds the lock where it pays. -/
theorem remove_lockedAt (σ : State Pool []) : Prog.LockedAt held σ remove := by
  rw [remove_parts]
  refine lockedAt_join beforeCall rfl fun o hr => ⟨fun _ => ?_, fun _ _ =>
    lockedAt_join afterCall (R := .nil) rfl fun _ _ => trivial⟩
  have h := beforeCall_locked σ
  change Modality.box.afterRunTR _ (Prog.runFrames σ beforeCall .nil) at h
  rw [Prog.runFrames_ok .nil hr] at h
  exact (afterRunTR_ok Modality.box (holds · dl!{ locked == true }) o.st).1 h

/-- `remove()` restores the relation against callees that call the entries. -/
theorem remove_restores_reentrant :
    ValidM (.nonReentrant entries) (.withCallback inv) restoresF := fun σ h =>
  box_inert (Reentry.inertAt fun _ => rfl) inv_of_held rfl (remove_lockedAt σ)
    (fun _ _ _ => Iff.rfl) (restores_valid σ h)

/-- **`remove()` restores the relation when the callee keeps the state**; the
callee is owed `inv`, which the held lock gives. -/
theorem remove_restores : ValidM .staticOnly (.withCallback inv) restoresF :=
  ValidM.weaken (.staticNr entries) rfl remove_restores_reentrant

/-- **`remove()` keeps `inv`** against callees that call the entries. -/
theorem removeKeeps : ValidM (.nonReentrant entries) (.withCallback inv) removeKeepsF :=
  fun σ h => box_inert (Reentry.inertAt fun _ => rfl) inv_of_held rfl (remove_lockedAt σ)
    (fun _ _ _ => Iff.rfl) (removeKeeps_valid σ h)

/-- **`backedGuarded()` keeps `inv`** against every callee: it calls nobody back. -/
theorem viewKeeps_any : ValidM .any (.withCallback inv) viewKeepsF :=
  validM_any.2 fun σ => (holdsC_iff_holds _ rfl σ).2 (viewKeeps_valid σ)

/-- `viewKeeps_any` against callees that call the entries. -/
theorem viewKeeps : ValidM (.nonReentrant entries) (.withCallback inv) viewKeepsF :=
  ValidM.weaken (.any _) rfl viewKeeps_any

/-- **The lock judgment**: neither entry completes while the lock is held. -/
theorem guards (J : StateInv Pool) : entries.Guards J := by
  intro f _ g g' hh hc
  obtain ⟨tx, o, -, -, hr, -⟩ := hc
  obtain ⟨st, H, heap, env, net, sb, tx0⟩ := g
  cases st with
  | cons a rest =>
    cases rest with
    | cons b rest =>
      cases rest with
      | cons c rest =>
        cases rest
        cases c with
        | prim v =>
          cases v
          · exact absurd hh (by with_unfolding_all exact fun h => nomatch h)
          · cases f with
            | remove =>
              obtain ⟨o₁, h₁⟩ := Locked.ExecP.ok_head hr
              have e := ExecS.eq_run h₁ rfl
              revert e
              with_unfolding_all exact fun h => nomatch h
            | backedGuarded =>
              have e := ExecP.eq_run hr rfl
              revert e
              with_unfolding_all exact fun h => nomatch h

/-! ## Explicit states -/

/-- `Pool`'s storage: `assets`, `shares`, `locked`. -/
def poolSt (a s : Int) (l : Bool) (ha : PrimTy.uint.inRange a = true := by decide)
    (hs : PrimTy.uint.inRange s = true := by decide) : Storage Pool :=
  .cons (.prim ⟨a, ha⟩) (.cons (.prim ⟨s, hs⟩) (.cons (.prim l) .nil))

/-- Two assets, two shares, unlocked, two wei in funds; the sender is `1`. -/
def start : State Pool [] :=
  { storage := poolSt 2 2 false, H := [], heap := Heap.empty, env := (),
    selfBalance := ⟨2, by decide⟩, tx := { msgSender := ⟨1, by decide⟩ } }

/-- Where control leaves `remove()` from `start`: the lock held, a share burnt,
a wei paid. -/
def away : State Pool [] :=
  { start with storage := poolSt 2 1 true, net := [(⟨1, by decide⟩, -1)],
               selfBalance := ⟨1, by decide⟩ }

/-- Where `remove()` ends when the callee only reads. -/
def done : State Pool [] := { away with storage := poolSt 1 1 false }

/-- `remove()` leaves for the callee in `away`. -/
theorem start_away : ∃ e, Prog.run start (beforeCall.join pay) = .ok ⟨away, e⟩ :=
  ⟨List.prefix_refl _, by with_unfolding_all rfl⟩

/-- `backed()` returns `false` wherever the relation fails. -/
theorem backed_false : ⊨ᶠ dl!{
    ¬ assets == shares → ⟨ bool ok = backed(); ⟩ ok == false } := by
  sol_symex
  sol_close

/-- **The view is wrong where control leaves.**  From `start`, where the
relation holds, `remove()` pays in `away` (`start_away`).  There the lock is
held, the relation fails, and a call from the callee (`Reentry.frame`, any
transaction) to `backed()` returns `false`; one to `backedGuarded()` reverts. -/
theorem view_wrong :
    holds start relation ∧ held away.storage ∧ ¬ holds away relation ∧
    (∀ tx, holds (Reentry.frame away tx) dl!{ ⟨ bool ok = backed(); ⟩ ok == false }) ∧
    ∀ tx, Prog.run (Reentry.frame away tx) (entries.body .backedGuarded) = .error .revert := by
  have hn : ¬ holds away relation := by with_unfolding_all exact fun h => nomatch h
  refine ⟨?_, ?_, hn, fun tx => backed_false _ hn, fun tx => ?_⟩
  · with_unfolding_all exact rfl
  · with_unfolding_all exact rfl
  · with_unfolding_all rfl

/-- **`remove()` completes** from `start` when the callee only reads, and ends
in the relation: `remove_restores` is not vacuous. -/
theorem remove_completes : ∃ e,
    ExecPM .staticOnly (inv.fml.stateInv true) start remove (.ok ⟨done, e⟩) ∧
      holds done relation := by
  have hr : holds start relation := view_wrong.1
  refine ⟨List.prefix_refl _, ?_, by with_unfolding_all exact rfl⟩
  have h := (Prog.execM_run .staticOnly (inv.fml.stateInv true) remove start).resolve_right
    fun hv => remove_restores start hr _ hv
  have e : Prog.run start remove = .ok ⟨done, List.prefix_refl _⟩ := by with_unfolding_all rfl
  rwa [e] at h

/-- `guarded_right` fails for `backed()`. -/
theorem view_not_right : ¬ Fml.Valid (dl!{
    assets == shares ∨ locked == true → [ bool ok = backed(); ] ok == true } : Fml Pool []) := by
  sol_refute

/-- **Control: `remove()` does not keep `inv` against any callee.**  One that
leaves five assets, three shares and the lock held keeps `inv`; `remove()`
then ends unlocked with four assets and three shares. -/
theorem removeKeeps_not_any : ¬ ValidM .any (.withCallback inv) removeKeepsF := by
  intro h
  have H := h start (by with_unfolding_all exact fun hn => hn.1 rfl) _
    (.cons (execOfRun rfl rfl)
      (.cons (execOfRun rfl rfl)
        (.cons (execOfRun rfl rfl)
          (.cons (ExecSM.transferResume (st := poolSt 5 3 true) (nt := away.net)
              (sb := away.selfBalance) rfl rfl
              (inv_of_held away view_wrong.2.1)
              (inv_of_held { away with storage := poolSt 5 3 true }
                (by with_unfolding_all exact rfl)) trivial)
            (.cons (execOfRun rfl rfl) (.cons (execOfRun rfl rfl) .nil))))))
  have replayPost := H _ ExecFM.nil
  simp only [COut.after, holdsR, holds] at replayPost
  exact absurd replayPost (by with_unfolding_all decide)

/-- **The example**: the theorems above, together. -/
theorem read_only_reentrancy :
    ValidM .staticOnly (.withCallback inv) restoresF ∧
    ValidM (.nonReentrant entries) (.withCallback inv) restoresF ∧
    (∃ e, ExecPM .staticOnly (inv.fml.stateInv true) start remove (.ok ⟨done, e⟩)) ∧
    (∃ e, Prog.run start (beforeCall.join pay) = .ok ⟨away, e⟩) ∧
    (holds start relation ∧ held away.storage ∧ ¬ holds away relation ∧
      (∀ tx, holds (Reentry.frame away tx) dl!{ ⟨ bool ok = backed(); ⟩ ok == false }) ∧
      ∀ tx, Prog.run (Reentry.frame away tx) (entries.body .backedGuarded) = .error .revert) ∧
    Fml.Valid (dl!{ assets == shares ∨ locked == true →
      [ bool ok = backedGuarded(); ] (assets == shares ∧ ok == true) } : Fml Pool []) ∧
    Fml.Valid (dl!{ assets == shares ∧ locked == false →
      ⟨ bool ok = backedGuarded(); ⟩ ok == true } : Fml Pool []) ∧
    ¬ Fml.Valid (dl!{ assets == shares ∨ locked == true →
      [ bool ok = backed(); ] ok == true } : Fml Pool []) ∧
    ValidM (.nonReentrant entries) (.withCallback inv) removeKeepsF ∧
    ValidM (.nonReentrant entries) (.withCallback inv) viewKeepsF ∧
    (∀ J : StateInv Pool, entries.Guards J) ∧
    ¬ ValidM .any (.withCallback inv) removeKeepsF :=
  ⟨remove_restores, remove_restores_reentrant, remove_completes.imp fun _ h => h.1, start_away,
    view_wrong, guarded_right, guarded_returns, view_not_right, removeKeeps, viewKeeps, guards,
    removeKeeps_not_any⟩

end Solidity.Examples.Reentrancy.ReadOnly

/-- info: 'Solidity.Examples.Reentrancy.ReadOnly.read_only_reentrancy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Solidity.Examples.Reentrancy.ReadOnly.read_only_reentrancy

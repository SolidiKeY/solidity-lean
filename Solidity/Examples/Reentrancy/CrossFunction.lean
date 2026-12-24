import Solidity.Examples.Reentrancy.Locked
import Solidity.Examples.Reentrancy.NoLock

/-!
# Cross-function re-entrancy: a lock on one function does not protect another

`withdraw()` pays the caller's credit before it clears it; `move()` hands the
caller's credit to a second account.  `withdraw()` checks and sets a lock.  The
claim `onceF`: a credit `withdraw()` pays out is used once, so afterwards the
caller has none and the second account, if it is not the caller, has what it had.

* **Partial lock**: `move()` does not check the lock.  `Partial.entries` marks
  only `withdraw()` guarded, and `Reentry.Guards` asks nothing of an unguarded
  entry.  With both entries marked guarded (`Partial.claimed`), `Reentry.Guards`
  fails, by `move()` (`Partial.not_all_guarded`).  A callback that enters
  `move()` refutes `onceF` (`Partial.once_fails`).
* **Full lock** (`Full.entries`: both check it).  The entries satisfy
  `Reentry.Guards` (`Full.guards`), callbacks into them change nothing while
  the lock is held (`Full.reachAny_eq`), and the same `onceF` holds under
  callers restricted to the entries (`Full.once`).
* **Any caller**: the lock does not suffice.  `onceF` fails when a callee may
  leave any state that keeps an invariant, whichever invariant is owed at the
  call (`once_not_any`).  `onceF` does not assume the invariant before
  `withdraw()`, and nothing is claimed here for formulas that do.
-/

namespace Solidity.Examples.Reentrancy.CrossFunction

open Semantics
open scoped Scoped

/-- The lock, the account `move()` hands a credit to, the credits. -/
def Bank : Contract := contract!{ bool locked; address second; mapping(address => uint) credit; }

local instance : InContract := ⟨Bank⟩

inductive Entry where
  | withdraw
  | move
deriving DecidableEq

/-- `withdraw()`: the external call comes before the credit is cleared. -/
def withdraw : Prog Bank [] [] :=
  sol{ require(!locked); locked = true; payable(msg.sender).transfer(credit[msg.sender]);
    credit[msg.sender] = 0; locked = false; }

/-- `move()` without the lock check. -/
def moveOpen : Prog Bank [] [] :=
  sol{ credit[second] = credit[second] + credit[msg.sender]; credit[msg.sender] = 0; }

/-- `move()` with the lock check. -/
def moveLocked : Prog Bank [] [] :=
  sol{ require(!locked); credit[second] = credit[second] + credit[msg.sender];
    credit[msg.sender] = 0; }

/-- The lock is held: `locked == true`. -/
def held (st : Storage Bank) : Prop :=
  holds ({ storage := st, H := [], heap := Heap.empty, env := () } : State Bank [])
    dl!{ locked == true }

/-- The partial lock's entries: only `withdraw()` is guarded. -/
def Partial.entries : Reentry Bank where
  Entry := Entry
  body
    | .withdraw => withdraw
    | .move => moveOpen
  guarded
    | .withdraw => true
    | .move => false
  held := held

/-- The partial lock's entries, `move()` claimed guarded too. -/
def Partial.claimed : Reentry Bank := { Partial.entries with guarded := fun _ => true }

/-- The full lock's entries, both guarded. -/
def Full.entries : Reentry Bank where
  Entry := Entry
  body
    | .withdraw => withdraw
    | .move => moveLocked
  guarded := fun _ => true
  held := held

/-- **The credit is used once**: after `withdraw()` the caller has no credit and
the second account, if another, has the credit it had. -/
def onceF : Fml Bank [] := dl!{
  credit[second] == v ∧ second != msg.sender →
    [ require(!locked); locked = true; payable(msg.sender).transfer(credit[msg.sender]);
      credit[msg.sender] = 0; locked = false; ]
      (credit[msg.sender] == 0 ∧ credit[second] == v) }

/-- `onceF`'s program is `withdraw()`, the body both locks share, with `v` in scope. -/
theorem onceF_body : ∃ x a φ, onceF =
    .all x .uint (.imp a (.modal .box (withdraw.wk (.drop .refl)).2.2 .nil φ)) :=
  ⟨_, _, _, rfl⟩

/-- `onceF` without callbacks. -/
theorem once_valid : ⊨ᶠ dl!{
    credit[second] == v ∧ second != msg.sender →
      [ require(!locked); locked = true; payable(msg.sender).transfer(credit[msg.sender]);
        credit[msg.sender] = 0; locked = false; ]
        (credit[msg.sender] == 0 ∧ credit[second] == v) } := by
  sol_symex
  sol_close

/-! ## Concrete states -/

/-- Storage: the lock `l`, second account `9`, credit `a` of account `7` and
`b` of account `9`. -/
def bankSt (l : Bool) (a b : Nat) : Storage Bank :=
  .cons (.prim l) (.cons (.prim (uintOfNat 9))
    (.cons (.map (.cons (uintOfNat 7) (.prim (uintOfNat a)) (.cons (uintOfNat 9)
      (.prim (uintOfNat b)) .nil)) (.prim (uintOfNat 0))) .nil))

/-- Account `7` calls the contract, at address `1` with funds `10`. -/
def start (l : Bool) (a b : Nat) : State Bank [] :=
  { storage := bankSt l a b, H := [], heap := Heap.empty, env := (), selfBalance := uintOfNat 10,
    tx := { msgSender := uintOfNat 7, selfAddress := uintOfNat 1 } }

/-- The credit `1` of account `7` paid out, the credits being `a` and `b`. -/
def paid (a b : Nat) : State Bank [] :=
  { start true a b with net := [(uintOfNat 7, -1)], selfBalance := uintOfNat 9 }

/-- **`move()` without the check completes while the lock is held**, and hands
the credit already paid out to the second account. -/
theorem move_call (J : StateInv Bank) :
    Partial.entries.Call J .move (paid 1 0) (paid 0 1) :=
  ⟨(paid 1 0).tx, ⟨paid 0 1, List.prefix_refl []⟩, rfl, rfl,
    by
      have h : Prog.run (Reentry.frame (paid 1 0) (paid 1 0).tx) moveOpen =
          .ok ⟨paid 0 1, List.prefix_refl []⟩ := by with_unfolding_all rfl
      have := ExecP.of_run (J := J) (τ := Reentry.frame (paid 1 0) (paid 1 0).tx)
        (P := moveOpen) rfl
      rwa [h] at this, rfl⟩

/-! ## What `onceF` says of one call -/

section OneCall

variable {M : CallerModel Bank} {I : Invariant Bank}

/-- `σ` with `onceF`'s `v` bound to `b`. -/
def withV (b : Nat) (σ : State Bank []) : State Bank [.val .uint] :=
  σ.push (t := .val .uint) (uintOfNat b)

/-- The second account is not the caller. -/
theorem second_ne : uintOfNat 9 ≠ uintOfNat 7 := by decide

/-- `onceF` obliges the invariant where `withdraw()` hands over control. -/
theorem once_exit (b : Nat)
    (h : holdsR M I.fml true (start false 1 b) onceF) : (I.fml.stateInv true).at (paid 1 b) := by
  refine Classical.byContradiction fun hv => h (uintOfNat b)
    ⟨by with_unfolding_all rfl,
      fun e => by with_unfolding_all exact second_ne (Option.some.inj e)⟩ .violated ?_
  refine .cons (o₁ := ⟨withV b (start false 1 b), List.prefix_refl []⟩) (o := .violated) ?_ ?_
  · exact NoLock.execOfRun rfl (by with_unfolding_all rfl)
  refine .cons (o₁ := ⟨withV b (start true 1 b), List.prefix_refl []⟩) (o := .violated) ?_ ?_
  · exact NoLock.execOfRun rfl (by with_unfolding_all rfl)
  exact .violated (.transferViolated (o₁ := ⟨withV b (paid 1 b), List.prefix_refl []⟩) rfl
    (by with_unfolding_all rfl) hv)

/-- `onceF` bounds what a callee may leave: from a second credit `b`, no
state with another second credit `b'`. -/
theorem once_resume (b a b' : Nat) (h : holdsR M I.fml true (start false 1 b) onceF)
    (hJ : (I.fml.stateInv true).at (paid a b'))
    (hA : M.Allows (I.fml.stateInv true) (withV b (paid 1 b)) (paid a b').storage (paid a b').net
      (paid a b').selfBalance) : uintOfNat b' = uintOfNat b := by
  let done : Out Bank [] [.val .uint] :=
    ⟨withV b { paid 0 b' with storage := bankSt false 0 b' }, List.prefix_refl []⟩
  have H := h (uintOfNat b)
    ⟨by with_unfolding_all rfl,
      fun e => by with_unfolding_all exact second_ne (Option.some.inj e)⟩ (.ok done) (by
      refine .cons (o₁ := ⟨withV b (start false 1 b), List.prefix_refl []⟩) (o := .ok done) ?_ ?_
      · exact NoLock.execOfRun rfl (by with_unfolding_all rfl)
      refine .cons (o₁ := ⟨withV b (start true 1 b), List.prefix_refl []⟩) (o := .ok done) ?_ ?_
      · exact NoLock.execOfRun rfl (by with_unfolding_all rfl)
      refine .cons (o₁ := ⟨withV b (paid a b'), List.prefix_refl []⟩) (o := .ok done)
        (.transferResume (o₁ := ⟨withV b (paid 1 b), List.prefix_refl []⟩) rfl
          (by with_unfolding_all rfl) (once_exit b h) hJ hA) ?_
      refine .cons (o₁ := ⟨withV b (paid 0 b'), List.prefix_refl []⟩) (o := .ok done) ?_ ?_
      · exact NoLock.execOfRun rfl (by with_unfolding_all rfl)
      refine .cons (o₁ := done) (o := .ok ⟨done.st, List.prefix_refl []⟩) ?_ .nil
      exact NoLock.execOfRun rfl (by with_unfolding_all rfl))
  have H2 := (H _ ExecFM.nil).2
  simp only [holdsR, holds] at H2
  with_unfolding_all exact Option.some.inj H2

end OneCall

/-! ## The partial lock -/

/-- **The entries do not all satisfy the lock judgment**: marked guarded, `move()`
completes while the lock is held. -/
theorem Partial.not_all_guarded (J : StateInv Bank) : ¬ Partial.claimed.Guards J :=
  fun h => h .move rfl (paid 1 0) (paid 0 1) (by with_unfolding_all rfl) (move_call J)

/-- **`onceF` refuted by a callback that enters `move()`.** -/
theorem Partial.once_fails :
    ¬ holdsR (.nonReentrant Partial.entries) Invariant.top.fml true (start false 1 0) onceF :=
  fun h => absurd (once_resume 0 0 1 h trivial (.tail (.refl _) ⟨.move, .inl rfl, move_call _⟩))
    (by decide)

/-- **The partial lock does not suffice** when callees may call the entries. -/
theorem Partial.once_not_nonReentrant :
    ¬ ValidM (.nonReentrant Partial.entries) (.withCallback .top) onceF :=
  fun h => Partial.once_fails (h _)

/-! ## The full lock -/

/-- Control for `Full.once`: `withdraw()` completes from a state its premise allows. -/
example : (withdraw.run (start false 1 0)).isOk = true := by decide +kernel

/-- Control for `Full.guards`: `move()` completes when the lock is free. -/
example : (moveLocked.run (start false 1 0)).isOk = true := by decide +kernel

/-- `require(!locked)` stops every program it heads while the lock is held. -/
theorem no_run_of_held {J : StateInv Bank} {Γ' : Ctx} {P : Prog Bank [] Γ'} {g : State Bank []}
    (hh : held g.storage) {o : Out Bank g.H Γ'} :
    ¬ ExecP J g (.cons (.require (.unop .not rfl rfl (.read (.root "locked" rfl)))) P) (.ok o) := by
  intro hr
  obtain ⟨o₁, h₁⟩ := Locked.ExecP.ok_head hr
  have e := ExecS.eq_run h₁ rfl
  obtain ⟨_ | ⟨a, rest⟩, H, heap, env, net, sb, tx⟩ := g
  obtain ⟨v⟩ := a
  cases v
  · exact absurd hh (by with_unfolding_all exact fun h => nomatch h)
  · revert e
    with_unfolding_all exact fun h => nomatch h

/-- **The lock judgment** under the full lock: neither entry completes while the
lock is held. -/
theorem Full.guards (J : StateInv Bank) : Full.entries.Guards J := by
  rintro (_ | _) _ g g' hh ⟨tx, o, -, -, hr, -⟩
  · exact no_run_of_held (g := Reentry.frame g tx) hh hr
  · exact no_run_of_held (g := Reentry.frame g tx) hh hr

/-- **While the lock is held, callbacks into the entries change nothing.** -/
theorem Full.reachAny_eq (J : StateInv Bank) {g g' : State Bank []}
    (hh : Full.entries.held g.storage) (h : Full.entries.ReachAny J g g') : g' = g :=
  Reentry.reach_eq (fun _ => rfl)
    ((Reentry.reachAny_iff (Full.guards J) (fun _ hf => Bool.noConfusion hf) hh).1 h) hh

/-- **`onceF` under the full lock**, for callers restricted to the entries. -/
theorem Full.once : ValidM (.nonReentrant Full.entries) (.withCallback .top) onceF := by
  intro σ v ha
  refine holdsR_box_inert (I := .top) (Reentry.inertAt fun _ => rfl)
    (fun _ => by simp only [Invariant.top, holds]) rfl ?_ (fun _ => Iff.rfl)
    (once_valid σ v ha)
  refine ⟨fun h => (nomatch h), fun o₁ _ => ⟨fun h => (nomatch h), fun o₂ h₂ =>
    ⟨fun _ => ?_, fun _ _ => ⟨fun h => (nomatch h), fun _ _ =>
      ⟨fun h => (nomatch h), fun _ _ => trivial⟩⟩⟩⟩⟩
  injection h₂ with h₂
  subst h₂
  obtain ⟨⟨_ | ⟨a, rest⟩, H, heap, env, net, sb, tx⟩, e⟩ := o₁
  with_unfolding_all exact rfl

/-! ## Any caller -/

/-- **The full lock does not suffice against any caller**, whichever invariant
the callee must keep (`onceF` does not assume it before `withdraw()`): from the second credit `0` the callee may leave the state
that the invariant already admits at the call from the second credit `1`.  The
any-caller model reads no entries, so checking the lock in `move()` changes
nothing here. -/
theorem once_not_any (I : Invariant Bank) : ¬ ValidM .any (.withCallback I) onceF := fun h =>
  absurd (once_resume 0 1 1 (h _) (once_exit 1 (h _)) trivial) (by decide)

end Solidity.Examples.Reentrancy.CrossFunction

/-- info: 'Solidity.Examples.Reentrancy.CrossFunction.Partial.not_all_guarded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.Reentrancy.CrossFunction.Partial.not_all_guarded
/-- info: 'Solidity.Examples.Reentrancy.CrossFunction.Partial.once_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.Reentrancy.CrossFunction.Partial.once_fails
/-- info: 'Solidity.Examples.Reentrancy.CrossFunction.Partial.once_not_nonReentrant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.Reentrancy.CrossFunction.Partial.once_not_nonReentrant
/-- info: 'Solidity.Examples.Reentrancy.CrossFunction.Full.guards' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.Reentrancy.CrossFunction.Full.guards
/-- info: 'Solidity.Examples.Reentrancy.CrossFunction.Full.reachAny_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.Reentrancy.CrossFunction.Full.reachAny_eq
/-- info: 'Solidity.Examples.Reentrancy.CrossFunction.Full.once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.Reentrancy.CrossFunction.Full.once
/-- info: 'Solidity.Examples.Reentrancy.CrossFunction.once_not_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.Reentrancy.CrossFunction.once_not_any

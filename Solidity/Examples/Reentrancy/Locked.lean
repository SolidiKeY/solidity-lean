import Solidity.Examples.Reentrancy.Position
import Solidity.Calculus.Close
import Solidity.Calculus.Closers
import Solidity.Calculus.CallbackDerive
import Solidity.Theory.CallerModel.Static

/-!
# With a lock, no re-entrant caller liquidates during `take()`

`Locked`'s `take()` (`Examples/Reentrancy/Position.lean`) is
`require(!locked); locked = true; healthy = false;
payable(msg.sender).transfer(0); healthy = true; locked = false;`, and its
`liquidate()` is `require(!healthy); require(!locked); liquidated = true;`.

* **`healthy || locked` is kept** (`Locked.inv`).  `take()` keeps it against
  every callee that keeps it (`takeKeeps_any`): the lock taken, the invariant
  holds when control leaves for the callback ("invariant on exit"), and the
  trade closes healthy.  This is a derivation in the calculus with callbacks
  (`ProvesC`, `transferWithCallbackBox`, sound by `ProvesC.fmlValid`),
  found by `sol_prove`.  `liquidate()` calls nobody back and touches neither
  `healthy` nor `locked` (`liquidateKeeps`).  So under the entries' callbacks
  (`nonReentrant Locked.entries`, `Calculus/CallerModel.lean`), every
  re-entrant caller keeps the invariant (`takeKeeps`, `ValidM.weaken`).
* **The lock judgment** (`guards`): both entries begin with
  `require(!locked)` (`take()`) or reach `require(!locked)` (`liquidate()`),
  so neither completes while the lock is held.  A callee calling back into
  any entries, any number of times, from a state where the lock is held
  changes nothing (`reachAny_eq`, `Reentry.reachAny_iff`, `Reentry.reach_eq`).
* **No liquidation during `take()`** (`noLiquidation`): with no invariant
  assumed, a position not liquidated before `take()` is not liquidated after
  it, whatever entries the callee calls (`holdsR_box_inert`: the lock is held
  at the transfer, so the callee is inert).
-/

namespace Solidity.Examples.Reentrancy.Locked

open Position

section Proofs

local instance : InContract := ⟨Locked⟩

open scoped Scoped

/-- **`take()` keeps `healthy || locked` against every callee that keeps it**
(the calculus with callbacks, `ValidC`): `require(!locked); locked = true;
healthy = false; payable(msg.sender).transfer(0); healthy = true; locked = false;`. -/
theorem takeKeepsC : ValidC Locked.inv dl!{
    healthy == true ∨ locked == true →
      [ require(!locked); locked = true; healthy = false; payable(msg.sender).transfer(0);
        healthy = true; locked = false; ]
        (healthy == true ∨ locked == true) } := by
  sol_prove

/-- `liquidate()` keeps `healthy || locked` without callbacks:
`require(!healthy); require(!locked); liquidated = true;`. -/
theorem liquidateKeeps_valid : ⊨ᶠ dl!{
    healthy == true ∨ locked == true →
      [ require(!healthy); require(!locked); liquidated = true; ]
        (healthy == true ∨ locked == true) } := by
  sol_symex
  sol_close

/-- **`liquidate()` keeps `healthy || locked`** with callbacks: it calls
nobody back, so both readings agree (`holdsC_iff_holds`). -/
theorem liquidateKeepsC : ValidC Locked.inv Locked.liquidateKeepsF :=
  fun σ => (holdsC_iff_holds _ rfl σ).2 (liquidateKeeps_valid σ)

/-- `liquidated == false → [ take() ] liquidated == false`, without callbacks:
`require(!locked); locked = true; healthy = false; payable(msg.sender).transfer(0);
healthy = true; locked = false;`. -/
theorem noLiquidation_valid : ⊨ᶠ dl!{
    liquidated == false →
      [ require(!locked); locked = true; healthy = false; payable(msg.sender).transfer(0);
        healthy = true; locked = false; ]
        liquidated == false } := by
  sol_symex
  sol_close

end Proofs

/-- `takeKeepsC` under the any-caller model (`validM_any`). -/
theorem takeKeeps_any : ValidM .any (.withCallback Locked.inv) Locked.takeKeepsF :=
  validM_any.2 takeKeepsC

/-- **Every re-entrant caller keeps `healthy || locked`: `take()`.** -/
theorem takeKeeps :
    ValidM (.nonReentrant Locked.entries) (.withCallback Locked.inv) Locked.takeKeepsF :=
  ValidM.weaken (.any _) rfl takeKeeps_any

/-- **Every re-entrant caller keeps `healthy || locked`: `liquidate()`.** -/
theorem liquidateKeeps :
    ValidM (.nonReentrant Locked.entries) (.withCallback Locked.inv) Locked.liquidateKeepsF :=
  ValidM.of_validT rfl liquidateKeepsC

/-- A run of a sequence that completes completes its first statement. -/
theorem ExecP.ok_head {C : Contract} {J : StateInv C} {Γ Γ₁ Γ₂ : Ctx} {σ : State C Γ}
    {s : Stmt C Γ Γ₁} {P : Prog C Γ₁ Γ₂} {o : Out C σ.H Γ₂}
    (h : ExecP J σ (.cons s P) (.ok o)) : ∃ o₁, ExecS J σ s (.ok o₁) := by
  generalize hc : (COut.ok o : COut C σ.H Γ₂) = c at h
  cases h with
  | cons hs _ => exact ⟨_, hs⟩
  | halt _ => cases hc
  | violated _ => cases hc

/-- **The lock judgment**: neither entry completes while the lock is held. -/
theorem guards (J : StateInv Locked) : Locked.entries.Guards J := by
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
        cases b with
        | prim v =>
          cases v
          · exact absurd hh (by with_unfolding_all exact fun h => nomatch h)
          · cases f with
            | take =>
              obtain ⟨o₁, h₁⟩ := ExecP.ok_head hr
              have e := ExecS.eq_run h₁ rfl
              revert e
              with_unfolding_all exact fun h => nomatch h
            | liquidate =>
              have e := ExecP.eq_run hr rfl
              cases a with
              | prim w =>
                cases w <;> (revert e; with_unfolding_all exact fun h => nomatch h)

/-- **While the lock is held, re-entrant calls into any entries change
nothing.** -/
theorem reachAny_eq (J : StateInv Locked) {g g' : State Locked []}
    (hh : Locked.entries.held g.storage) (h : Locked.entries.ReachAny J g g') : g' = g :=
  Reentry.reach_eq (fun _ => rfl)
    ((Reentry.reachAny_iff (guards J) (fun _ hf => Bool.noConfusion hf) hh).1 h) hh

/-- **No liquidation during `take()`**, against every re-entrant caller, with
no invariant assumed: the lock is held at the transfer, so the callee is
turned away (`Reentry.inertAt`). -/
theorem noLiquidation :
    ValidM (.nonReentrant Locked.entries) (.withCallback .top) Locked.noLiquidationF := by
  intro σ ha
  refine holdsR_box_inert (I := .top) (Reentry.inertAt fun _ => rfl)
    (fun _ => by simp only [Invariant.top, holds]) rfl ?_ (fun _ => Iff.rfl)
    (noLiquidation_valid σ ha)
  -- the lock is held at the transfer: `locked = true` ran
  refine ⟨fun h => (nomatch h), fun o₁ _ => ⟨fun h => (nomatch h), fun o₂ h₂ =>
    ⟨fun h => (nomatch h), fun o₃ h₃ => ⟨fun _ => ?_, fun _ _ =>
      ⟨fun h => (nomatch h), fun _ _ =>
        ⟨fun h => (nomatch h), fun _ _ => trivial⟩⟩⟩⟩⟩⟩
  injection h₃ with h₃
  subst h₃
  injection h₂ with h₂
  subst h₂
  obtain ⟨⟨st, H, heap, env, net, sb, tx⟩, e⟩ := o₁
  cases st with
  | cons a rest =>
    cases rest with
    | cons b rest =>
      cases rest with
      | cons c rest =>
        cases rest
        with_unfolding_all exact rfl

end Solidity.Examples.Reentrancy.Locked

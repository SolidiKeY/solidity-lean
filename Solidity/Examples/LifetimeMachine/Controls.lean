import Solidity.Examples.LifetimeMachine.Job

/-!
# What the obligations and premises of the machine exclude

A function that takes an undeclared transition does not meet its obligation, and an
abstraction that reads the clock is moved by steps that commit nothing.
-/

namespace Solidity.Examples.LifetimeMachine.Controls

open Solidity.Lifetime
open scoped Scoped

/-! ## An undeclared transition -/

/-- `Job` with `finish` missing its `require`: it also goes from `0` to `2`. -/
def Rushed : Contract := contract!{
  uint phase;
  constructor() { phase = 0; }
  function finish() public { phase = 2; }
}

local instance : InContract := ⟨Rushed⟩

def model : System Rushed Unit Unit where
  deploy := fun _ => sol[Rushed]{ constructor(); }
  call := fun _ => sol[Rushed]{ finish(); }

private def world (n : PrimTy.uint.Denote) : World Rushed :=
  ⟨.cons (.prim n) .nil, [], ⟨0, rfl⟩, ⟨9, rfl⟩, ⟨0, rfl⟩⟩

private def tx : TTx := { selfAddress := ⟨9, rfl⟩, msgSender := ⟨1, rfl⟩ }

/-- The committed call from `0` to `2`. -/
theorem jumps : Step model (world ⟨0, rfl⟩) (.call () tx) (world ⟨2, rfl⟩) :=
  .commit ⟨rfl, Int.le_refl _, by decide⟩ trivial rfl

/-- `Job` declares no such move. -/
theorem undeclared (a : Job.Action) : ¬ Job.Allowed a .opened .done := nofun

/-- **`finish`'s obligation, `Job`'s postcondition, is not valid here**: by the
bridge it would bind the run `jumps`, which leaves `0`. -/
theorem obligation_fails :
    ¬ (⊨ᶠ Fml.imp .tt (.upd .box snapOld (.modal .box
      ((model.call ()).wk (.drop (.drop .refl))).2.2 .nil
        cdlIn![old, oldNet]{ find(old, phase) = 1 ∧ phase = 2 }))) := by
  intro valid
  have rel : model.Relates () (fun w => w = world ⟨0, rfl⟩) fun _ _ => False :=
    System.relates_of_entry_box (.of_wk rfl fun _ => rfl) valid (fun _ _ _ _ _ => trivial)
      fun s tx σ τ _ at0 post => by
        subst at0
        exact absurd
          (show (0 : Int) = 1 from congrArg Subtype.val (Option.some.inj post.1)) (by decide)
  exact rel _ tx (world ⟨2, rfl⟩) ⟨rfl, Int.le_refl _, by decide⟩ trivial rfl rfl

/-! ## The timestamp -/

private def running : World Job.Job :=
  ⟨.cons (.prim ⟨1, rfl⟩) .nil, [], ⟨0, rfl⟩, ⟨9, rfl⟩, ⟨0, rfl⟩⟩

/-- Without `TimeBlind`, a rolled-back call moves the abstract state, not only
waiting: the payment is undone, the clock is not. -/
theorem rollback_moves_clock : ∃ t : World Job.Job,
    Step Job.model running (.call .start
      { tx with msgValue := ⟨7, rfl⟩, timestamp := ⟨3, rfl⟩ }) t ∧
      t.balance = running.balance ∧ t.timestamp ≠ running.timestamp :=
  ⟨running.atTime ⟨3, rfl⟩, .rollback ⟨rfl, by decide, by decide⟩ trivial rfl (.inl rfl),
    rfl, by decide⟩

/-- info: 'Solidity.Examples.LifetimeMachine.Controls.obligation_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms obligation_fails

end Solidity.Examples.LifetimeMachine.Controls

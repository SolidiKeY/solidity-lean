import Solidity.Examples.LifetimeMachine.Job

/-!
# What the obligations and premises of the machine exclude

A function that takes an undeclared transition does not meet its obligation; an
abstraction that reads the clock is moved by steps that commit nothing; and a
zero payment by a new sender is entered at another ledger than `spec!` books.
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

abbrev entered (post : Fml Rushed Olds) : Fml Rushed [] :=
  FunContract.obligation (Γ := []) (rs := []) (ps := []) .none (model.call ()) .tt post

private def world (n : PrimTy.uint.Denote) : World Rushed :=
  ⟨.cons (.prim n) .nil, [], ⟨0, rfl⟩, ⟨9, rfl⟩, ⟨0, rfl⟩⟩

private def tx : TTx := { selfAddress := ⟨9, rfl⟩, msgSender := ⟨1, rfl⟩ }

/-- The committed call from `0` to `2`. -/
theorem jumps : Step model (world ⟨0, rfl⟩) (.call () tx) (world ⟨2, rfl⟩) :=
  .commit ⟨rfl, Int.le_refl _, by decide⟩ trivial rfl

/-- `Job` declares no such move. -/
theorem undeclared (a : Job.Action) : ¬ Job.Allowed a .opened .done := nofun

/-- It still ends in `2`: what fails below is the transition, not the target. -/
theorem target_box : ⊨ᶠ entered cdlIn![old, oldNet]{ phase = 2 } := by
  sol_symex
  sol_close

/-- **`finish`'s obligation, `Job`'s postcondition, is not valid here**: by the
bridge it would bind the run `jumps`, which leaves `0`. -/
theorem obligation_fails :
    ¬ (⊨ᶠ entered cdlIn![old, oldNet]{ find(old, phase) = 1 ∧ phase = 2 }) := by
  intro valid
  have rel : model.Relates () (fun w => w = world ⟨0, rfl⟩) fun _ _ => False :=
    System.relates_of_entry_box valid (fun _ _ _ _ _ => trivial)
      fun s tx σ τ _ at0 post => by
        subst at0
        exact absurd (show (0 : Int) = 1 from congrArg Subtype.val (Option.some.inj post.1)) (by decide)
  exact rel _ tx (world ⟨2, rfl⟩) ⟨rfl, Int.le_refl _, by decide⟩ trivial rfl rfl

/-! ## The timestamp -/

private def start : World Job.Job :=
  ⟨.cons (.prim ⟨0, rfl⟩) .nil, [], ⟨0, rfl⟩, ⟨9, rfl⟩, ⟨0, rfl⟩⟩

/-- Without `TimeBlind`, a rolled-back call moves the abstract state, not only
waiting: the payment and the write are undone, the clock is not. -/
theorem rollback_moves_clock : ∃ t : World Job.Job,
    Step Job.model start (.call .abandon
      { tx with msgValue := ⟨7, rfl⟩, timestamp := ⟨3, rfl⟩ }) t ∧
      t.storage = start.storage ∧ t.balance = start.balance ∧ t.timestamp ≠ start.timestamp :=
  ⟨start.atTime ⟨3, rfl⟩, .rollback ⟨rfl, by decide, by decide⟩ trivial rfl (.inl rfl),
    rfl, rfl, by decide⟩

/-! ## The payment -/

/-- **Where `spec!`'s booking is not the entry's.** A zero payment by a sender
the ledger does not list is entered at the old ledger; the update `bookOld`
lands on one with an entry `0` for the sender. `relates_of_booked_box` excludes
the case by its premise `known`; `relates_of_entry_box` covers it. -/
theorem booking_differs : ∃ σ, start.enter tx = .ok σ ∧
    ∀ g σ', bookOld.Lands (start.unpaid tx) g σ' → σ'.net ≠ σ.net := by
  refine ⟨_, World.enter_zero start tx rfl, fun g σ' lands => ?_⟩
  have hg : g.1.net = [(tx.msgSender, 0)] :=
    congrArg (fun g => g.1.net) (Option.some.inj lands.1).symm
  have hn : σ'.net = g.1.net := congrArg State.net lands.2.1
  rw [hn, hg]
  exact List.cons_ne_nil _ _

/-- info: 'Solidity.Examples.LifetimeMachine.Controls.obligation_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms obligation_fails
/-- info: 'Solidity.Examples.LifetimeMachine.Controls.booking_differs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms booking_differs

end Solidity.Examples.LifetimeMachine.Controls

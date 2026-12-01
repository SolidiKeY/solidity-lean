import Solidity.LeanInventory.Sound

/-! Positive and refusal checks for the finite abstract inventory.
The proof assumes adequate census inputs; it does not certify extraction completeness,
measurements, Git recovery, or deletion safety. -/
namespace Solidity.Examples.LeanInventory.Sound
open Solidity.Goals.Inventory Solidity.LeanInventory

/-- Every required boundary case is jointly exhibited, with adequate inputs. -/
example : Adequate exWorld exCensus ∧ exCensus.Valid exCert ∧ Exhibits exCensus exCert :=
  ⟨ex_adequate, ex_valid, ex_exhibits⟩

/-- The positive instance satisfies every clause of abstract soundness. -/
example : Sound exWorld exCensus exCert := sound ex_adequate ex_valid

/-- A primary root can reach a kept declaration through an outside module. -/
example : exWorld.IndepReach .a1 :=
  verdict_meaning ex_adequate ex_valid (by decide) (d := .a1) (v := .keep) rfl

/-- A blanket-reached cycle cannot justify independent keep. -/
example : ¬ exWorld.IndepReach .p :=
  (verdict_meaning ex_adequate ex_valid (by decide) (d := .p) (v := .orphan) rfl).1

/-- An own-controls cycle supplies demand, while refusing independent keep. -/
example : ¬ exWorld.IndepReach .own ∧ exWorld.ControlDemand .own :=
  verdict_meaning ex_adequate ex_valid (by decide) (d := .own) (v := .ownerNeeded) rfl

/-- A live gap refuses recorded keep, rather than asserting actual orphanhood. -/
example : ¬ exCensus.RecordedKeep .u :=
  (meaning_of_listed ex_adequate ex_valid (d := .u) (by decide)).2.2

/-- An untargeted live gap prevents any closed-set absence certificate. -/
example {M D C F : Type} (K : Census M D C F) (p : ConsumerKind F → Bool)
    (S : List D) (g : Gap D C) (hg : g ∈ K.gaps) (hl : K.GapLive p S g)
    (ht : g.target = none) : ¬ K.Closed p S := by
  intro h
  obtain ⟨y, hy, _⟩ := h.2 g hg hl
  rw [ht] at hy
  cases hy

/-- info: proved Solidity.Goals.leanInventorySound ← Solidity.LeanInventory.inventory_sound plan k1-lean-inventory -/
#guard_msgs in
#roadmap_goal Solidity.Goals.leanInventorySound

end Solidity.Examples.LeanInventory.Sound

/-- info: 'Solidity.LeanInventory.inventory_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.LeanInventory.inventory_sound

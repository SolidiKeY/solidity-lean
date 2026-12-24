import Solidity.Examples.MachineSpec.PiggyBank
import Solidity.MachineSpec.Lifetime
import Solidity.Calculus.SolSpec
import Solidity.Tools.Verify

/-!
# The PiggyBank machine's obligations

The constructor, `addMoney`, `breakPiggyBank` and `total` meet their generated
obligations. `addMoney` needs the invariant that `state` is one of the enum's
states: without it, the call from `state = 3` passes `state != Broken` and ends
in `InUse`, although `\old(state)` is no source of its line.

`Proved C f` also asks for `specObligation C f = .ok φ`. That equation stays a
hypothesis here: `spec[C]{f}` is `φ` by evaluating the compiler, and the kernel
cannot repeat it, since the compiler runs through opaque `partial def`s (three
of them are pinned at the end). So no unconditional `Proved` is claimed.
-/

namespace Solidity.Examples.MachineSpec

open Solidity.MachineSpec
open scoped Scoped

/-! ## The obligations -/

/-- The constructor leaves `Unused`, with nothing booked. -/
theorem spec_constructor : ⊨ᶠ spec[Specified]{constructor} := by sol_spec

/-- `breakPiggyBank` moves `InUse` to `Broken`, the owner paid out. -/
theorem spec_breakPiggyBank : ⊨ᶠ spec[Specified]{breakPiggyBank} := by sol_spec

/-- `total` keeps the state and the facts. -/
theorem spec_total : ⊨ᶠ spec[Specified]{total} := by sol_spec

/-- `addMoney` ends in `InUse`, the payment booked. `sol_spec` leaves four goals:
it does not read `msg.sender = owner` as an equation of ledger keys, nor the
last write back. -/
theorem spec_addMoney : ⊨ᶠ spec[Specified]{addMoney} := by
  sol_spec_try
  case left =>
    rename_i f₂ _ _ _ _ _ _ _ h
    exact absurd (by rw [f₂]; rfl) h
  case right.left =>
    rename State Specified [] => σ
    have key : σ.tx.msgSender =
        ((σ.storage.find (.ofRoot "owner" rfl)).getD (.prim PrimTy.uint.dflt)).view :=
      Subtype.ext (by assumption)
    rename_i f₁ g₁ _ _ _ _ _ _ _ g₂ _ _ _ _ _ _
    rw [g₂ (.ofRoot "owner" rfl) (by decide +kernel), g₁ (.ofRoot "owner" rfl) (by decide +kernel),
      g₂ (.ofRoot "balance" rfl) (by decide +kernel), f₁]
    rename (¬ _ = 0 → _ = 1) → _ => inv
    have inv := inv (by omega)
    rw [← key] at inv ⊢
    rw [if_pos rfl, ← inv]
    exact CloseS.uintOf_val ⟨by omega, by unfold Semantics.uintBound; omega⟩
  case right.right.left =>
    rename_i f₂ _ _ _ _ _ _ h
    rw [f₂] at h
    cases h
  case right.right.right.right =>
    rename_i f₂ _ _ _ _ _ _
    rw [f₂]; rfl

/-- `Specified` without the invariant that lists the states. -/
def Unranged : Contract := { Specified with inv := Specified.inv.tail }

/-- `addMoney`'s obligation is then false; the witness is pinned below. -/
theorem spec_addMoney_refuted : ¬ (⊨ᶠ spec[Unranged]{addMoney}) := by sol_refute

/--
info: ✗ addMoney (certified):
  msg.sender = 2, msg.value = 0
  before: owner = 2; state = 3; balance = 0
  after: owner = 2; state = 1; balance = 0
  fails: ensures \in uint (\old(state); PiggyBankState.Unused, PiggyBankState.InUse) && state == PiggyBankState.InUse
-/
#guard_msgs in #verify Unranged.addMoney

/-! ## The premises of `Solidity.Goals.machineLifetime` about the contract -/

/-- Every invariant of the translated contract reads only what a world keeps. -/
theorem specified_persistent : ∀ e ∈ Specified.inv, Persistent Specified e := by
  have ht : Specified.transientRoots = [] := by decide +kernel
  intro e he
  simp only [Specified, Machine.annotate, PiggyBank, piggy, List.map, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;> exact ⟨by simp [ht], by
    simp [Machine.rangeClause, Machine.factClause, Machine.isIn, Machine.here, Machine.state,
      Machine.states, Semantics.lookupBy, SpecExpr.any, SpecExpr.foldMap, EnvKey.ofParts]⟩

/-- The constructor's premise, given what its obligation compiles to. -/
theorem proved_constructor
    (h : specObligation Specified "constructor" = .ok spec[Specified]{constructor}) :
    Proved Specified "constructor" := ⟨_, h, spec_constructor⟩

/-- The external functions' premise, given what their obligations compile to. -/
theorem proved_external
    (ha : specObligation Specified "addMoney" = .ok spec[Specified]{addMoney})
    (hb : specObligation Specified "breakPiggyBank" = .ok spec[Specified]{breakPiggyBank})
    (ht : specObligation Specified "total" = .ok spec[Specified]{total}) :
    ∀ f ∈ piggy.external, Proved Specified f := by
  intro f hf
  simp only [piggy, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact ⟨_, ha, spec_addMoney⟩
  · exact ⟨_, hb, spec_breakPiggyBank⟩
  · exact ⟨_, ht, spec_total⟩

/-! ## Control: a function that writes the state and has no line -/

/-- `reopen` writes the state. -/
def Reopening : Contract := contract!{
  enum PiggyBankState { Unused, InUse, Broken }
  PiggyBankState state;
  function reopen() public { state = PiggyBankState.InUse; }
}

/-- `PiggyBank` with `reopen`. -/
def Reopened : Contract := { PiggyBank with funs := PiggyBank.funs ++ Reopening.funs }

/-- `piggy` with `reopen` external and no line for it; without facts, so that
the missing line is all `reopen` can break. -/
def reopened : Machine :=
  { piggy with external := piggy.external ++ ["reopen"], facts := [] }

/-- Its translated contract. -/
def ReopenedSpec : Contract := reopened.annotate Reopened

/-- The translation accepts it: only the obligation can object. -/
example : reopened.translate Reopened = .ok ReopenedSpec := rfl

/-- `reopen` owes `state == \old(state)`, which it breaks. -/
theorem spec_reopen_refuted : ¬ (⊨ᶠ spec[ReopenedSpec]{reopen}) := by sol_refute

/--
info: ✗ reopen (certified):
  msg.sender = 0, msg.value = 0
  before: owner = 0; state = 0; balance = 0
  after: owner = 0; state = 1; balance = 0
  fails: ensures state == \old(state)
-/
#guard_msgs in #verify ReopenedSpec.reopen

/-! ## What the kernel cannot unfold -/

/-- info: opaque Solidity.elabStmtP : (C : Contract) → [FreshNames] → RawStmt → ElabM (SProg C) -/
#guard_msgs in #print Solidity.elabStmtP

/--
info: opaque Solidity.layoutAt : {C : Contract} → Ty → NPTerm C → List (Var × PrimTy) → Nat → List (NRead C)
-/
#guard_msgs in #print Solidity.layoutAt

/-- info: opaque Solidity.readsMsgValue : List RawStmt → Bool -/
#guard_msgs in #print Solidity.readsMsgValue

/-! ## Axioms -/

/-- info: 'Solidity.Examples.MachineSpec.spec_constructor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms spec_constructor
/-- info: 'Solidity.Examples.MachineSpec.spec_breakPiggyBank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms spec_breakPiggyBank
/-- info: 'Solidity.Examples.MachineSpec.spec_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms spec_total
/-- info: 'Solidity.Examples.MachineSpec.spec_addMoney_refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms spec_addMoney_refuted
/-- info: 'Solidity.Examples.MachineSpec.spec_addMoney' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms spec_addMoney
/-- info: 'Solidity.Examples.MachineSpec.specified_persistent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms specified_persistent
/-- info: 'Solidity.Examples.MachineSpec.proved_constructor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms proved_constructor
/-- info: 'Solidity.Examples.MachineSpec.proved_external' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms proved_external
/-- info: 'Solidity.Examples.MachineSpec.spec_reopen_refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms spec_reopen_refuted

end Solidity.Examples.MachineSpec

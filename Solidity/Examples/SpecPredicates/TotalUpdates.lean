import Solidity.Calculus.SpecPredicates.TotalUpdates
import Solidity.Examples.SpecPredicates.Closed
import Solidity.Examples.SpecPredicates.UseLemma

/-!
# Closed calls under the diamond

The proofs of `Closed.lean` under the diamond, each for an arbitrary
predicate, so nothing can have been unfolded: a write to a local, a storage
write, a proved lemma at a call after a program, and an update that may not
return.
-/

namespace Solidity.Examples.SpecPredicates

open Solidity Solidity.SpecPred
open scoped Solidity.SpecPred

local instance : InContract := ⟨StandardExample⟩

/-- For every predicate `P`, `∀ uint y; P(7) → ⟨ y = 1; ⟩ P(7)`. -/
theorem keepsAnyTotal (P : Pred E [.val .uint]) :
    Fml.Valid dl![.diamond]{ ∀ uint y;
      ‹(dl{ pred P(args![.val (lit 7)]) } : Form E [.val .uint]).toFml› →
      ⟨[ y = 1; ]⟩ ‹(dl{ pred P(args![.val (lit 7)]) } : Form E [.val .uint]).toFml› } := by
  refine Proves.fmlValid (R := .all) (.allIntro (.intro (.update rfl (.closeHolds ?_ ?_))))
  · refine usePredChecked (η := { args := args![.val (lit 1)] }) rfl rfl
      (.pre (.all .nil _ _) _) (dl{ pred P(args![.val (lit 7)]) } : Form E [.val .uint]) ?_
    intro _ _ h; exact h
  · exact Bool.and_eq_true_iff.2 ⟨Form.toFml_modalFree _, Form.toFml_modalFree _⟩

/-- `P(7)` in the storage written gives `⟨ total = 5; ⟩ P(7)`. -/
theorem afterWriteTotal (P : Pred E [.val .uint]) :
    Fml.Valid (.imp
      (dl{ pred P(args![.val (lit 7)]) @ saved, .net } : Form E []).toFml
      dl![.diamond]{ ⟨[ total = 5; ]⟩
        ‹(dl{ pred P(args![.val (lit 7)]) } : Form E []).toFml› }) := by
  refine Proves.fmlValid (R := .all) (.intro (.update rfl (.closeHolds ?_ ?_)))
  · refine usePredChecked (η := { st := saved, args := args![] }) rfl rfl
      (.pre .nil _) (dl{ pred P(args![.val (lit 7)]) } : Form E []) ?_
    intro _ h; exact h
  · exact Bool.and_eq_true_iff.2 ⟨Form.toFml_modalFree _, Form.toFml_modalFree _⟩

/-- A proved lemma `P(a) ⊢ Q(a)` at a call after `total = 5;` under the
diamond: `useLemma` behind the program's update, each of its branches owed
under the diamond, `P` and `Q` closed. -/
theorem lemmaAfterWrite (P Q : Pred E [.val .uint]) (L : Lemma E [.val .uint])
    (hr : L.requires = P.call { args := one (.pvV .here) })
    (he : L.ensures = Q.call { args := one (.pvV .here) }) :
    Fml.Valid (.imp
      (dl{ pred P(args![.val (lit 7)]) @ saved, .net } : Form E []).toFml
      dl![.diamond]{ ⟨[ total = 5; ]⟩
        ‹(dl{ pred Q(args![.val (lit 7)]) } : Form E []).toFml› }) := by
  refine Proves.fmlValid (R := .all) (.intro (.update rfl (.closeHolds ?_ ?_)))
  · refine useLemma L { args := one (lit 7) } (.upd (.pre .nil _) .diamond _) _ ?_ ?_ ?_
    · exact useReturns (.pre .nil _) _
        (fun τ => (Binding.holds_returnsF _ τ).2 (Binding.returnsB_binds rfl τ))
        (returnsChecked rfl rfl)
    · rw [hr]
      refine usePredChecked (η := { st := saved, args := args![] }) rfl rfl
        (.pre .nil _) (P.call { args := one (lit 7) }) ?_
      intro _ h; exact h
    · rw [he]
      exact useReturns (.pre .nil _) _ (fun _ h => h) (returnsChecked rfl rfl)
  · exact Bool.and_eq_true_iff.2 ⟨Form.toFml_modalFree _, Form.toFml_modalFree _⟩

/-- `mayAct(7)` in the storage written gives `⟨ total = 5; ⟩ isOwner(7)`. -/
example : Fml.Valid (.imp
    (dl{ pred mayAct(args![.val (lit 7)]) @ saved, .net } : Form E []).toFml
    dl![.diamond]{ ⟨[ total = 5; ]⟩
      ‹(dl{ pred isOwner(args![.val (lit 7)]) } : Form E []).toFml› }) :=
  lemmaAfterWrite mayAct isOwner mayActOwner rfl rfl

/-! ## What the check reads -/

/-- `balances[7]`, a mapping's entry, at which a write always returns. -/
def balance₇ : Tm E [] (.path .uint) :=
  .app2 (.at .map) (.app0 (.root "balances" (T := .ref (.mapping .uint .uint)) rfl)) (lit 7)

example : updReturnsB (.snoc .nil
    (.storage (.app3 .save saved balance₇ (.app1 .sval (rootAt "total" rfl saved)))) :
    Upd E [] []) = true := rfl

/-! ## An update that may not return -/

/-- `{ storage := save(storage, values[0], 5) }`, a write that reverts on an
empty array. -/
def writeFirst : Upd E [] [] :=
  .snoc .nil (.storage (.app3 .save (.app0 .storage)
    (.app2 (.at (.arr .dyn)) (.app0 (.root "values" (T := .ref (.array (.prim .uint))) rfl))
      (lit 0)) (.app1 .sval (lit 5))))

/-- `updBinding?` accepts the update and the check refuses it. -/
example : (updBinding? writeFirst).isSome = true ∧ updReturnsB writeFirst = false := ⟨rfl, rfl⟩

theorem writeFirst_halts : writeFirst.globT (State.init E) = none :=
  Option.isNone_iff_eq_none.1 (by decide +kernel)

/-- The update does not return on the fresh contract, whose `values` is
empty, and it is not out of gas. -/
theorem writeFirst_not_returns : ¬ holds (State.init E) (updReturns writeFirst) := fun h =>
  ((holds_updReturns _ _).1 h).elim
    (fun ⟨_, hg⟩ => by rw [writeFirst_halts] at hg; cases hg)
    (fun hx => by rw [Upd.exh_of_pushFree rfl] at hx; cases hx)

/-- For every predicate `P`, on the fresh contract `{ writeFirst } P(7)` holds
under the box and fails under the diamond. -/
theorem boxOnly (P : Pred E [.val .uint]) :
    holds (State.init E) (.upd .box writeFirst (P.call { args := one (lit 7) }).toFml) ∧
    ¬ holds (State.init E) (.upd .diamond writeFirst (P.call { args := one (lit 7) }).toFml) :=
  ⟨Upd.afterT_intro (fun _ => trivial) fun _ _ hL =>
      absurd (hL.1.symm.trans writeFirst_halts) (Option.some_ne_none _),
    fun h => writeFirst_not_returns ((holds_diamond_iff _ _ _).1 h).2⟩

/-- So "the update returns" cannot be dropped from `applyOnPredTotal`: `true`
under the update's binding holds, and after the update it does not. -/
theorem returns_needed : ¬ ∀ (U : Upd E [] []) (η : Binding E [] []), updBinding? U = some η →
    ∀ (φ : Form E []) (σ : State E []), holds σ (φ.inst η).toFml →
      holds σ (.upd .diamond U φ.toFml) :=
  fun h => writeFirst_not_returns (h writeFirst _ rfl .tt (State.init E) trivial)

/-- info: 'Solidity.Examples.SpecPredicates.lemmaAfterWrite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lemmaAfterWrite
/-- info: 'Solidity.Examples.SpecPredicates.keepsAnyTotal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms keepsAnyTotal
/-- info: 'Solidity.Examples.SpecPredicates.afterWriteTotal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms afterWriteTotal
/-- info: 'Solidity.Examples.SpecPredicates.boxOnly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms boxOnly
/-- info: 'Solidity.Examples.SpecPredicates.returns_needed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms returns_needed
/-- info: 'Solidity.SpecPred.holds_diamond_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms holds_diamond_iff
/-- info: 'Solidity.SpecPred.useBox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms useBox
/-- info: 'Solidity.SpecPred.usePred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms usePred

end Solidity.Examples.SpecPredicates

import Solidity.Calculus.SpecPredicates.Print
import Solidity.Calculus.SpecPredicates.GlobalUpdates
import Solidity.Calculus.SurfaceNotation
import Solidity.Examples.SpecPredicates.Calls

/-!
# Predicates closed through writes of memory, the balance and the ledger
-/

namespace Solidity.Examples.SpecPredicates.GlobalUpdates

open Solidity Solidity.SpecPred
open scoped Solidity.SpecPred

local instance : InContract := ⟨StandardExample⟩

/-- `P(7)`. -/
abbrev p7 {Γ : Ctx} (P : Pred E [.val .uint]) : Form E Γ := dl{ pred P(args![.val (lit 7)]) }

/-- `uint[] memory a`, and the address of `a[0]`. -/
abbrev A : LTy := .mem (.array (.prim .uint))
def a0 : Tm E [.val .uint, A] (.addr (.prim .uint)) :=
  .app2 (.mat .dyn) (.pvI (.there .here)) (lit 0)

/-- `write(memory, a[0], 5)`. -/
def written : Tm E [.val .uint, A] .mem :=
  .app3 .write (.app0 .memory) a0 (.app1 .mval (lit 5))

/-- `{ y := 7 ‖ memory := write(memory, a[0], 5) }`. -/
def writeMem : Upd E [.val .uint, A] [.val .uint, A] :=
  .snoc (.snoc .nil (.local .here (.val (lit 7)))) (.memory written)

/-! ## Dropping a write that is not read -/

/-- `isOwner` reads none of the three: `isOwner(7)` stays closed, with nothing
in front, behind the memory write. -/
theorem memoryUnread (σ : State E [.val .uint, A]) (h : holds σ (p7 isOwner).toFml) :
    holds σ (.upd .box (rest .all writeMem) (p7 isOwner).toFml) := drop_unread _ rfl h

/-! ## Control: a write that is read -/

/-- `predicate broke() { address(this).balance == 0 }`. -/
def broke : Pred E [] := ⟨"broke", .eq (.app0 (.env .selfBalance)) (lit 0)⟩
def broke₀ : Form E [] := broke.call { args := args![] }

/-- `{ selfBalance := 1 }`. -/
def fund : Upd E [] [] := .snoc .nil (.setBalance (lit 1))

/-- The check refuses to drop a write of the balance in front of `broke()`. -/
example : ¬ broke₀.reads ≤ ⟨true, false, true⟩ ∧
    broke₀.reads.meets (writes (rest .all fund)) = true := ⟨by decide, rfl⟩

/-- It is right to: `broke()` holds at the start and not after the update. -/
theorem broke_notKept : holds (State.init E) broke₀.toFml ∧
    ¬ holds (State.init E) (.upd .box fund broke₀.toFml) := by
  refine ⟨rfl, fun h => ?_⟩
  have h := h.of_lands (g := (State.init E).globG.withBalance ⟨1, by decide⟩)
    (σ' := { State.init E with selfBalance := ⟨1, by decide⟩ }) ⟨rfl, rfl, nofun⟩
  exact absurd (congrArg (Option.map (·.1)) h) (by decide)

/-- info: 'Solidity.SpecPred.drop_unread' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms drop_unread

end Solidity.Examples.SpecPredicates.GlobalUpdates

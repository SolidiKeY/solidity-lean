import Solidity.Calculus.SpecPredicates.Print
import Solidity.Calculus.SpecPredicates.GlobalUpdates
import Solidity.Calculus.SurfaceNotation
import Solidity.Examples.SpecPredicates.Calls

/-!
# Predicates closed through writes of memory, the balance and the ledger

`P` is arbitrary where its body plays no part, so no call has been unfolded.
-/

namespace Solidity.Examples.SpecPredicates.GlobalUpdates

open Solidity Solidity.SpecPred
open scoped Solidity.SpecPred

local instance : InContract := ⟨StandardExample⟩

/-- `P(7)`, and `P(y)` for the innermost local `y`. -/
abbrev p7 {Γ : Ctx} (P : Pred E [.val .uint]) : Form E Γ := dl{ pred P(args![.val (lit 7)]) }
abbrev pTop {Γ : Ctx} (P : Pred E [.val .uint]) : Form E (.val .uint :: Γ) :=
  dl{ pred P(args![.val (.pvV .here)]) }

/-- A payment: the local set beside it goes into the call, which stays closed
behind the booking. -/
theorem payment (P : Pred E [.val .uint]) :
    Fml.Valid dl![.box]{ ∀ uint y; { pay(3, 5) } ‹(p7 P : Form E [.val .uint]).toFml› →
      { y := 7 ‖ pay(3, 5) } ‹(pTop P : Form E [.val .uint]).toFml› } :=
  fun _ _ h => applyOnPredGlobal (k := .all) _ (pTop P) (Globs.le_all _) _ h

/-- `y := 7 ‖ selfBalance := selfBalance + 5`. -/
def credit : Upd E [.val .uint] [.val .uint] :=
  .snoc (.snoc .nil (.local .here (.val (lit 7)))) (.selfBalance .add (lit 5))

theorem balance (P : Pred E [.val .uint]) (σ : State E [.val .uint])
    (h : holds σ (.upd .box (.snoc .nil (.selfBalance .add (lit 5))) (p7 P).toFml)) :
    holds σ (.upd .box credit (pTop P).toFml) :=
  applyOnPredGlobal (k := .all) credit (pTop P) (Globs.le_all _) σ h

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

theorem memoryWrite (P : Pred E [.val .uint]) (σ : State E [.val .uint, A])
    (h : holds σ (.upd .box (.snoc .nil (.memory written)) (p7 P).toFml)) :
    holds σ (.upd .box writeMem (pTop P).toFml) :=
  applyOnPredGlobal (k := .all) writeMem (pTop P) (Globs.le_all _) σ h

/-- The update is parallel: in `{ y := read(memory, a[0]) ‖ memory := … }` the
local is read before the write, so the residual saves it in a fresh local and
the call takes that. -/
example : split .all (.snoc (.snoc .nil (.local .here
      (.val (.app2 .read (.app0 .memory) a0)))) (.memory written) : Upd E _ [.val .uint, A]) =
    ⟨[.val .uint],
      .decl (.snoc .nil (.memory written)) (.user "saved") (.val (.app2 .read (.app0 .memory) a0)),
      { args := args![.val (.pvV .here), .mref (.pvI (.there (.there .here)))] }⟩ := rfl

/-- The other kinds: `net` and `netMt` stay in the residual, in order, and an
unset alias and an emptied ledger, which no argument names, are saved. -/
example : split .all (.decl (.decl (.snoc (.snoc .nil (.netMt (lit 3) (lit 1)))
      (.net (lit 3) .add (lit 2))) (.user "p") .unset) (.user "n") .saveNetMt :
        Upd E [] [.oldNet, .alias (.struct "Person")]) =
    ⟨[.oldNet, .alias (.struct "Person")],
      .decl (.decl (.snoc (.snoc .nil (.netMt (lit 3) (lit 1))) (.net (lit 3) .add (lit 2)))
        (.user "saved") .unset) (.user "saved") .saveNetMt,
      { args := args![.oldNet .here, .path (.pvP (.there .here))] }⟩ := rfl

/-! ## Dropping a write that is not read -/

/-- `isOwner` reads none of the three: `isOwner(7)` with nothing in front gives it
behind the memory write, still closed. -/
theorem memoryUnread (σ : State E [.val .uint, A]) (h : holds σ (p7 isOwner).toFml) :
    holds σ (.upd .box (rest .all writeMem) (p7 isOwner).toFml) := drop_unread _ rfl h

/-- The check on `P`'s body alone: where it reads no memory, `P(7)` gives
`P(y)` after the write with no update in front. -/
theorem memoryDropped (P : Pred E [.val .uint]) (hP : P.body.reads.mem = false)
    (σ : State E [.val .uint, A]) (h : holds σ (p7 P).toFml) :
    holds σ (.upd .box writeMem (pTop P).toFml) :=
  applyOnPredGlobal (k := ⟨false, true, true⟩) writeMem (pTop P)
    ⟨fun hm => absurd (hP.symm.trans hm) Bool.false_ne_true, fun _ => rfl, fun _ => rfl⟩ σ h

/-- `isOwner` reads none of the three, so nothing is left of such an update. -/
example : (split (pTop isOwner : Form E [.val .uint, A]).reads writeMem).front (pTop isOwner) =
    (p7 isOwner).toFml := rfl

/-- `predicate unpaid(uint a) { net(a) == 0 }`, on KeY's `int`. -/
def unpaid : Pred E [.val .uint] :=
  ⟨"unpaid", .eq (.app2 (.zcmp .eqB rfl) (.app1 .net (.pvV .here)) (.app0 (.zlit 0)))
    (.app0 (.lit (p := .bool) true))⟩

/-- The body's `net` is the call's ledger: it counts as read where the call binds
the current one, not a snapshot. -/
example : (p7 unpaid : Form E Olds).reads = { net := true } ∧
    (unpaid.callAt (.old (.there .here) .here) args![.val (lit 7)] : Form E Olds).reads = {} :=
  ⟨rfl, rfl⟩

/-! ## Control: a write that is read -/

/-- `predicate broke() { address(this).balance == 0 }`. -/
def broke : Pred E [] := ⟨"broke", .eq (.app0 (.env .selfBalance)) (lit 0)⟩
def broke₀ : Form E [] := broke.call { args := args![] }

/-- `{ selfBalance := 1 }`. -/
def fund : Upd E [] [] := .snoc .nil (.setBalance (lit 1))

/-- The check refuses to drop a write of the balance in front of `broke()`,
and its own split keeps the write. -/
example : ¬ broke₀.reads ≤ ⟨true, false, true⟩ ∧ (split broke₀.reads fund).upd = fund :=
  ⟨by decide, rfl⟩

/-- It is right to: `broke()` holds at the start and not after the update. -/
theorem broke_notKept : holds (State.init E) broke₀.toFml ∧
    ¬ holds (State.init E) (.upd .box fund broke₀.toFml) := by
  refine ⟨rfl, fun h => ?_⟩
  have h := h.of_lands (g := (State.init E).globG.withBalance ⟨1, by decide⟩)
    (σ' := { State.init E with selfBalance := ⟨1, by decide⟩ }) ⟨rfl, rfl, nofun⟩
  exact absurd (congrArg (Option.map (·.1)) h) (by decide)

/-- info: 'Solidity.SpecPred.applyOnPredGlobal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms applyOnPredGlobal
/-- info: 'Solidity.SpecPred.split_of_updBinding' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms split_of_updBinding
/-- info: 'Solidity.SpecPred.drop_unread' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms drop_unread

end Solidity.Examples.SpecPredicates.GlobalUpdates

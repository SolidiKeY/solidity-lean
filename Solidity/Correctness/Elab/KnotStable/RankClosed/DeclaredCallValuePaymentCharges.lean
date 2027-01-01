import Solidity.Correctness.Elab.KnotStable.DeclaredCallValue
import Solidity.Correctness.Elab.KnotStable.RankClosed.SlicePayment

/-!
# Loop payment at the declared `#callValue` parent, at any charges of calls

`Sites` lists the calls of five fields of `CallArm.CallValueBounds` (`named`, `callee`, `member`,
`capture`, `destination`) with the premises of those fields (`Sites.of_bounds`), for any property of
the generated call.

* `paymentAt_le`: `SlicePayment.paymentAt u` does not rise from the parent `#callValue(h, rest…)` to
  any of the five, in every scope and **for every `u`**. No charge has to be zero or to have a
  minimum: the parent is charged the maximum over `h :: rest` and nothing for its own name, and what
  is generated holds members of that list, the receiver of `h`, names and `address(this)`, but no
  new call expression.
* `sliced_stays`: the instance at `sliced hoistWeights.call`, as `StatementLexLift.Stays`.
* `payment_le`: the instance at the landed charges, for `LoopPayment.payment`.

The payment need not drop: at `sliced hoistWeights.call` it can be equal at `callee` (last example).
The fields `captured` and `memoryChain`, which generate calls of other names, are not treated here,
so this does not give `CallValueBounds`, and `Solidity.Goals.elabKernelTotal` stays open.
-/
namespace Solidity.ElabKnotLaws.RankClosed.DeclaredCallValuePaymentCharges
open Semantics ElabV2 ElabV3 CallArm LoopCodings ElabLoopMeasure
open LoopPayment (hoistWeights payment)
open SlicePayment (cost paymentAt paymentAt_landed sliced stmtCost withCalls)
open StatementLexLift (Stays stays_nat_iff)

variable {sc : ElabScope} {h : RawExpr} {rest : List RawExpr} {res : Option (Var × PrimTy)}
  {w : Nat} {rn : Bool}

/-- `ok` holds of every call that five fields of `CallValueBounds` speak of, at the parent
`#callValue(h, rest…)` with result `res`, width `w` and `resNew = rn`. -/
structure Sites (h : RawExpr) (rest : List RawExpr) (res : Option (Var × PrimTy)) (w : Nat)
    (rn : Bool) (ok : Call → Prop) : Prop where
  /-- A parenthesised function name: the same call without its first argument. -/
  named : ∀ g, h = .name g → ok (.callRet g rest res w false false rn false)
  /-- The capture of the callee in a local of its function type. -/
  callee : ∀ ty y, ok (.stmt (.decl (.named ty) y (some h)))
  /-- `r.g(…)`: the external call, on `r` or on the contract's own address. -/
  member : ∀ r r' g s, h = .field r g → (r' = r ∨ r' = .env .selfAddress) →
    GeneratedExtCall r' g rest s → ok (.stmt s)
  /-- Memory dispatch: a captured operand, in any of the three forms of `Capture`. -/
  capture : res = none → ∀ s, Capture (Operand (h :: rest)) s → ok (.stmt s)
  /-- Memory dispatch: the destination. -/
  destination : res = none → ∀ T y, ok (.stmt (.declMemory T y none))

/-- The premises are those of `CallValueBounds`: its five fields are `Sites` at its own inequality. -/
theorem Sites.of_bounds [FreshNames] {C : Contract} {α : Type} [WellFoundedRelation α]
    {p : Call → ElabScope → α} {bound : α} (b : CallValueBounds C p sc h rest res w rn bound) :
    Sites h rest res w rn fun i => WellFoundedRelation.rel (p i sc) bound :=
  ⟨b.named, b.callee, b.member, b.capture, b.destination⟩

theorem Sites.imp {ok ok' : Call → Prop} (b : Sites h rest res w rn ok) (f : ∀ i, ok i → ok' i) :
    Sites h rest res w rn ok' :=
  ⟨fun g e => f _ (b.named g e), fun ty y => f _ (b.callee ty y),
    fun r r' g s e hr hs => f _ (b.member r r' g s e hr hs), fun e s hs => f _ (b.capture e s hs),
    fun e T y => f _ (b.destination e T y)⟩

/-- A generated external call is charged no more than its receiver and its arguments: its clauses
hold names only and no loop. -/
theorem extCall_cost (u : String → Nat) {r : RawExpr} {g : String} {as : List RawExpr}
    {s : RawStmt} (hs : GeneratedExtCall r g as s) :
    stmtCost u s ≤ exprPotentials (withCalls u) (r :: as) := by
  have own : most (cost u) (r :: as) ≤ exprPotentials (withCalls u) (r :: as) :=
    most_le.mpr fun _ he => argument_le _ he
  have name (x : String) : cost u (.name x) = 0 := rfl
  cases hs <;>
    simpa [stmtCost, peak, peaks, stmtCount, listCount, RawStmt.exprs, name, most] using own

/-- **`paymentAt u` does not rise at the five sites**, for all charges `u` of calls. The scope need
not declare `#callValue`, although `declaredCallValue_of_bounds` supplies that premise. -/
theorem paymentAt_le (u : String → Nat) (sc : ElabScope) (h : RawExpr) (rest : List RawExpr)
    (res : Option (Var × PrimTy)) (w : Nat) (rn sf : Bool) :
    Sites h rest res w rn fun i => paymentAt u i sc ≤
      paymentAt u (.callRet callValueName (h :: rest) res w false false rn sf) sc where
  named _ _ := Nat.le_max_right _ _
  callee _ _ := by simp [paymentAt, stmtCost, peak, RawStmt.exprs, most, stmtCount, exprPotentials,
    Nat.le_max_left]
  member r r' g s hf hr hs := by
    refine Nat.le_trans (extCall_cost u hs) ?_
    have : cost u r' ≤ cost u h := by
      rcases hr with rfl | rfl
      · subst hf; exact Nat.le_add_left _ _
      · exact Nat.zero_le _
    exact Nat.max_le.mpr ⟨Nat.le_trans this (Nat.le_max_left _ _), Nat.le_max_right _ _⟩
  capture _ s := by
    rintro ⟨e, T, y, he, hs⟩
    have : cost u e ≤ exprPotentials (withCalls u) (h :: rest) := by
      rcases he with he | ⟨z, rfl⟩
      · exact argument_le _ he
      · exact Nat.zero_le _
    rcases hs with rfl | rfl | rfl <;>
      simpa [paymentAt, stmtCost, peak, RawStmt.exprs, most, stmtCount] using this
  destination _ _ _ := Nat.zero_le _

/-- **The five bounds at `sliced hoistWeights.call`**, a candidate middle component of the final
rank, where a slice is charged what its copy is. `paymentAt_le` asks nothing of the charges, so
nothing is left to discharge. -/
theorem sliced_stays (sc : ElabScope) (h : RawExpr) (rest : List RawExpr)
    (res : Option (Var × PrimTy)) (w : Nat) (rn sf : Bool) :
    Sites h rest res w rn fun i => Stays (paymentAt (sliced hoistWeights.call)) i sc
      (paymentAt (sliced hoistWeights.call)
        (.callRet callValueName (h :: rest) res w false false rn sf) sc) :=
  (paymentAt_le _ sc h rest res w rn sf).imp fun _ => stays_nat_iff.mpr

/-- **The five bounds for `LoopPayment.payment`**, the instance at the landed charges. -/
theorem payment_le (sc : ElabScope) (h : RawExpr) (rest : List RawExpr)
    (res : Option (Var × PrimTy)) (w : Nat) (rn sf : Bool) :
    Sites h rest res w rn fun i => payment i sc ≤
      payment (.callRet callValueName (h :: rest) res w false false rn sf) sc :=
  paymentAt_landed ▸ paymentAt_le hoistWeights.call sc h rest res w rn sf

-- The bound is reached: a slice as callee costs three in the parent and in the captured local.
example : let sc : ElabScope := { funs := [] }; let p := paymentAt (sliced hoistWeights.call)
    p (.stmt (.decl (.named "T") "f" (some (.call "#slice" [])))) sc = 3 ∧
    p (.callRet callValueName [.call "#slice" []] none 256 false false false false) sc = 3 := by
  decide

/-- info: 'Solidity.ElabKnotLaws.RankClosed.DeclaredCallValuePaymentCharges.Sites.of_bounds' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Sites.of_bounds
/-- info: 'Solidity.ElabKnotLaws.RankClosed.DeclaredCallValuePaymentCharges.paymentAt_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms paymentAt_le
/-- info: 'Solidity.ElabKnotLaws.RankClosed.DeclaredCallValuePaymentCharges.sliced_stays' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sliced_stays
/-- info: 'Solidity.ElabKnotLaws.RankClosed.DeclaredCallValuePaymentCharges.payment_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms payment_le

end Solidity.ElabKnotLaws.RankClosed.DeclaredCallValuePaymentCharges

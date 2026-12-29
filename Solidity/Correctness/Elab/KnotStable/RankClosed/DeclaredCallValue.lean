import Solidity.Correctness.Elab.KnotStable.DeclaredCallValue
import Solidity.Correctness.Elab.KnotStable.RankClosed.Dispatch

/-!
# The declared `#callValue` parent at `RankPotential.potential`

`potential C` meets every field of `CallArm.CallValueBounds` at each parent
`#callValue(h, rest…)`, in every scope that declares the name (`callValueBounds`), so
`RankCompose.DeclaredCallValue C (potential C)` holds for every contract (`declaredCallValue`).

The parent has the `Room` of `RankClosed.Dispatch` (`room`), so `callee`, `capture`,
`destination`, `member` and `memoryChain` are the clauses proved there for any bound with that room.
`named` and `captured` compare call reserves and are proved here (`named_lt`, `captured_lt`):
that of `#callValue` is nine units and one per argument, and that of any other name at most eight
units (`reserve_le`); `named` at `#callValue` itself decreases by the argument it drops.

This is one hypothesis on the way to `Solidity.Goals.elabKernelTotal`, which is not proved here.
-/
namespace Solidity.ElabKnotLaws.RankClosed.DeclaredCallValue
open Semantics ElabV2 ElabAgree ElabAgree.CallDispatchConditional CallArm RankPotential

variable {C : Contract} {sc : ElabScope} {h : RawExpr} {rest : List RawExpr}

/-- Every name but `#callValue` reserves at least one unit less than it. -/
theorem reserve_le {f : String} (hf : f ≠ callValueName) (n : Nat) :
    callReserve C f n ≤ 8 * unit C := by
  have : ElabCallHeight.cost f ≤ 8 := by
    unfold ElabCallHeight.cost
    split <;> first | exact absurd rfl hf | decide | (split <;> decide)
  simpa [callReserve, hf, Nat.mul_comm] using Nat.mul_le_mul_left (unit C) this

/-- The cost of the parent: nine units, one for each argument after the callee, and the
heaviest argument. -/
theorem parent_cost : callCost C sc callValueName (h :: rest) =
    9 * unit C + rest.length + max (weight C h) (weights C rest) := by
  have : callReserve C callValueName (rest.length + 1) = 9 * unit C + (rest.length + 1) := by
    simp [callReserve, show ElabCallHeight.cost callValueName = 9 from rfl, Nat.mul_comm]
  simp only [callCost, ne_eq, not_true_eq_false, false_and, if_false, call_weight,
    List.length_cons, this, weights]
  omega

/-- The parent has the room that the clauses of `RankClosed.Dispatch` use. -/
theorem room (sc : ElabScope) : Room C (h :: rest) (callCost C sc callValueName (h :: rest)) := by
  rw [parent_cost]
  simp only [Room, weights, unit]
  omega

/-- `named`: the same call without its first argument, also when `g` is `#callValue`
or a function in scope. -/
theorem named_lt (g : String) :
    callCost C sc g rest < callCost C sc callValueName (.name g :: rest) := by
  have := sixteen_le_unit (C := C)
  rw [parent_cost]
  by_cases hg : g = callValueName
  · subst hg
    simp only [callCost, ne_eq, not_true_eq_false, false_and, if_false,
      callReserve, if_true, show ElabCallHeight.cost callValueName = 9 from rfl, weight]
    omega
  · have := reserve_le (C := C) hg rest.length
    unfold callCost
    split
    · omega
    · rw [call_weight]; omega

/-- `captured`: the call through any name `g` on the remaining arguments. If `g` is
`#callValue` or another declared name, the statement owes its arguments and a constant only. -/
theorem captured_lt [FreshNames] (declared : sc.funs.any (·.1 == callValueName) = true)
    (res : Option (Var × PrimTy)) (g : String) :
    stmtCost C sc (candidateCall res rest g) < callCost C sc callValueName (h :: rest) := by
  have big := sixteen_le_unit (C := C)
  have call : charge C sc true (.call g rest) ≤ 8 * unit C + weights C rest := by
    by_cases hg : g = callValueName
    · subst hg
      simp only [charge, root, declared, or_true, if_true]
      split <;> omega
    · have := reserve_le (C := C) hg rest.length
      have := charge_le (C := C) (sc := sc) (d := true) (.call g rest)
      rw [call_weight] at this
      omega
  have args : charges C sc true rest ≤ weights C rest := charges_le.mpr fun e he =>
    Nat.le_trans (charge_le e) (weight_le_weights he)
  have name (x : String) : charge C sc true (.name x) = 1 := by simp [charge, hoistCost, weight]
  rw [parent_cost]
  cases res <;>
    simp only [candidateCall, stmtCost, own, nested, direct, ElabV3.statementCallExprs,
      RawStmt.exprs, charges, name] <;> omega

/-- **`potential C` meets `CallValueBounds`** at every parent `#callValue(h, rest…)`, in
every scope that declares the name. -/
theorem callValueBounds [FreshNames] (C : Contract) (h : RawExpr) (rest : List RawExpr)
    (res : Option (Var × PrimTy)) (w : Nat) (rn sf : Bool) (sc : ElabScope)
    (declared : sc.funs.all (·.1 != callValueName) = false) :
    CallValueBounds C (potential C) sc h rest res w rn
      (potential C (.callRet callValueName (h :: rest) res w false false rn sf) sc) where
  named g hg := by subst hg; exact named_lt g
  callee ty y := RankClosed.capture (room sc) ⟨h, _, y, .inl List.mem_cons_self, .inl rfl⟩
  captured k := captured_lt (by simpa using declared) res (seName k)
  member _ _ _ _ hf hr hs := RankClosed.member (room sc) (by rw [hf]) hr hs
  capture _ _ := RankClosed.capture (room sc)
  destination _ := RankClosed.destination (room sc)
  memoryChain _ _ dst _ _ _ ht names _ short scope hf :=
    RankClosed.memoryChain (room sc) dst ht names short scope hf

/-- **`DeclaredCallValue` at `potential`**, for every contract. -/
theorem declaredCallValue [FreshNames] (C : Contract) :
    RankCompose.DeclaredCallValue C (potential C) :=
  declaredCallValue_of_bounds C (callValueBounds C)

/-- info: 'Solidity.ElabKnotLaws.RankClosed.DeclaredCallValue.declaredCallValue' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms declaredCallValue

end Solidity.ElabKnotLaws.RankClosed.DeclaredCallValue

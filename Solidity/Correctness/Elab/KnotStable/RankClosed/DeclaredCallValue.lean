import Solidity.Correctness.Elab.KnotStable.DeclaredCallValue
import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential.Builtin

/-!
# The declared `#callValue` parent at `RankPotential.potential`

`potential C` meets every field of `CallArm.CallValueBounds` at each parent
`#callValue(h, rest…)`, in every scope that declares the name (`callValueBounds`), so
`RankCompose.DeclaredCallValue C (potential C)` holds for every contract (`declaredCallValue`).

Each field is one lemma on `stmtCost` and `callCost`, below the parent's `callCost`. The call
reserve of `#callValue` is nine units and one per argument, and that of any other name at most eight
(`reserve_le`); `named` at `#callValue` itself decreases by the argument it drops.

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

/-- A statement without blocks whose expressions are no heavier than an argument. -/
private theorem leaf_lt {s : RawStmt} (leaf : s.blocks = [])
    (own : ∀ e ∈ ElabV3.statementCallExprs s,
      weight C e ≤ max (weight C h) (weights C rest)) :
    stmtCost C sc s < callCost C sc callValueName (h :: rest) := by
  have := sixteen_le_unit (C := C)
  rw [parent_cost]
  refine stmtCost_lt (by omega) (fun e he => ?_) (by simp [leaf])
  have := own e he
  omega

/-- An operand of the parent is no heavier than its heaviest argument. -/
theorem operand_le {e : RawExpr} (he : Operand (h :: rest) e) :
    weight C e ≤ max (weight C h) (weights C rest) := by
  rcases he with he | ⟨z, rfl⟩
  · simpa only [weights] using weight_le_weights (C := C) he
  · have := weight_pos (C := C) h
    simp only [weight]; omega

/-- `capture`: a captured operand; the callee itself (`callee`) is one. -/
theorem capture_lt {s : RawStmt} (hs : Capture (Operand (h :: rest)) s) :
    stmtCost C sc s < callCost C sc callValueName (h :: rest) := by
  obtain ⟨e, T, y, he, hs⟩ := hs
  have := operand_le (C := C) he
  rcases hs with rfl | rfl | rfl <;> refine leaf_lt rfl ?_ <;>
    simp only [ElabV3.statementCallExprs, RawStmt.exprs, Option.toList, List.mem_singleton,
      forall_eq] <;> omega

/-- `callee`: the capture of the callee in a local of its function type. -/
theorem callee_lt (ty y : String) : stmtCost C sc (.decl (.named ty) y (some h)) <
    callCost C sc callValueName (h :: rest) :=
  capture_lt ⟨h, _, y, .inl List.mem_cons_self, .inl rfl⟩

/-- `destination`: the destination of a memory dispatch. -/
theorem destination_lt (T : RawTy) (y : String) : stmtCost C sc (.declMemory T y none) <
    callCost C sc callValueName (h :: rest) :=
  leaf_lt rfl (by simp [ElabV3.statementCallExprs, RawStmt.exprs])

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

/-- `member`: the external call `r.g(…)`, on `r` or on the contract's own address. -/
theorem member_lt {r r' : RawExpr} {g : String} {s : RawStmt}
    (hr : r' = r ∨ r' = .env .selfAddress) (hs : GeneratedExtCall r' g rest s) :
    stmtCost C sc s < callCost C sc callValueName (.field r g :: rest) := by
  have big := sixteen_le_unit (C := C)
  have recv : weight C r' ≤ weight C (.field r g) := by
    rcases hr with rfl | rfl <;> simp only [weight] <;> omega
  have args (e) (he : e ∈ rest) := weight_le_weights (C := C) he
  rw [parent_cost]
  cases hs
  all_goals
    refine stmtCost_lt (by omega) ?_ ?_
    · simp only [ElabV3.statementCallExprs, RawStmt.exprs, List.mem_cons]
      intro e he
      have := args e
      grind
    · simp only [RawStmt.blocks, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true]
      simp [stmtCost, own, nested, direct, ElabV3.statementCallExprs, RawStmt.exprs, charges,
        charge, hoistCost, weight]
      omega

/-- The chain of a memory dispatch costs at most one per test, the weight of the
tag and a constant. -/
theorem memoryChain_cost {tag : RawExpr} {dst : String} {as : List RawExpr} {fail : RawStmt}
    (names : DispatchNames as) (hf : fail = .revert ∨ fail = panicRevert) :
    ∀ cands : List (String × Nat), (∀ c ∈ cands, sc.funs.any (·.1 == c.1) = true) →
      stmtCost C sc (memoryChain tag dst as fail cands) ≤ cands.length + 11 + weight C tag
  | [], _ => by
    have := bytes_cost (C := C) ((encodePanic 0x51).map UInt8.toNat)
    rcases hf with rfl | rfl <;>
      simp only [memoryChain, panicRevert, List.foldr_nil, List.length_nil, stmtCost, own, nested,
        direct, ElabV3.statementCallExprs, RawStmt.exprs, charges, charge] <;> omega
  | (g, t) :: cands, scope => by
    have ih := memoryChain_cost names hf (tag := tag) (dst := dst) cands fun c hc =>
      scope c (List.mem_cons_of_mem _ hc)
    have low : weights C as ≤ 1 := weights_le.mpr fun a ha => by
      obtain ⟨x, rfl⟩ := names a ha; simp only [weight]; omega
    have known := scope (g, t) List.mem_cons_self
    have call : charge C sc true (.call g as) ≤ 9 := by
      simp only [charge, root, known, or_true, if_true]
      split <;> omega
    have name : charge C sc true (.name dst) = 1 := by simp [charge, hoistCost, weight]
    have pos := weight_pos (C := C) tag
    change stmtCost C sc (.ite (.binop .eqB tag (.num t)) [.assign (.name dst) (.call g as)]
      [memoryChain tag dst as fail cands]) ≤ _
    have inner : nestedList C sc [memoryChain tag dst as fail cands] ≤
        cands.length + 11 + weight C tag := nestedList_le.mpr (by simpa using ih)
    simp only [stmtCost, own, nested, direct, ElabV3.statementCallExprs, RawStmt.exprs, charges,
      charge, hoistCost, weight, binary, BinOp.shortCircuits, Bool.false_eq_true, if_false,
      List.length_cons]
    simp only [nestedList, own, nested, direct, ElabV3.statementCallExprs, RawStmt.exprs, charges,
      name] at inner ⊢
    omega

/-- `memoryChain`: the chain of tests, at most one per function of the contract. -/
theorem memoryChain_lt {tag : RawExpr} {dst : String} {as : List RawExpr} {fail : RawStmt}
    {cands : List (String × Nat)} (ht : Operand (h :: rest) tag) (names : DispatchNames as)
    (short : cands.length ≤ C.funs.length)
    (scope : ∀ c ∈ cands, sc.funs.any (·.1 == c.1) = true)
    (hf : fail = .revert ∨ fail = panicRevert) :
    stmtCost C sc (memoryChain tag dst as fail cands) <
      callCost C sc callValueName (h :: rest) := by
  have := memoryChain_cost (C := C) (tag := tag) (dst := dst) names hf cands scope
  have := operand_le (C := C) ht
  rw [parent_cost]
  unfold unit
  omega

/-- **`potential C` meets `CallValueBounds`** at every parent `#callValue(h, rest…)`, in
every scope that declares the name. -/
theorem callValueBounds [FreshNames] (C : Contract) (h : RawExpr) (rest : List RawExpr)
    (res : Option (Var × PrimTy)) (w : Nat) (rn sf : Bool) (sc : ElabScope)
    (declared : sc.funs.all (·.1 != callValueName) = false) :
    CallValueBounds C (potential C) sc h rest res w rn
      (potential C (.callRet callValueName (h :: rest) res w false false rn sf) sc) where
  named g hg := by subst hg; exact named_lt g
  callee := callee_lt
  captured k := captured_lt (by simpa using declared) res (seName k)
  member _ _ _ _ hf hr hs := by subst hf; exact member_lt hr hs
  capture _ _ := capture_lt
  destination _ := destination_lt
  memoryChain _ _ _ _ _ _ ht names _ short scope hf := memoryChain_lt ht names short scope hf

/-- **`DeclaredCallValue` at `potential`**, for every contract. -/
theorem declaredCallValue [FreshNames] (C : Contract) :
    RankCompose.DeclaredCallValue C (potential C) :=
  declaredCallValue_of_bounds C (callValueBounds C)

/-- info: 'Solidity.ElabKnotLaws.RankClosed.DeclaredCallValue.declaredCallValue' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms declaredCallValue

end Solidity.ElabKnotLaws.RankClosed.DeclaredCallValue

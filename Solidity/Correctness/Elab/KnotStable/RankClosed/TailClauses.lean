import Solidity.Correctness.Elab.KnotStable.HoistConversionConditional
import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential

/-!
# Where the call tail's clauses fail at the landed potential, and by how much

`RankPotential.potential_tailBounds` proves `TailBounds` at `potential C` and `Within C`: seven
fields of `HoistCallTailDecreases.CallTailBounds` as landed, and `callRet` and `dispatchTree`
under restrictions. This file settles those two without the restrictions, for every contract `C`,
on the cost functions `hoistCost`, `stmtCost` and `callCost`, to which `potential C` unfolds.

* `callRet` fails as landed (`callRet_fails`, `callRet_literal_fails`). `callRet_iff` and
  `callRet_callValue_iff` give the exact inequality where no declared function is entered.
* `dispatchTree` fails as landed (`dispatchTree_fails`), at a byte literal read as a call.
  `chain_lt` gives an inequality that is always enough, and `chain_iff` shows that it is exact at
  a nonempty chain that keeps failure data.
* `CallTailBounds` at `potential C` is therefore false (`no_callTailBounds`), so
  `callTailBelow_of_outputs`, which takes it whole, does not apply.
* `late_callValue` and `late_local` derive the restriction `¬ Early` of `TailBounds` from the
  route of a call through a function value.

`RankCompose.OpenRoutes.tail` still needs a composition that keeps the conditions of each route.
Nothing here is about the statement arm or proves `Solidity.Goals.elabKernelTotal`.
-/
namespace Solidity.ElabKnotLaws.RankClosed.TailClauses
open Semantics ElabV2 ElabV3.StructLiterals ElabAgree ElabAgree.HoistCallTailDecreases
  RankPotential CallArm

variable {C : Contract} {sc : ElabScope} {f : String} {args : List RawExpr}

/-! ## The restriction, from the route -/

/-- A call through the reserved name is not `Early`. -/
theorem late_callValue (args : List RawExpr) : ¬ Early callValueName args := by
  rintro (h | h)
  · exact absurd h (by decide)
  · simp [RawExpr.bytesLit?, callValueName, bytesLitName] at h

/-- Nor is a call of an undeclared name that production neither answers before the tail
(`generic`, `literal`, `later`) nor reads as a conversion (`unselected`). -/
theorem late_local (undeclared : sc.funs.all (·.1 != f) = true)
    (generic : Conversion.dedicated f args = false) (literal : (RawExpr.call f args).bytesLit? = none)
    (later : (sc.funs.all (·.1 != f) && Conversion.earlierBuiltin f) = false)
    (unselected : Conversion.select C sc f args = none) : ¬ Early f args := by
  rintro (rfl | h)
  · rw [undeclared, Bool.true_and] at later
    simp [Conversion.select, generic, literal, later, undeclared] at unselected
  · simp [literal] at h

/-! ## The captured result -/

/-- **The exact inequality behind `callRet`** where no declared function is entered: the
prepared call may weigh as much as the source call costs, and no more. -/
theorem callRet_iff {args' : List RawExpr}
    (entered : ¬ (f ≠ callValueName ∧ sc.funs.any (·.1 == f) = true)) :
    callCost C sc f args' < hoistCost C (.call f args) ↔
      weight C (.call f args') ≤ hoistCost C (.call f args) := by
  have := weight_pos (C := C) (.call f args')
  rw [callCost, if_neg entered]
  omega

/-- At `#callValue` the argument count is part of that inequality. -/
theorem callRet_callValue_iff {args' : List RawExpr} :
    callCost C sc callValueName args' < hoistCost C (.call callValueName args) ↔
      args'.length + weights C args' ≤ args.length + weights C args := by
  rw [callRet_iff (fun h => h.1 rfl),
    show hoistCost C (.call callValueName args) = weight C (.call callValueName args) from rfl,
    call_weight, call_weight]
  simp only [callReserve, if_true]
  omega

/-- **`callRet` fails as landed**, at every scope: `Prepared` admits two copies of the one
argument of `#callValue`. Production passes the source arguments there, which
`TailBounds.callRet` covers. -/
theorem callRet_fails (C : Contract) (sc : ElabScope) : ∃ args args' : List RawExpr,
    Prepared (Within C) args args' ∧
      ¬ callCost C sc callValueName args' < hoistCost C (.call callValueName args) := by
  refine ⟨[.num 0], [.num 0, .num 0], fun b hb => .inl (by simpa using hb), ?_⟩
  rw [callRet_callValue_iff]
  simp [weights]

/-- **`callRet` fails as landed at a byte literal**, even with its arguments as written, where
no function is named `#bytes`. Production answers the literal before the tail. -/
theorem callRet_literal_fails (undeclared : sc.funs.any (·.1 == bytesLitName) = false) :
    ¬ callCost C sc bytesLitName [] < hoistCost C (.call bytesLitName []) := by
  have := sixteen_le_unit (C := C)
  have cost : hoistCost C (.call bytesLitName []) = 8 := rfl
  have heavy : weight C (.call bytesLitName []) = unit C * 1 + 0 + 0 := rfl
  rw [callRet_iff (by simp [undeclared]), cost, heavy]
  omega

/-! ## The test chain -/

/-- A revert that keeps the panic data costs 10. -/
theorem panicRevert_cost : stmtCost C sc panicRevert = 10 := by
  have low := bytes_cost (C := C) ((encodePanic 0x51).map UInt8.toNat)
  have high : 9 ≤ hoistCost C (.bytesLit ((encodePanic 0x51).map UInt8.toNat)) := by
    refine Nat.le_trans ?_ (weights_lt_hoistCost _ _)
    have := weight_le_weights (C := C) (a := .num 0x51)
      (args := ((encodePanic 0x51).map UInt8.toNat).map .num) (List.mem_map.mpr ⟨_, by decide, rfl⟩)
    simp only [weight] at this
    omega
  have cost : stmtCost C sc panicRevert =
      1 + max (max (hoistCost C (.bytesLit ((encodePanic 0x51).map UInt8.toNat))) 0) 0 := rfl
  omega

/-- One test of the chain: the comparison, the candidate call and the tests after it. -/
private theorem chain_cons (tag : RawExpr) (dst : String) (as : List RawExpr) (fail : RawStmt)
    (c : String × Nat) (cands : List (String × Nat)) :
    stmtCost C sc (memoryChain tag dst as fail (c :: cands)) =
      1 + max (4 + weight C tag) (max (stmtCost C sc (.assign (.name dst) (.call c.1 as)))
        (stmtCost C sc (memoryChain tag dst as fail cands))) := by
  have := weight_pos (C := C) tag
  have cost : stmtCost C sc (memoryChain tag dst as fail (c :: cands)) =
      1 + max (max (4 + max (weight C tag) 1) 0)
        (max (max (stmtCost C sc (.assign (.name dst) (.call c.1 as))) 0)
          (max (stmtCost C sc (memoryChain tag dst as fail cands)) 0)) := rfl
  omega

/-- The candidate call of a test, on captured arguments, costs no more than the panic. -/
private theorem candidate_cost {g : String} (dst : String) (ys : List String)
    (declared : sc.funs.any (·.1 == g) = true) :
    stmtCost C sc (.assign (.name dst) (.call g (ys.map .name))) ≤ 10 := by
  have call := candidate_charge (C := C) (as := ys.map .name) declared (names_weights ys)
  have cost : stmtCost C sc (.assign (.name dst) (.call g (ys.map .name))) =
      1 + max (max 1 (max (charge C sc true (.call g (ys.map .name))) 0)) 0 := rfl
  omega

/-- **The cost of the test chain** grows by at most 1 for each candidate. `tree_cost` adds the
tag to the 10 of the last statement; the maximum here is what `chain_iff` needs. -/
theorem chain_cost (tag : RawExpr) (dst : String) (ys : List String) {fail : RawStmt}
    (last : fail ∈ [.revert, panicRevert]) {cands : List (String × Nat)}
    (declared : ∀ c ∈ cands, sc.funs.any (·.1 == c.1) = true) :
    stmtCost C sc (memoryChain tag dst (ys.map .name) fail cands) ≤
      cands.length + max 10 (4 + weight C tag) := by
  induction cands with
  | nil =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at last
    rcases last with rfl | rfl
    · have : stmtCost C sc (memoryChain tag dst (ys.map .name) .revert []) = 1 := rfl
      omega
    · have : stmtCost C sc (memoryChain tag dst (ys.map .name) panicRevert []) = 10 :=
        panicRevert_cost
      omega
  | cons c cands ih =>
    have := ih fun c hc => declared c (List.mem_cons_of_mem _ hc)
    have := candidate_cost (C := C) dst ys (declared c List.mem_cons_self)
    rw [chain_cons, List.length_cons]
    omega

/-- **An inequality that is enough for `dispatchTree`** at any call. -/
theorem chain_lt {tag : RawExpr} {fail : RawStmt} {cands : List (String × Nat)}
    (dst : String) (ys : List String) (last : fail ∈ [.revert, panicRevert])
    (declared : ∀ c ∈ cands, sc.funs.any (·.1 == c.1) = true)
    (room : cands.length + max 10 (4 + weight C tag) < hoistCost C (.call f args)) :
    stmtCost C sc (memoryChain tag dst (ys.map .name) fail cands) < hoistCost C (.call f args) :=
  Nat.lt_of_le_of_lt (chain_cost tag dst ys last declared) room

/-- **No weaker inequality is enough** for a chain that tests a candidate and keeps failure
data: `chain_lt` is exact there. -/
theorem chain_iff {tag : RawExpr} {cands : List (String × Nat)} (dst : String) (ys : List String)
    (some : cands ≠ []) (declared : ∀ c ∈ cands, sc.funs.any (·.1 == c.1) = true) :
    stmtCost C sc (memoryChain tag dst (ys.map .name) panicRevert cands) <
        hoistCost C (.call f args) ↔
      cands.length + max 10 (4 + weight C tag) < hoistCost C (.call f args) := by
  refine ⟨Nat.lt_of_le_of_lt ?_, chain_lt dst ys (by simp) declared⟩
  clear declared
  induction cands with
  | nil => exact absurd rfl some
  | cons c cands ih =>
    rw [chain_cons, List.length_cons]
    cases cands with
    | nil =>
      have : stmtCost C sc (memoryChain tag dst (ys.map .name) panicRevert []) = 10 :=
        panicRevert_cost
      simp only [List.length_nil]
      omega
    | cons d cands => have := ih (List.cons_ne_nil _ _); omega

/-- **`dispatchTree` fails as landed**, where no function is named `#bytes`: the clause reads the
empty byte literal as a call through a local, and the kept panic costs more than the literal.
Production answers the literal before the tail (`dispatch_literal_conflict`). -/
theorem dispatchTree_fails (C : Contract) (dst : String)
    (undeclared : sc.funs.all (·.1 != bytesLitName) = true) :
    Callee sc bytesLitName [] (.name bytesLitName) [] ∧
      ¬ stmtCost C sc (memoryChain (.name bytesLitName) dst [] panicRevert []) <
        hoistCost C (.call bytesLitName []) := by
  refine ⟨.inr ⟨undeclared, rfl, rfl⟩, ?_⟩
  have cost : hoistCost C (.call bytesLitName []) = 8 := rfl
  have : stmtCost C sc (memoryChain (.name bytesLitName) dst [] panicRevert []) = 10 :=
    panicRevert_cost
  omega

/-- The landed potential does not meet `CallTailBounds` as a whole, in any contract. -/
theorem no_callTailBounds (C : Contract) : ¬ CallTailBounds C (Within C) (potential C) := by
  intro b
  obtain ⟨args, args', prepared, fails⟩ := callRet_fails C { funs := [] }
  exact fails (b.callRet { funs := [] } callValueName args args' none 256 false prepared)

/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailClauses.late_callValue' depends on axioms:
  [propext] -/
#guard_msgs (whitespace := lax) in #print axioms late_callValue
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailClauses.late_local' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms late_local
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailClauses.callRet_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms callRet_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailClauses.callRet_callValue_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms callRet_callValue_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailClauses.callRet_fails' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms callRet_fails
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailClauses.callRet_literal_fails' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms callRet_literal_fails
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailClauses.chain_lt' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms chain_lt
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailClauses.chain_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms chain_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailClauses.dispatchTree_fails' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms dispatchTree_fails
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailClauses.no_callTailBounds' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms no_callTailBounds

end Solidity.ElabKnotLaws.RankClosed.TailClauses

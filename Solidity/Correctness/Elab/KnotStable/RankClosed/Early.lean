import Solidity.Correctness.Elab.KnotStable.RankCompose
import Solidity.Correctness.Elab.KnotStable.RankPotential.Outputs
import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential

/-!
# Three fields of `RankOpen` at the concrete potential

At `potential C` and the relation `Within C`, for every contract `C`:

* `potential_early`: the bounds of `erc7201` and `#bytesPrefix<n>`, one lemma for
  each constructor of `EarlyRequest` and `EarlyGenerated`;
* `potential_bounds`: the bounds of the structural traversal, arrays, byte literals
  and hashes, restated from `potential_memberBounds`;
* `potential_outputs`: the outputs of the measured knot, restated from
  `outputsWithin_knotWith`.

`rankOpen_of_routes_stmt` is conditional: it gives `RankOpen` from the call routes and
the statement arm, which both stay open here. The statement arm is not expected to hold at
this potential as landed: at an index into a `bytesN`, as in `require(x[y] == b)`, production
hoists an expression that `potential` does not put below the statement, and `own_conflict`
excludes every potential from meeting `StmtBounds` beside `MemberBounds` at `Within`. So the
potential or the relation may change, and the three fields are separate theorems.
Nothing here proves `Solidity.Goals.elabKernelTotal`.
-/
namespace Solidity.ElabKnotLaws.RankPotential
open Semantics ElabAgree ElabAgree.HoistBuiltinDecreases RankCompose

variable {C : Contract} {sc : ElabScope}

/-- A call of `#bytesPrefix<n>` costs at least two units more than its argument weighs. -/
theorem prefix_cost {f : String} (hf : f.startsWith "#bytesPrefix" = true) (a : RawExpr) :
    2 * unit C + weight C a ≤ hoistCost C (.call f [a]) := by
  have two : 2 ≤ ElabCallHeight.cost f := by
    unfold ElabCallHeight.cost; split <;> first | decide | simp [hf]
  have other {g : String} (hg : g.startsWith "#bytesPrefix" = false) : f ≠ g := by
    rintro rfl; rw [hf] at hg; cases hg
  have adr : f ≠ "address" :=
    other (HoistConditional.prefix_first_ne_export _ _ (by decide) (by decide))
  have lit : f ≠ bytesLitName := other (by unfold bytesLitName; decide)
  have := Nat.mul_le_mul_left (unit C) two
  simp only [hoistCost, RawExpr.bytesLit?, adr, beq_iff_eq, lit, if_false, false_or,
    Option.isSome_none, Bool.false_eq_true, call_weight, callReserve, weights]
  omega

/-- **`EarlyRequest.erc7201`**: the masking expression reserves five units, the call eight. -/
theorem early_erc7201 (a : RawExpr) :
    potential C (.hoist (erc7201Synth a)) sc < potential C (.hoist (.call "erc7201" [a])) sc := by
  have := sixteen_le_unit (C := C)
  have low : weight C (erc7201Synth a) < weight C (.call "erc7201" [a]) := by
    unfold erc7201Synth
    simp only [weight.eq_def C (.binop ..), weight.eq_def C (.num _), binary, BinOp.shortCircuits,
      Bool.false_eq_true, if_false, weights,
      call_weight_of_cost (C := C) (f := "uint256") (n := 1) rfl (by decide),
      call_weight_of_cost (C := C) (f := "keccak256") (n := 1) rfl (by decide),
      call_weight_of_cost (C := C) (f := "abi.encode") (n := 1) rfl (by decide),
      call_weight_of_cost (C := C) (f := "erc7201") (n := 8) rfl (by decide)]
    omega
  exact low

/-- **`EarlyRequest.prefixWord`**: the final conversion of the word. -/
theorem early_prefixWord {f : String} (a : RawExpr) {n : Nat} (w : String)
    (hf : f.startsWith "#bytesPrefix" = true) (hn : n ≤ 32) :
    potential C (.hoist (.call (tyName .uint (8 * n)) [.name w])) sc <
      potential C (.hoist (.call f [a])) sc := by
  have cast := prefix_cast_weight (C := C) "uint8" (.num 0) hn w
  have one : weight C (.call "uint8" [.num 0]) = unit C + 1 := by
    rw [call_weight_of_cost (n := 1) rfl (by decide)]; simp only [weights, weight]; omega
  have reserve := prefix_cost (C := C) hf a
  have := sixteen_le_unit (C := C)
  show hoistCost C (.call (tyName .uint (8 * n)) [.name w]) < hoistCost C (.call f [a])
  refine Nat.lt_of_le_of_lt (hoistCost_le _) (Nat.lt_of_lt_of_le ?_ reserve)
  omega

/-- **`EarlyGenerated.prefixBytes`**: the byte capture of the hoisted operand. -/
theorem early_prefixBytes {f : String} {a a' : RawExpr} (x : String)
    (hf : f.startsWith "#bytesPrefix" = true) (h : Within C (HoistBytesPrefix.operand a) a') :
    potential C (.stmt (.declMemory (.named "bytes") x (some a'))) sc <
      potential C (.hoist (.call f [a])) sc := by
  have reserve := prefix_cost (C := C) hf a
  have := sixteen_le_unit (C := C)
  have unwrapped : weight C (HoistBytesPrefix.operand a) ≤ weight C a := by
    unfold HoistBytesPrefix.operand
    split
    · simp only [call_weight, weights]; omega
    · exact Nat.le_refl _
  simp only [Within] at h
  refine Nat.lt_of_lt_of_le (?_ : stmtCost C sc _ < _) reserve
  statement_cost

/-- **`EarlyGenerated.prefixStep`**: the word's declaration and its byte steps. -/
theorem early_prefixStep {f w b : String} (a : RawExpr) {n : Nat} {s : RawStmt}
    (hf : f.startsWith "#bytesPrefix" = true) (hs : s ∈ HoistBytesPrefix.stmts w b n) :
    potential C (.stmt s) sc < potential C (.hoist (.call f [a])) sc := by
  have reserve := prefix_cost (C := C) hf a
  have := sixteen_le_unit (C := C)
  refine Nat.lt_of_lt_of_le (?_ : stmtCost C sc _ < _) reserve
  simp only [HoistBytesPrefix.stmts, List.mem_cons, List.mem_map] at hs
  rcases hs with rfl | ⟨i, _, rfl⟩
  · statement_cost
  · have value : weight C (.call "uint8" [.index (.name b) (.num i)]) = unit C + 2 := by
      rw [call_weight_of_cost (n := 1) rfl (by decide)]; simp only [weights, weight]; omega
    unfold HoistBytesPrefix.step
    generalize RawExpr.call "uint8" [.index (.name b) (.num i)] = e at value
    statement_cost

/-- **The field `RankOpen.early`** at the concrete potential, in full. -/
theorem potential_early (C : Contract) :
    BuiltinBoundsV2 EarlyRequest (EarlyGenerated (Within C)) (potential C) where
  request _ _ _
    | .erc7201 a => early_erc7201 a
    | .prefixWord a w hf hn => early_prefixWord a w hf hn
  statement _ _ _
    | .prefixBytes x hf h => early_prefixBytes x hf h
    | .prefixStep a hf _ hs => early_prefixStep a hf hs

/-- **The field `RankOpen.bounds`** at the concrete potential. -/
theorem potential_bounds (C : Contract) :
    BuiltinBoundsV2 (MemberRequest C) (Generated (Within C)) (potential C) :=
  (potential_memberBounds C).version2

variable [FreshNames]

/-- **The field `RankOpen.outputs`** at the concrete potential. -/
theorem potential_outputs (C : Contract) :
    OutputsWithin (Within C) (knotWith (ElabV3.weightedRank C (potential C)) C) :=
  outputsWithin_knotWith _ C

/-- **`RankOpen` at the concrete potential, conditional on two open hypotheses**: the call
routes at the measured knot (`routes`) and the whole statement arm (`stmt`). Neither is
proved here, and `stmt` may fail at this potential (see the header), so this does not
prove `Solidity.Goals.elabKernelTotal`. -/
theorem rankOpen_of_routes_stmt (C : Contract)
    (routes : OpenRoutes C (potential C) (knotWith (ElabV3.weightedRank C (potential C)) C))
    (stmt : StmtArmConditional.StmtSelectedDecreases C (potential C)) :
    RankOpen C (Within C) (potential C) where
  bounds := potential_bounds C
  early := potential_early C
  outputs := potential_outputs C
  routes := routes
  stmt := stmt

/-- info: 'Solidity.ElabKnotLaws.RankPotential.potential_early' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms potential_early

/-- info: 'Solidity.ElabKnotLaws.RankPotential.rankOpen_of_routes_stmt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rankOpen_of_routes_stmt

end Solidity.ElabKnotLaws.RankPotential

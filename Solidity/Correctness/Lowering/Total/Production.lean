import Solidity.Correctness.Lowering.Total.Contract

/-! E2D: the production loop lowering implements the frozen relation `LowersTo`.

The totalized production family `lowerList`/`lowerStmt`/`lowerLoop` is the unique
fixpoint of the kernel step (`LowerKernel.fixed`, `LowerKernel.contractive`), and
`derive` iterates that same step from the refusing triple. So below its depth a
derivation is the production family, as whole `LowerM` computations: for every
return-slot list, every admitted or refused constructor, every loop-flag state,
reader scope, locals, fresh counter and callee memo. No premise on the input,
the name supply or the outcome is used, and nothing here is about the meaning of
the lowered program. -/
namespace Solidity.Correctness.Lowering.Total

open Solidity.LowerKernel

/-- **Production lowering implements `LowersTo`** (e2d-loops-production): every
successful `lowerLoops` run, at every spelling of fresh names, return-slot list,
raw input, reader scope and complete incoming state, is in the frozen relation,
with its exact output and complete outgoing state. The depth is read off the
input's syntax alone: a derivation of depth `d` is the production family at
every argument of measure below `d`. -/
theorem universalProducerCorrect : UniversalProducerCorrect := by
  intro input output run
  letI : FreshNames := input.names
  have production (d : Nat) :
      (∀ rs ss, listMeasure ss < d → (derive d).list rs ss = lowerList rs ss) ∧
      (∀ rs s, stmtMeasure s < d → (derive d).stmt rs s = lowerStmt rs s) ∧
      (∀ rs s, loopMeasure s < d → (derive d).loop rs s = lowerLoop rs s) := by
    induction d with
    | zero =>
      exact ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ h => absurd h (Nat.not_lt_zero _),
        fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ d ih =>
      have below (n : Nat) (hn : n ≤ d) :=
        contractive n (derive d).list lowerList (derive d).stmt lowerStmt (derive d).loop lowerLoop
          (fun rs ss h => ih.1 rs ss (Nat.lt_of_lt_of_le h hn))
          (fun rs s h => ih.2.1 rs s (Nat.lt_of_lt_of_le h hn))
          (fun rs s h => ih.2.2 rs s (Nat.lt_of_lt_of_le h hn))
      exact ⟨fun rs ss h => ((below _ (Nat.le_of_lt_succ h)).1 rs ss rfl).trans (fixed.1 rs ss).symm,
        fun rs s h => ((below _ (Nat.le_of_lt_succ h)).2.1 rs s rfl).trans (fixed.2.1 rs s).symm,
        fun rs s h => ((below _ (Nat.le_of_lt_succ h)).2.2 rs s rfl).trans (fixed.2.2 rs s).symm⟩
  refine ⟨listMeasure input.raw + 1, ?_⟩
  rw [(production _).1 input.returnSlots input.raw (Nat.lt_succ_self _)]
  exact run

/-- Below a syntax-bound derivation depth, all three production families agree
as whole LowerM computations, for every incoming flag and elaborator state. -/
theorem derive_eq_production_below [FreshNames] (depth : Nat) :
    (∀ (rs : Option (List String)) (ss : List RawStmt), listMeasure ss < depth →
      (derive depth).list rs ss = lowerList rs ss) ∧
    (∀ (rs : Option (List String)) (s : RawStmt), stmtMeasure s < depth →
      (derive depth).stmt rs s = lowerStmt rs s) ∧
    (∀ (rs : Option (List String)) (s : RawStmt), loopMeasure s < depth →
      (derive depth).loop rs s = lowerLoop rs s) := by
  induction depth with
  | zero =>
    exact ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ depth ih =>
    have below (n : Nat) (hn : n ≤ depth) :=
      contractive n (derive depth).list lowerList (derive depth).stmt lowerStmt (derive depth).loop lowerLoop
        (fun rs ss h => ih.1 rs ss (Nat.lt_of_lt_of_le h hn))
        (fun rs s h => ih.2.1 rs s (Nat.lt_of_lt_of_le h hn))
        (fun rs s h => ih.2.2 rs s (Nat.lt_of_lt_of_le h hn))
    exact ⟨fun rs ss h => ((below _ (Nat.le_of_lt_succ h)).1 rs ss rfl).trans (fixed.1 rs ss).symm,
      fun rs s h => ((below _ (Nat.le_of_lt_succ h)).2.1 rs s rfl).trans (fixed.2.1 rs s).symm,
      fun rs s h => ((below _ (Nat.le_of_lt_succ h)).2.2 rs s rfl).trans (fixed.2.2 rs s).symm⟩

/-- The list-family projection of the public whole-computation equality. -/
theorem derive_list_eq_lowerList [FreshNames] (depth : Nat) (rs : Option (List String))
    (ss : List RawStmt) (below : listMeasure ss < depth) :
    (derive depth).list rs ss = lowerList rs ss :=
  (derive_eq_production_below depth).1 rs ss below

/-- The statement-family projection includes both admitted and refused inputs. -/
theorem derive_stmt_eq_lowerStmt [FreshNames] (depth : Nat) (rs : Option (List String))
    (s : RawStmt) (below : stmtMeasure s < depth) :
    (derive depth).stmt rs s = lowerStmt rs s :=
  (derive_eq_production_below depth).2.1 rs s below

/-- The loop-family projection retains arbitrary incoming loop flags. -/
theorem derive_loop_eq_lowerLoop [FreshNames] (depth : Nat) (rs : Option (List String))
    (s : RawStmt) (below : loopMeasure s < depth) :
    (derive depth).loop rs s = lowerLoop rs s :=
  (derive_eq_production_below depth).2.2 rs s below

end Solidity.Correctness.Lowering.Total

import Solidity.Correctness.Elab.KnotStable.HoistBuiltinDecreases
import Solidity.Correctness.Elab.KnotStable.HoistBuiltinDecreases.EncodingNesting

/-! `BuiltinBounds` is satisfiable for every hoisted output. That instance is no
`rankV3`: it conflicts with a statement's descent to its initializer, which
needs a relation `R` bounding the outputs. -/
namespace Solidity.Examples.ElabTotal.HoistBuiltinDecreases
open Semantics ElabAgree.HoistBuiltinDecreases ElabCallHeight

/-- Height on expressions and zero on statements. -/
def simple : Potential
  | .hoist e, _ => height e
  | _, _ => 0

theorem simple_bounds : BuiltinBounds (fun _ _ => True) simple where
  request _ e a h := by
    change height a < height e
    cases h with
    | operand h =>
      have := mem_height_le h
      cases e with
      | call f args =>
        have : 0 < cost f := by unfold cost; split <;> first | decide | (split <;> decide)
        simp only [operands, height] at *; omega
      | _ => simp only [operands, heights, height, List.not_mem_nil] at * <;> omega
    | named f ns args args' h =>
      have : heights args' ≤ max 1 (heights args) := by
        induction args' with
        | nil => exact Nat.zero_le _
        | cons a as ih =>
          have := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
          have : height a ≤ max 1 (heights args) := by
            rcases h a List.mem_cons_self with h | rfl
            · exact Nat.le_trans (mem_height_le h) (Nat.le_max_right ..)
            · exact Nat.le_max_left ..
          simp only [heights]; omega
      simp only [height]; omega
    | ecrecover args =>
      have : cost "ecrecover" = 2 ∧ cost "abi.encode" = 1 := ⟨rfl, rfl⟩
      simp only [height]; omega
  statement _ e _ _ := height_pos e

/-- If every output is admitted, no potential also descends from a memory
declaration to its initializer: the hash input may be the call itself. -/
theorem unbounded_outputs_conflict {p : Potential} (B : BuiltinBounds (fun _ _ => True) p)
    (sc : ElabScope) :
    ¬∀ T x e, p (.hoist e) sc < p (.stmt (.declMemory T x (some e))) sc := fun init =>
  Nat.lt_asymm (init _ "x" _) (B.statement sc (.call "keccak256" [.num 0]) _
    (.hashBytes .keccak "x" trivial))

/-- The loop descent `encoding_unbounded` assumes holds for syntax size, so
its refutation is not vacuous. -/
theorem size_loop (a : RawLoopSpec) (c : RawExpr) (body : List RawStmt) (s : RawStmt)
    (h : s ∈ body) : sizeOf s < sizeOf (RawStmt.whileLoop a c body) := by
  have := List.sizeOf_lt_of_mem h
  simp only [RawStmt.whileLoop.sizeOf_spec]
  omega

/-- info: 'Solidity.ElabAgree.HoistBuiltinDecreases.callEntry_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms callEntry_below
/-- info: 'Solidity.Examples.ElabTotal.HoistBuiltinDecreases.simple_bounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms simple_bounds
/-- info: 'Solidity.Examples.ElabTotal.HoistBuiltinDecreases.unbounded_outputs_conflict' depends on axioms: [propext] -/
#guard_msgs in #print axioms unbounded_outputs_conflict
/-- info: 'Solidity.ElabAgree.HoistBuiltinDecreases.encoding_unbounded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms encoding_unbounded

end Solidity.Examples.ElabTotal.HoistBuiltinDecreases

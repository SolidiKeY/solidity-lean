import Solidity.Correctness.Elab.KnotStable.StmtDecreases
import Solidity.Correctness.Elab.KnotStable.StmtDecreases.LoopWeight

/-! `StmtBounds` is satisfiable: a statement weight that counts source loops
twice, with every request at zero, meets every inequality together. Blocks,
source loops and declarations without an initializer then decrease with no other
premise, and the other families where their prepared expressions are `quiet`. A
constant potential fails. A zero request
makes `own` trivial, so this shows consistency, not a rank that also serves the
hoist arm; it is not `rankV3`. -/
namespace Solidity.Examples.ElabTotal.StmtDecreases
open Semantics ElabV2 ElabAgree.StmtArmConditional ElabAgree.StmtDecreases

/-- The loop weight; requests cost nothing. -/
def weight : Call → ElabScope → Nat
  | .stmt s, _ => loopWeight s
  | _, _ => 0

theorem weight_bounds (C : Contract) [FreshNames] : StmtBounds C weight where
  block _ _ t ht := by
    have le := loopWeight_mem ht
    simp only [weight, loopWeight]
    omega
  branch _ _ _ _ _ h := by
    rcases h with h | h <;> have le := loopWeight_mem h <;> simp only [weight, loopWeight] <;> omega
  body _ _ _ _ t ht := by
    have le := loopWeight_mem ht
    simp only [weight, loopWeight]
    omega
  loop s s' _ _ ss source prep low t ht := by
    obtain ⟨_, _, h₁, h₂, h₃⟩ := prep
    obtain ⟨_, _, _, _, run⟩ := low
    have control : s'.control = s.control :=
      (bytes_control h₃).trans ((mapExprs_control h₂).trans (mapExprs_control h₁))
    have kept : sourceLoop s' = true := by
      cases s <;> cases s' <;> first | rfl | (cases control; done) | (cases source; done)
    have less := lowerLoops_lighter s' kept _ _ _ _ _ ss run
    rw [loopWeight_control control] at less
    exact Nat.lt_of_le_of_lt (loopWeight_mem ht) less
  clause _ _ _ _ _ _ _ _ _ _ _ _ _ := loopWeight_pos _
  own s _ _ _ _ _ _ _ _ _ _ := loopWeight_pos s
  unchecked ss body _ lowered t ht := by
    have le := loopWeight_mem ht
    have same := uncheck_weight _ ss body rfl lowered
    simp only [weight, loopWeight]
    omega
  checked _ _ _ _ t ht := by
    have le := loopWeight_mem ht
    simp only [weight, loopWeight]
    omega

/-- A potential that ignores its entry pays for no nested statement. -/
example (C : Contract) [FreshNames] (n : Nat) (sc : ElabScope) : ¬StmtBounds C fun _ _ => n := fun b =>
  Nat.lt_irrefl _ (b.block [.brk] sc .brk (by simp))

variable (C : Contract) [FreshNames]

/-- The three families at the concrete weight, from every reader, state and memo. -/
theorem weight_selected (ss : List RawStmt) (o : OFMode) (sc st memo) :
    StmtSelectedDecreasesAt C weight (.block ss) sc st memo ∧
      StmtSelectedDecreasesAt C weight (.unchecked ss) sc st memo ∧
      StmtSelectedDecreasesAt C weight (.checked o ss) sc st memo :=
  ⟨block (weight_bounds C) ss sc st memo, unchecked (weight_bounds C) ss sc st memo,
    checked (weight_bounds C) o ss sc st memo⟩

/-- Every source loop at the concrete weight. -/
theorem weight_loop (s : RawStmt) (sc st memo) (source : sourceLoop s = true) :
    StmtSelectedDecreasesAt C weight s sc st memo := loop (weight_bounds C) s sc st memo source

/-- A root whose condition is `quiet` after every preprocessing: branches are arbitrary. -/
theorem weight_if (t e : List RawStmt) (sc st memo) :
    StmtSelectedDecreasesAt C weight (.ite (.bool true) t e) sc st memo := by
  refine conditional (weight_bounds C) _ t e sc st memo ?_
  rintro c' ⟨s₁, s₂, s₃, h₁, h₂, h₃, h₄⟩
  cases h₁
  have fn : fnPure C st.1 (.bool true) = .ok (.bool true) := by
    simp [fnPure, pure, Except.pure]
  have bytes : bytesPure C st.1 (.bool true) = .ok (.bool true) := by
    simp [bytesPure, pure, Except.pure]
  have narrow : narrowPure C sc.unchecked st.1 (.bool true) = .ok (.bool true) := by
    simp [narrowPure, pure, Except.pure]
  simp only [RawStmt.mapExprsM, fn, bind, Except.bind, pure, Except.pure] at h₂
  cases h₂
  simp only [bytesStmt, RawStmt.mapExprsM, bytes, bind, Except.bind, pure, Except.pure] at h₃
  cases h₃
  simp only [RawStmt.mapExprsM, narrow, bind, Except.bind, pure, Except.pure] at h₄
  cases h₄
  rfl

/-- A called condition is `quiet` and requests itself; a conditional expression is not. -/
example (f : String) (as : List RawExpr) (a b : RawExpr) :
    quiet (.call f as) = true ∧ requests C (.call f as) = [.call f as] ∧
      quiet (.ternary (.call f as) a b) = false := by
  simp [quiet, requests]

/-- info: 'Solidity.Examples.ElabTotal.StmtDecreases.weight_selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms weight_selected

/-- info: 'Solidity.Examples.ElabTotal.StmtDecreases.weight_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms weight_loop

/-- info: 'Solidity.Examples.ElabTotal.StmtDecreases.weight_if' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms weight_if

end Solidity.Examples.ElabTotal.StmtDecreases

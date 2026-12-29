import Solidity.Correctness.Lowering.Loops.OutputShape

/-! # The output shape of loop lowering, on one nested loop

`nested_shape` applies `lowerLoops_structured` and `lowerLoops_noReturnInLoop` to a nested loop with
`break`, `continue` and `return`. `not_structured` and `returnInLoop` lower a `for` header that a
premise excludes: the output violates `Structured`, or `NoReturnInLoop`. -/
namespace Solidity.Examples.Lowering.Loops.OutputShape

open Solidity.LowerKernel Solidity.Correctness.Lowering.Total
open Solidity.Correctness.Lowering.Loops.OutputShape

/-- The run of `lowerLoops` on `ss`, in a function without return variables. -/
def lowering (ss : List RawStmt) :=
  (((lowerLoops (some []) ss).run { funs := [] }).run ([], 0)).run {}

local macro "lower" : tactic => `(tactic| (
  unfold lowering lowerLoops
  rw [← derive_list_eq_lowerList _ _ _ (Nat.lt_succ_self _)]
  rfl))

/-- `for (x = false; ; ) { for (; ; x = true) { if (a) break; if (b) continue; return; } }` -/
def nested : List RawStmt := [.forLoop {} [.setBool "x" false] none [] [.forLoop {} [] none
  [.setBool "x" true] [.ite (.name "a") [.brk] [], .ite (.name "b") [.cont] [], .ret none]]]

/-- `Holds` of the nodes of `nested`, one by one. -/
local macro "holds" : tactic => `(tactic| (
  simp only [Headers, NoTryInLoop, nested, RawStmt.setBool, All, List.forall_mem_singleton]
  repeat' first
    | exact trivial
    | exact fun _ => Bool.false_ne_true | exact fun _ => rfl
    | constructor | simp [RawStmt.blocks, All]))

/-- Before lowering, `nested` violates both predicates. -/
theorem nested_input : ¬ Structured nested ∧ ¬ NoReturnInLoop nested := by
  refine ⟨fun h => match h _ (.head _) with | ⟨h, _⟩ => h, fun h => ?_⟩
  have ⟨_, k⟩ := h _ (.head _)
  have ⟨_, k⟩ := k _ (.tail _ (.head _)) _ (.head _)
  exact match k _ (.tail _ (.head _)) _ (.tail _ (.tail _ (.head _))) with | ⟨h, _⟩ => h rfl rfl

theorem nested_shape : ∃ out s memo, lowering nested = .ok ((out, s), memo) ∧
    Structured out ∧ NoReturnInLoop out := by
  have ok : (lowering nested).isOk := by lower
  match run : lowering nested, ok with
  | .ok _, _ => exact ⟨_, _, _, rfl, lowerLoops_structured run (by holds),
      lowerLoops_noReturnInLoop run (by holds) (by holds)⟩

/-- `for (while (true) {} ; ; ) {}` keeps its `while`. -/
theorem not_structured : ∃ out, ¬ Structured out ∧
    lowering [.forLoop {} [.whileLoop {} (.bool true) []] none [] []] = .ok ((out, [], 0), {}) := by
  refine ⟨[.block [.whileLoop {} (.bool true) [], .loop {} (.bool true) []]], fun h => ?_, by lower⟩
  have ⟨_, h⟩ := h _ (.head _)
  exact match h _ (.head _) _ (.head _) with | ⟨h, _⟩ => h

/-- `for ( ; ; return) {}` keeps its `return`, now in the loop's body. -/
theorem returnInLoop : ∃ out, ¬ NoReturnInLoop out ∧
    lowering [.forLoop {} [] none [.ret none] []] = .ok ((out, [], 0), {}) := by
  refine ⟨[.loop {} (.bool true) [.ret none]], fun h => ?_, by lower⟩
  have ⟨_, h⟩ := h _ (.head _)
  exact match h _ (.head _) _ (.head _) with | ⟨h, _⟩ => h rfl rfl

#print axioms nested_input
#print axioms nested_shape
#print axioms not_structured
#print axioms returnInLoop

end Solidity.Examples.Lowering.Loops.OutputShape

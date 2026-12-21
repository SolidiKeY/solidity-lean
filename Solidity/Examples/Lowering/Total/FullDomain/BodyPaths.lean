import Solidity.Correctness.Lowering.Total.ConstructorPlacement
import Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.Nat
import Solidity.Semantics.ExecutionObservation
import Solidity.Correctness.Lowering.Total.LoopExhaustionReference
import Solidity.Goals.ElabTotal
import Solidity.Correctness.Lowering.Sim.Expr.Operand
import Solidity.Syntax.Elab.MeasureV2

/-! Kernel-checked structural lookup controls; no decoder or semantic claims. -/
namespace Solidity.Examples.Lowering.Total.FullDomain.BodyPaths

open Correctness.Lowering.Total.Decode.FullDomain.V2
open Correctness.Lowering.Total.Decode.FullDomain.V2.BodyPaths


-- Expose one recursive layer, then normalize its finite positional children.
local macro "reduce_body_paths" : tactic => `(tactic| (
  repeat (rw [enumerate] <;> dsimp only [children, edges, bodyChild, RawStmt.blocks,
    List.zipIdx, List.attach, List.attachWith, List.pmap, List.flatMap,
    List.flatten, List.map, List.append, HAppend.hAppend, Append.append,
    instDecidableEqOFMode, OFMode.ctorIdx, ite, dite, Option.toList, Option.bind_eq_bind,
    Option.bind, List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil])
  all_goals rfl))

/-- Nested blocks retain the full outer-to-inner path and empty leaf. -/
example : enumerate [.block [.unchecked []]] =
    [([], [.block [.unchecked []]]), ([(0, .block)], [.unchecked []]),
     ([(0, .block), (0, .unchecked)], [])] := by
  reduce_body_paths

/-- Equal bodies at different statement slots remain separate occurrences. -/
example : enumerate [.block [], .block []] =
    [([], [.block [], .block []]), ([(0, .block)], []), ([(1, .block)], [])] := by
  reduce_body_paths

/-- Both checked identities select their own body, including an empty body. -/
example : enumerate [.checked .checking [], .checked .ignoring []] =
    [([], [.checked .checking [], .checked .ignoring []]),
     ([(0, .checked .checking)], []), ([(1, .checked .ignoring)], [])] := by
  reduce_body_paths

/-- A for loop retains initialization, update, and body as distinct paths. -/
example : enumerate [.forLoop {} [] none [] []] =
    [([], [.forLoop {} [] none [] []]), ([(0, .forInit)], []),
     ([(0, .forUpdate)], []), ([(0, .forBody)], [])] := by
  reduce_body_paths

/-- Header/body ordering is also checked with distinct child contents. -/
example :
    bodyAt [.forLoop {} [.brk] none [.cont] [.revert]] [(0, .forInit)] = some [.brk] ∧
    bodyAt [.forLoop {} [.brk] none [.cont] [.revert]] [(0, .forUpdate)] = some [.cont] ∧
    bodyAt [.forLoop {} [.brk] none [.cont] [.revert]] [(0, .forBody)] = some [.revert] :=
  ⟨rfl, rfl, rfl⟩

/-- All four empty try branches are successful, separately tagged occurrences. -/
example : enumerate [.tryCall (.name "x") "f" [] [] [] [] none [] []] =
    [([], [.tryCall (.name "x") "f" [] [] [] [] none [] []]),
     ([(0, .tryOk)], []), ([(0, .tryError)], []),
     ([(0, .tryPanic)], []), ([(0, .tryOther)], [])] := by
  reduce_body_paths

/-- Branches and all three loop-body constructors preserve empty children. -/
example :
    ([(0, .ifThen)], []) ∈ enumerate [.ite (.name "c") [] []] ∧
    ([(0, .ifElse)], []) ∈ enumerate [.ite (.name "c") [] []] ∧
    ([(0, .whileBody)], []) ∈ enumerate [.whileLoop {} (.name "c") []] ∧
    ([(0, .doBody)], []) ∈ enumerate [.doWhile {} [] (.name "c")] ∧
    ([(0, .loopBody)], []) ∈ enumerate [.loop {} (.name "c") []] := by
  simp only [mem_enumerate_iff]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The empty root is a successful occurrence even with no statements. -/
example : enumerate [] = [([], [])] := by
  reduce_body_paths

/-- Bad statement slots, wrong constructor edges, wrong checked modes, and
steps beyond an empty child all fail the exact published lookup. -/
example :
    bodyAt [.block []] [(1, .block)] = none ∧
    bodyAt [.block []] [(0, .ifThen)] = none ∧
    bodyAt [.checked .checking []] [(0, .checked .ignoring)] = none ∧
    bodyAt [.checked .ignoring []] [(0, .checked .checking)] = none ∧
    bodyAt [.block []] [(0, .block), (0, .block)] = none := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Failed lookups cannot appear in the enumeration, for any claimed body. -/
example (body : List RawStmt) :
    ([(0, .checked .ignoring)], body) ∉ enumerate [.checked .checking []] := by
  rw [mem_enumerate_iff]
  simp only [bodyAt, bodyChild, List.getElem?_cons_zero, Option.bind_eq_bind,
    Option.bind_some, reduceCtorEq, ↓reduceIte, Option.bind_none, not_false_eq_true]

end Solidity.Examples.Lowering.Total.FullDomain.BodyPaths

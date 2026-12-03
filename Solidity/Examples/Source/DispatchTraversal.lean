import Solidity.Source.AssumptionV2.DispatchTraversal

namespace Solidity.Examples.Source.DispatchTraversal
open Solidity.Source Solidity.Source.AssumptionV2 Solidity.Source.AssumptionV2.Traversal
open Solidity.Roadmap Solidity.Source.EM

/-- A concrete allocation control through actual refusal extraction: the
selected internal child carries the decoded reference and the changed heap. -/
example {E} (G : Glob E) (program : Program G.prog) plan
    (n F path calls d) (before : State E []) receipt
    (picked : G.pickFn F ([0, 0, 0, 0] ++ List.replicate 31 0 ++ [32] ++ List.replicate 32 0) = some d)
    (signature : d.fnSig E = some ([.bytes .memory], []))
    (refused : (Config.of (n+1) (.dispatch F path calls
      ([0, 0, 0, 0] ++ List.replicate 31 0 ++ [32] ++ List.replicate 32 0)) before).Refused G program plan receipt) :
    ∃ child, child.Refused G program plan receipt ∧
      child = Config.of n (.internal F true (path ++ [0]) calls d
        (.cons (.memRef rfl before.2.heap.next) .nil : Vals E.layout [.bytes .memory]) [])
        (L0 E, {before.2 with heap := (before.2.heap.alloc ⟨.bytes .memory, Data.bytes []⟩).1}) ∧
      child.fuel + 1 = n+1 ∧ child.before.2.heap.next ≠ before.2.heap.next := by
  obtain ⟨child, edge, childRefused⟩ := dispatch_origin G program plan n F path calls _ before receipt refused
  have childFuel := edge.fuel
  obtain ⟨ps, rs, values, middle, sig, decoded, selected⟩ :=
    named_control G program n F path calls _ d before child picked rfl edge
  rw [signature] at sig
  cases sig
  have evaluated : (AM.lift (decodeArgs
      ((([0, 0, 0, 0] ++ List.replicate 31 0 ++ [32] ++ List.replicate 32 0) : Bytes).drop 4)
      [.bytes .memory] 0)).run before =
      (.ok (.cons (.memRef rfl before.2.heap.next) .nil),
        (before.1, {before.2 with heap := (before.2.heap.alloc ⟨.bytes .memory, Data.bytes []⟩).1})) := rfl
  rw [evaluated] at decoded
  cases decoded
  refine ⟨child, childRefused, selected, childFuel, ?_⟩
  rw [selected]
  exact Nat.succ_ne_self _

end Solidity.Examples.Source.DispatchTraversal

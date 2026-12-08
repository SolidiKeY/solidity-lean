import Solidity.Correctness.Lowering.Total.OperationOverflowReference.History

namespace Solidity.Examples.Lowering.Total.OperationOverflowReference.History
open Solidity.Source
open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

example (E : Env) (h : History E n) (v : Visit E) (d : HistoryData E)
    (s : StateCore E Γ) (refs : List (Fin n)) :
    (History.step h v d s refs).snapshotAt (Fin.last n) =
      ⟨Γ, ⟨s, n + 1, .step h v d s refs⟩⟩ := snapshot_last h v d s refs

example (E : Env) (h : History E n) (v : Visit E) (d : HistoryData E)
    (s : StateCore E Γ) (refs : List (Fin n)) (i : Fin n) :
    (History.step h v d s refs).snapshotAt i.castSucc = h.snapshotAt i :=
  snapshot_old h v d s refs i

example (E : Env) (h : History E n) (i : Fin n) :
    (h.snapshotAt i).2.length = i.val + 1 := snapshot_length h i

example (E : Env) (s : StageState E Γ) (v : Visit E) (d : HistoryData E)
    (refs : List (Fin s.length)) :
    (s.record v d refs).history.snapshotAt (Fin.last s.length) = ⟨Γ, s.record v d refs⟩ :=
  record_snapshot s v d refs

example (E : Env) (s : StageState E Γ) (v : Visit E) (d : HistoryData E)
    (refs : List (Fin s.length)) :
    (s.record v d refs).core = s.core ∧ (s.record v d refs).length = s.length + 1 := ⟨rfl, rfl⟩

/-- Looking past a later, differently typed core recovers the earlier complete prefix. -/
example (E : Env) (a : StateCore E Γ) (b : StateCore E Δ) (v w : Visit E) :
    let first := History.step .empty v (.cut (.afterOperand 0)) a []
    let second := History.step first w (.cut .afterWrite) b [0]
    second.snapshotAt 0 = ⟨Γ, ⟨a, 1, first⟩⟩ := by
  exact (snapshot_old _ _ _ _ _ (0 : Fin 1)).trans (snapshot_last .empty v _ a [])

end Solidity.Examples.Lowering.Total.OperationOverflowReference.History

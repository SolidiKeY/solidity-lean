import Solidity.Backend.StorageOps.LivePrefix
import Solidity.Backend.StorageOps.RecursivePop
import Solidity.Backend.StorageOps.OperationPush

/-! Executable typed graph lifecycle operations through existing paths.
No source admission/representation/target allocation or world rollback claim.
The graph's own capacity test is preserved, not imposed as a source cap. -/
namespace Solidity.Backend.StorageOps
open TypeGraph

def pushAt {n : Nat} {G : Schema n} {A E : TypeGraph.Ty n}
    (root : Value G A) (pre : TypeGraph.Path G A (.array E)) : Option (Value G A) :=
  modifyAt root pre operationPush

def popAt {n : Nat} {G : Schema n} {A E : TypeGraph.Ty n}
    (root : Value G A) (pre : TypeGraph.Path G A (.array E)) : Option (Value G A) :=
  modifyAt root pre recursivePop

/-- This deletion adapter realizes delAt through independent recursive clear. -/
def deleteAt {n : Nat} {G : Schema n} {A E : TypeGraph.Ty n}
    (root : Value G A) (pre : TypeGraph.Path G A E) : Option (Value G A) :=
  modifyAt root pre (fun value => some (recursiveClear value))



theorem modifyAt_success {n : Nat} {G : Schema n} {A B : TypeGraph.Ty n}
    (root result : Value G A) (pre : TypeGraph.Path G A B)
    (effect : Value G B → Option (Value G B))
    (modified : modifyAt root pre effect = some result) : ∃ old value,
      root.find pre = some old ∧ effect old = some value ∧ root.save pre value = some result := by
  simp only [modifyAt, Option.bind_eq_bind] at modified
  obtain ⟨old, read, changed⟩ := Option.bind_eq_some_iff.mp modified
  obtain ⟨value, effectOK, saved⟩ := Option.bind_eq_some_iff.mp changed
  exact ⟨old, value, read, effectOK, saved⟩



end Solidity.Backend.StorageOps

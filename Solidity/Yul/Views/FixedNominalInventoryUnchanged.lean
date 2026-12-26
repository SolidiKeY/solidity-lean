import Solidity.Yul.Views.FixedNominalInventoryLaws
import Solidity.Yul.Views.FixedInventoryUnchanged

/-! Unchanged nominal-array inventory preparation preserves the complete actual
source state. The profile describes only this partial decoder, not language
admission. Pointer candidates still need actual coverage; encoded-view reads
still use the existing distinct-root condition. -/
namespace Solidity.Yul.Views.FixedNominalInventory

def TypeSupported (E : Source.Env) : Source.STy → Prop
  | .array .memory (.udvt name) _ =>
      NominalMemory.declaredUDVT E name=true ∧
      FixedNominalMemory.ScalarSupported E.layout (E.layout.underlying name)
  | τ => FixedInventory.TypeSupported E τ

theorem element_word {D : Source.Layout} {h : Source.Heap D} {p : Placement h}
    {name : Source.DeclName} {v : Source.Val D (.udvt name)} {w : Roadmap.Word}
    (encoded : MemoryElement p v w) : v.word=some w :=
  NominalInventory.element_word encoded

theorem nominal_object_unchanged {E : Source.Env} {h : Source.Heap E.layout} (p : Placement h)
    (root : Nat) (name : Source.DeclName) (k : Option Nat)
    (d : Source.Data E.layout (.array .memory (.udvt name) k))
    (found : h.get root=some ⟨_,d⟩) (image : MemoryImage p d)
    (declared : NominalMemory.declaredUDVT E name=true)
    (supported : FixedNominalMemory.ScalarSupported E.layout (E.layout.underlying name))
    (m : ByteView) (reads : image.Reads m (p.address root)) :
    ∃ o, snapshot p name k m (p.address root)=some o ∧ o.data=d := by
  cases image with
  | words data ws encoded =>
    cases encoded with
    | value v w element =>
      exact False.elim (no_value_memory_shape v _ (p.typed root _ _ found))
    | array n hl bound values words elements =>
      obtain ⟨header,elementReads⟩ := inventory_array_reads k n hl bound words m (p.address root) reads
      have encoded : ∀ i,(values i).word=some (mload m (p.address root+arrayPayloadOffset k+i.val*32)) := by
        intro i
        rw [elementReads i]
        exact NominalInventory.element_word (elements i)
      exact Option.map_eq_some_iff.mp
        (snapshot_encode p name k n hl bound values m (p.address root) declared supported header encoded)

theorem object_unchanged {E : Source.Env} {h : Source.Heap E.layout} (p : Placement h)
    (es : List (MixedHeapEntry p)) (coverage : CoversMixedHeap es) (e : MixedHeapEntry p)
    (supported : TypeSupported E e.ty) (m : ByteView)
    (reads : e.image.Reads m (p.address e.id)) :
    ∃ o,decode p es e.ty m (p.address e.id)=some o ∧ o.data=e.data := by
  rcases e with ⟨id,τ,data,found,image⟩
  cases τ with
  | array l υ k =>
    cases l with
    | memory =>
      cases υ with
      | udvt name =>
        exact nominal_object_unchanged p id name k data found image supported.1 supported.2 m reads
      | _ => exact FixedInventory.object_unchanged p es coverage ⟨id,_,data,found,image⟩ supported m reads
    | storage | calldata =>
      exact FixedInventory.object_unchanged p es coverage ⟨id,_,data,found,image⟩ supported m reads
  | _ => exact FixedInventory.object_unchanged p es coverage ⟨id,_,data,found,image⟩ supported m reads

end Solidity.Yul.Views.FixedNominalInventory

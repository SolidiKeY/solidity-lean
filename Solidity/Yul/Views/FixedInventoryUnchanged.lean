import Solidity.Yul.Views.FixedInventoryLaws
import Solidity.Yul.Views.NominalInventoryUnchanged
import Solidity.Yul.Views.InventoryUnchanged

/-! Unchanged fixed-array inventory preparation preserves the complete actual
source state. The profile describes only this partial decoder, not language
admission. Pointer candidates still need actual coverage; encoded-view reads
still use the existing distinct-root condition. -/
namespace Solidity.Yul.Views.FixedInventory

/-- Exact decoder support, not Source-language admission. Old dispatch remains
unchanged; this additive profile includes fixed memory arrays. -/
def TypeSupported (E : Source.Env) : Source.STy → Prop
  | .array .memory (.fixed _) _ => True
  | τ => NominalInventory.TypeSupported E τ

theorem element_word {D : Source.Layout} {h : Source.Heap D} {p : Placement h}
    {f : Source.FixTy} {v : Source.Val D (.fixed f)} {w : Roadmap.Word}
    (encoded : MemoryElement p v w) : v.word=some w := by
  cases encoded with
  | scalar _ _ word => exact word
  | pointer loc _ _ _ _ => cases loc

theorem fixed_object_unchanged {E : Source.Env} {h : Source.Heap E.layout} (p : Placement h)
    (root : Nat) (f : Source.FixTy) (k : Option Nat)
    (d : Source.Data E.layout (.array .memory (.fixed f) k))
    (found : h.get root=some ⟨_,d⟩) (image : MemoryImage p d)
    (m : ByteView) (reads : image.Reads m (p.address root)) :
    ∃ o, snapshot p f k m (p.address root)=some o ∧ o.data=d := by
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
        exact element_word (elements i)
      exact Option.map_eq_some_iff.mp
        (snapshot_encode p f k n hl bound values m (p.address root) header encoded)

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
      | fixed f =>
        exact fixed_object_unchanged p id f k data found image m reads
      | _ => exact NominalInventory.object_unchanged p es coverage ⟨id,_,data,found,image⟩ supported m reads
    | storage | calldata =>
      exact NominalInventory.object_unchanged p es coverage ⟨id,_,data,found,image⟩ supported m reads
  | _ => exact NominalInventory.object_unchanged p es coverage ⟨id,_,data,found,image⟩ supported m reads

end Solidity.Yul.Views.FixedInventory

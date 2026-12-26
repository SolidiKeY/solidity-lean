import Solidity.Yul.Views.MixedNominalInventoryLaws
import Solidity.Yul.Views.FixedNominalInventoryUnchanged

/-! Mixed struct unchanged writeback derives original data from actual field
images. Coverage and retained original extents remain genuine premises; this
partial decoder profile does not restrict language admission. -/
namespace Solidity.Yul.Views.MixedNominalInventory

def TypeSupported (E : Source.Env) : Source.STy → Prop
  | .struct _ name => ∀ τ∈E.layout.fields name,FixedNominalMember.Supported E τ
  | τ => FixedNominalInventory.TypeSupported E τ

theorem struct_object_unchanged {E : Source.Env} {h : Source.Heap E.layout} (p : Placement h)
    (es : List (MixedHeapEntry p)) (coverage : CoversMixedHeap es) (root : Nat)
    (l : Source.DataLoc) (name : Source.DeclName) (d : Source.Data E.layout (.struct l name))
    (found : h.get root=some ⟨_,d⟩) (image : MemoryImage p d)
    (supported : ∀ τ∈E.layout.fields name,FixedNominalMember.Supported E τ)
    (m : ByteView) (reads : image.Reads m (p.address root)) :
    ∃ o,FixedNominalMember.snapshotStruct p es l name m (p.address root)=some o ∧ o.data=d := by
  first | solve | simp only
        | cases image with
          | words data ws encoded =>
            cases encoded with
            | value v w element => exact False.elim (no_value_memory_shape v _ (p.typed root _ _ found))
            | strct fs ws fields =>
              have dec := FixedNominalMember.decodeFields_reads p es coverage fields supported m (p.address root) reads
              have mapData : (FixedNominalMember.snapshotStruct p es l name m (p.address root)).map InventoryObject.data=some (.struct fs) := by
                unfold FixedNominalMember.snapshotStruct
                rw [Option.pmap_some' dec,Option.map_some]
              exact Option.map_eq_some_iff.mp mapData

theorem object_unchanged {E : Source.Env} {h : Source.Heap E.layout} (p : Placement h)
    (es : List (MixedHeapEntry p)) (coverage : CoversMixedHeap es) (e : MixedHeapEntry p)
    (supported : TypeSupported E e.ty) (m : ByteView) (reads : e.image.Reads m (p.address e.id)) :
    ∃ o,decode p es e.ty m (p.address e.id)=some o ∧ o.data=e.data := by
  first | solve | simp only [decode]
        | rcases e with ⟨id,τ,data,found,image⟩
          cases τ <;> first
            | exact struct_object_unchanged p es coverage id _ _ data found image supported m reads
            | exact FixedNominalInventory.object_unchanged p es coverage ⟨id,_,data,found,image⟩ supported m reads

end Solidity.Yul.Views.MixedNominalInventory

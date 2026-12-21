import Solidity.Yul.Views.HeapAllocationCommute
import Solidity.Yul.Views.EnumeratedMemory

namespace Solidity.Yul.Views




def objectAllocationView {D : Source.Layout} (h : Source.Heap D) (p : Placement h) {τ : Source.STy}
    (data : Source.Data D τ) (_memory : τ.loc?=some .memory) (shape : MemoryShape) (shaped : HasMemoryShape data shape)
    (base : Nat) (free : Roadmap.Word) (after : p.free.val≤base)
    (fresh : ∀ a, (h.cells a).isSome → p.address a≠base) (fits : base+shape.size≤free.val) (m : ByteView) : Option ByteView :=
  let q := heapAllocPlacement h p data shape shaped base free after fresh fits
  (prepareHeapImage q h.next τ data (Source.Heap.alloc_get h _)).map
    (fun image => image.encode (mstore m 64 free) base)


end Solidity.Yul.Views

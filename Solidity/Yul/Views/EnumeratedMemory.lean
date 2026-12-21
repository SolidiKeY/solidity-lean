import Solidity.Yul.Views.HeapEnumerationLaws

namespace Solidity.Yul.Views


def enumeratedMemoryView {D : Source.Layout} {h : Source.Heap D} (p : Placement h) (residual : ByteView) :
    Except (List Nat) ByteView := (prepareHeapInventory p).map (fun es => encodeMixedHeap p es residual)







end Solidity.Yul.Views

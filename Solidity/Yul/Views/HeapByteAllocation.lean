import Solidity.Yul.Views.HeapAllocationPlacement
import Solidity.Yul.Views.HeapByteMemOK

namespace Solidity.Yul.Views






theorem byteAllocation_length_bound (bs : List UInt8) (base : Nat) (free : Roadmap.Word)
    (fits : base+(MemoryShape.bytes bs.length).size ≤ free.val) : bs.length < 2^256 := by
  have live := byte_shape_live_bound bs.length
  have bound := free.isLt
  omega

def byteAllocationView (bs : List UInt8) (base : Nat) (free : Roadmap.Word)
    (fits : base+(MemoryShape.bytes bs.length).size ≤ free.val) (m : ByteView) : ByteView :=
  bytesObjectView bs (byteAllocation_length_bound bs base free fits) (mstore m 64 free) base








end Solidity.Yul.Views

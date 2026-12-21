import Solidity.Yul.Views.HeapByteAllocation
import Solidity.Yul.Views.JointMemory

namespace Solidity.Yul.Views


theorem RetainedAllocation.next {D} {origin h : Source.Heap D} {allocated : Placement origin}
    {current : Placement h} (history : RetainedAllocation allocated current) : h.next=origin.next := by
  induction history with
  | initial => rfl
  | written current geometry prior a d typed shape shaped capacity ih => exact ih

theorem RetainedAllocation.types {D} {origin h : Source.Heap D} {allocated : Placement origin}
    {current : Placement h} (history : RetainedAllocation allocated current) : h.ty=origin.ty := by
  induction history with
  | initial => rfl
  | written current geometry prior a d typed shape shaped capacity ih =>
    exact (funext (fun b => Source.Heap.write_ty _ _ b _ _)).trans ih



end Solidity.Yul.Views

import Solidity.Backend.InternalFlow.RuntimeFrameCapturedProgram
import Solidity.Backend.InternalFlow.RuntimeFrameReference

/-! Actual capture/body/restore followed by a typed reference export. The
returned identity comes from the reached representation, not an allocator
frontier. Changed heap contents remain changed; no world rollback is inferred. -/
namespace Solidity.Backend.InternalFlow.RuntimeFrame.CapturedReference
open Evm Evm.Memory

/-- A restored header plus actual capture/body footprint preserves the older
runtime prefix, including the header if it lies inside that prefix. -/
theorem older_words {before saved after last : Machine} {cells : List Nat}
 {lo frame pointer start : Nat}
 (captured : Context.Captured before saved cells lo pointer start)
 (body : Footprint.Words lo frame saved after)
 (recovered : Context.Recovered before after last cells lo pointer start)
 (room : start ≤ frame) (cursor : before.mem pointer=.val (wmod start)) :
 Footprint.Words lo start before last := by
 intro x lower upper
 by_cases header : x=pointer
 · subst x
   exact recovered.cursor.trans cursor.symm
 · exact (recovered.exterior x lower header).trans
    ((body x lower (by omega)).trans (captured.exterior x header (.inl upper)))


end Solidity.Backend.InternalFlow.RuntimeFrame.CapturedReference

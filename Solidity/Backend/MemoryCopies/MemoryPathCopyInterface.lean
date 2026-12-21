import Solidity.Backend.MemoryCopies.RuntimeMemoryArray
import Solidity.Backend.MemoryCopies.AliasBinding

/-! Reuse the existing selected memory-pointer compiler for fresh copy leaves.
These contracts describe intrinsic heap adoption, not a new Source MRhs. -/
namespace Solidity.Backend.MemoryCopies
open Evm Evm.Memory



def MemoryPathRoom {C : Contract} {Γ : Ctx} {primitive : PrimTy}
    (state : State C Γ) (cursor : Fin W) (path : MPath C Γ (.ref (.array (.prim primitive)))) : Prop :=
  ∀ reference, path.mvalT state = .ok reference → cursor.val + (state.heap.len reference .dyn + 1) < W



end Solidity.Backend.MemoryCopies

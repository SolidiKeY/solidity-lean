import Solidity.Backend.MemoryCopies.FixedMemoryCopy
import Solidity.Backend.MemoryCopies.AliasBinding

/-! Reuse the existing selected memory-pointer compiler for fresh copy leaves.
Fixed payloads remain headerless; these contracts describe intrinsic heap adoption. -/
namespace Solidity.Backend.MemoryCopies
open Evm Evm.Memory



def FixedPathRoom {C : Contract} {Γ : Ctx} {primitive : PrimTy} {count : Nat}
    (state : State C Γ) (cursor : Fin W) (path : MPath C Γ (.ref (.fixed (.prim primitive) count))) : Prop :=
  ∀ reference, path.mvalT state = .ok reference → cursor.val + max 1 count < W



end Solidity.Backend.MemoryCopies

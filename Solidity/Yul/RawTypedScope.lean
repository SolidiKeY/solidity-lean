import Solidity.Yul.RawGrowingBlock

/-! One typed LOCAL binder can close without changing the raw frame type.
Restoration and closure use actual Source operations. This supplies no
initializer execution, physical layout or general admission theorem.
Scope metadata and projection laws below are generic in the binder type; the
projection uses existing clean backups, not dirty-readback Source semantics. -/
namespace Solidity.Yul.RawTypedScope



def drop {ctx : Solidity.Source.Ctx} {name : String} {ty : Solidity.Source.STy}
    (state : RawFrame.State (ctx.push name ty)) : RawFrame.State ctx :=
  RawDeclarationFrame.ofSnapshot
    ⟨state.clean.drop 1,(RawCoherent.prepare state).1.2,state.world⟩
def close {ctx : Solidity.Source.Ctx} {name : String} {ty : Solidity.Source.STy}
    (result : Solidity.Source.R RawLoopBody.Flow × RawFrame.State (ctx.push name ty)) :
    Solidity.Source.R RawLoopBody.Flow × RawFrame.State ctx :=
  (result.1,drop result.2)
end Solidity.Yul.RawTypedScope

namespace Solidity.Yul.RawTypedScope
















end Solidity.Yul.RawTypedScope

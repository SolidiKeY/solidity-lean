import Solidity.Yul.RawDeclarationFrame

/-! Concrete literal declaration adapter using existing exact-word preparation.
Coherent inputs retain their actual clean constructors; dirty inputs retain
materialized words. No bits are truncated, no ordinary dirty read is inferred,
and the existing materialized declaration runner remains unchanged. -/
namespace Solidity.Yul.RawPreparedDeclaration

def input {ctx : Solidity.Source.Ctx} (state : RawFrame.State ctx) :
    RawLocalDeclaration.Snapshot ctx.env ctx.tys :=
  ⟨state.clean,(RawCoherent.prepare state).1,state.world⟩

def run {ctx : Solidity.Source.Ctx} (name : String) (value : Bool)
    (fuel : Nat) (state : RawFrame.State ctx) :
    Sum (Solidity.Source.Halt × RawFrame.State ctx)
      (RawFrame.State (ctx.push name .bool)) :=
  RawDefaultDeclaration.Result.casesOn (motive := fun _ =>
    Sum (Solidity.Source.Halt × RawFrame.State ctx)
      (RawFrame.State (ctx.push name .bool)))
    (RawLiteralInitialization.run value fuel (input state))
    (fun next => .inr (RawDeclarationFrame.ofSnapshot (ctx := ctx.push name .bool) next))
    (fun halt _previous => .inl (halt,state))

end Solidity.Yul.RawPreparedDeclaration

namespace Solidity.Yul.RawPreparedDeclaration







end Solidity.Yul.RawPreparedDeclaration

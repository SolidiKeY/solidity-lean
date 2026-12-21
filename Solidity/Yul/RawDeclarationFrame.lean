import Solidity.Yul.RawLiteralInitialization

/-! Bridge existing context-indexed declaration snapshots to the existing raw
frame of a named Source context. Capture preserves authoritative words; it
does not infer a dirty-read cleaning policy. Boolean literal declarations
extend the actual context and retain the original frame on timeout. -/
namespace Solidity.Yul.RawDeclarationFrame

def ofSnapshot {ctx : Solidity.Source.Ctx}
    (state : RawLocalDeclaration.Snapshot ctx.env ctx.tys) : RawFrame.State ctx :=
  RawFrame.capture (RawFrame.ofClean state.clean state.world) (localWordCells ctx state.values)

def run {ctx : Solidity.Source.Ctx} (name : String) (value : Bool)
    (fuel : Nat) (state : RawFrame.State ctx) :
    Sum (Solidity.Source.Halt × RawFrame.State ctx)
      (RawFrame.State (ctx.push name .bool)) :=
  RawDefaultDeclaration.Result.casesOn (motive := fun _ =>
    Sum (Solidity.Source.Halt × RawFrame.State ctx)
      (RawFrame.State (ctx.push name .bool)))
    (RawLiteralInitialization.run value fuel (RawLocalDeclaration.Snapshot.ofFrame state))
    (fun next => .inr (ofSnapshot (ctx := ctx.push name .bool) next))
    (fun halt _previous => .inl (halt,state))


end Solidity.Yul.RawDeclarationFrame

namespace Solidity.Yul.RawDeclarationFrame









end Solidity.Yul.RawDeclarationFrame

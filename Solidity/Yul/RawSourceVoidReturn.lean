import Solidity.Yul.RawSourceAdapter

/-! Void-return transport beside the existing raw LOCAL frame. The ordinary
Source outcome is an explicit clean projection; the authoritative raw frame is
retained unchanged. No ordinary local read, cleanup, valued return or general
assembly admission is supplied by this module. -/
namespace Solidity.Yul.RawSourceVoidReturn

def run {ctx : Solidity.Source.Ctx} {output : Solidity.Source.RCtx}
    (fuel : Nat) (state : RawFrame.State ctx) :
    Solidity.Source.R (Solidity.Source.Out ctx.env.layout ctx.tys output) × RawFrame.State ctx :=
  match fuel with
  | 0 => (.error .timeout,state)
  | _+1 => (.ok (.ret state.clean),state)

def items {ctx : Solidity.Source.Ctx} {output : Solidity.Source.RCtx}
    (fuel : Nat) (state : RawFrame.State ctx) :
    Solidity.Source.R (Solidity.Source.Out ctx.env.layout ctx.tys output) × RawFrame.State ctx :=
  match fuel with
  | 0 => run 0 state
  | n+1 => run n state

def block {ctx : Solidity.Source.Ctx} (fuel : Nat) (state : RawFrame.State ctx) :
    Solidity.Source.R (Solidity.Source.Out ctx.env.layout ctx.tys ctx.tys) × RawFrame.State ctx :=
  match fuel with
  | 0 => run 0 state
  | n+1 => items n state





end Solidity.Yul.RawSourceVoidReturn

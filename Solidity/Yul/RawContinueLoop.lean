import Solidity.Yul.RawU8ForAbsent

/-! The actual literal-true/continue runner, not a replacement loop semantics.
All-horizon timeout and raw observations concern this specific body; general
program divergence and compiler adequacy remain separate. -/
namespace Solidity.Yul.RawContinueLoop
def test (ctx : Solidity.Source.Ctx) :
    LocalBoolControl.Supported ctx.env ctx.tys (.bool true) := .base (.literal true)
def body (ctx : Solidity.Source.Ctx) (returns : List Solidity.Source.STy) (modifier u : Bool) :
    RawCheckedAdapter.Adapter ctx returns modifier u .cont :=
  RawCheckedAdapter.fromAdapter (RawSourceAdapter.body
    (ctx := ctx) (returns := returns) (modifier := modifier) (u := u) .continue_)
def run (ctx : Solidity.Source.Ctx) (returns : List Solidity.Source.STy) (modifier u : Bool)
    (pipeline : Solidity.Roadmap.Pipeline) (fuel : Nat) (state : RawFrame.State ctx) :
    Solidity.Source.R Unit × RawFrame.State ctx :=
  RawCheckedAdapterLoop.run (test ctx) (body ctx returns modifier u) pipeline fuel state











end Solidity.Yul.RawContinueLoop

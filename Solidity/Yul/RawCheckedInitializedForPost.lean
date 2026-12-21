import Solidity.Yul.RawCheckedForPost

/-! Same-context checked initializer plus present-condition/boolean-post Source
for composition. Control errors retain actual initializer frames. This does
not supply context-growing declarations or general assembly admission. -/
namespace Solidity.Yul.RawCheckedInitializedForPost

def run {ctx returns modifier u initial condition post body}
    (initializer : RawCheckedAdapter.Adapter ctx returns modifier u initial)
    (test : LocalBoolControl.Supported ctx.env ctx.tys condition)
    (step : LocalBoolControl.Supported ctx.env ctx.tys post)
    (inside : RawCheckedAdapter.Adapter ctx returns modifier u body)
    (pipeline : Solidity.Roadmap.Pipeline) (fuel : Nat) (state : RawFrame.State ctx) : Solidity.Source.R Unit × RawFrame.State ctx :=
  match fuel with
  | 0 => (.error .timeout,state)
  | n+1 =>
    let first := initializer.run pipeline n state
    match first.1 with
    | .error halt => (.error halt,first.2)
    | .ok flow => match flow with
      | .normal => RawCheckedForPost.run test step inside pipeline n first.2
      | .break_ _ | .continue_ _ => (.error (.stuck "for initializer"),first.2)
      | .leave_ impossible => nomatch impossible

end Solidity.Yul.RawCheckedInitializedForPost

namespace Solidity.Yul.RawCheckedInitializedForPost
end Solidity.Yul.RawCheckedInitializedForPost

namespace Solidity.Yul.RawCheckedInitializedForPost
end Solidity.Yul.RawCheckedInitializedForPost

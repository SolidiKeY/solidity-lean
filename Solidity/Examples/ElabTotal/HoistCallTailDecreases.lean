import Solidity.Correctness.Elab.KnotStable.HoistCallTailDecreases.Preparation

/-! Checks of the call tail's requests: a concrete instance. -/
namespace Solidity.ElabAgree.HoistCallTailDecreases.Examples
open Semantics ElabV2

/-- Hoisting a name requests nothing, whatever the knot returns. -/
example {C : Contract} [FreshNames] (k : DecodeKnot C) (x : String) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo) (site : DecodeSite) :
    ¬ DecodeReached k (fun K => (callBodyRec C K).hoist (.name x)) sc st memo site := fun reached => by
  have request := (covered_reached (hoist_covered (R := fun _ _ => True)
    (fun _ _ _ _ _ _ _ _ => trivial) (.name x) sc st memo) site reached).2
  generalize site.entry = i at request
  rcases request with _ | _ | member | written <;> contradiction
end Solidity.ElabAgree.HoistCallTailDecreases.Examples

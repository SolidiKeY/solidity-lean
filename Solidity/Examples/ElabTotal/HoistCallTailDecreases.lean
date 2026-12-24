import Solidity.Correctness.Elab.KnotStable.HoistCallTailDecreases.Preparation

/-! Checks of the call tail's requests: an instance and the axioms used. -/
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

/-- info: 'Solidity.ElabAgree.HoistCallTailDecreases.arguments_covered' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms arguments_covered
/-- info: 'Solidity.ElabAgree.HoistCallTailDecreases.prepared_of_outputs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms prepared_of_outputs
/-- info: 'Solidity.ElabAgree.HoistCallTailDecreases.memoryPrefix_shape' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms memoryPrefix_shape
end Solidity.ElabAgree.HoistCallTailDecreases.Examples

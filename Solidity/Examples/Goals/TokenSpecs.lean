import Solidity.Goals.TokenSpecs

/-- info: open Solidity.Goals.tokenSpecs ← Solidity.TokenSpec.tokenSpecs_proof plan tk1a-token-spec-core -/
#guard_msgs in
#roadmap_goal Solidity.Goals.tokenSpecs

open Solidity.TokenSpec in
/-- Part 2, from a valid obligation to what its calls do, is all that is unproved. -/
example (kept : Solidity.Goals.ownTokenKept) : Solidity.Goals.tokenSpecs :=
  ⟨fun _ _ _ => translate_ok_iff, kept, fun _ _ _ _ _ _ => Changes.keeps, fun _ _ _ ok _ hr o ho =>
    have ⟨ok, eq⟩ := translate_ok_iff.mp ok
    have ⟨declared, assumed⟩ := calls_assumed ok (eq ▸ hr) ho
    ⟨declared, assumed, o.sound⟩⟩

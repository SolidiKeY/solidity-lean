import Solidity.Goals.TokenSpecs

/-- info: open Solidity.Goals.tokenSpecs ← Solidity.TokenSpec.tokenSpecs_proof plan tk1a-token-spec-core -/
#guard_msgs in
#roadmap_goal Solidity.Goals.tokenSpecs
open Solidity.TokenSpec in
/-- Part 2, from a valid obligation to what its calls do, is all that is unproved. -/
example (kept : Solidity.Goals.ownTokenKept) : Solidity.Goals.tokenSpecs :=
  ⟨fun _ _ _ => translate_ok_iff, fun _ _ _ ok _ _ _ hd hv he =>
    have ⟨ok, eq⟩ := translate_ok_iff.mp ok
    eq ▸ entered_specified ok hd hv he, kept, fun _ _ _ _ _ _ => Changes.keeps,
   fun _ _ _ ok _ hf _ hc _ ht =>
    have ⟨ok, eq⟩ := translate_ok_iff.mp ok
    eq ▸ move_recorded ok hf hc ht, fun _ _ _ ok _ hr o ho =>
    have ⟨ok, eq⟩ := translate_ok_iff.mp ok
    have ⟨declared, assumed⟩ := calls_assumed ok (eq ▸ hr) ho
    ⟨declared, assumed, o.sound⟩⟩

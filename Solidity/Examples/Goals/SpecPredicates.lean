import Solidity.Calculus.SpecPredicates.Goal

/-! Pin for the plan goal `specPredicates`. -/

/-- info: proved Solidity.Goals.specPredicates ← Solidity.SpecPred.specPredicates_proof plan dv4-spec-predicates -/
#guard_msgs in
#roadmap_goal Solidity.Goals.specPredicates

example : Solidity.Goals.specPredicates := Solidity.SpecPred.specPredicates_proof

/-- info: 'Solidity.SpecPred.specPredicates_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.SpecPred.specPredicates_proof

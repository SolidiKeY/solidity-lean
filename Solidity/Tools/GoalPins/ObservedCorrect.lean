import Solidity.Goals.GoalPinsObserved
import Solidity.Tools.GoalPins.Correct

namespace Solidity.GoalPins

/-- The existing operations satisfy the observed-snapshot laws. -/
theorem observed_correct : Solidity.Goals.goalPinsCorrectObserved :=
  ⟨operations, {
    decode_exact := operations_decode_exact
    raw_current_route := operations_raw_current_route
    recompute_exact := operations_recompute_exact
    check_exact := operations_check_exact_observed
    current_route := operations_current_route
    graph_deterministic := operations_graph_deterministic
    check_deterministic := operations_check_deterministic
    budget_adequate := operations_budget_adequate
    supported_complete := operations_supported_complete
    correct_pins_complete := operations_correct_pins_complete
    success_encodes := operations_success_encodes
    collision_boundary := operations_collision_boundary
  }⟩

end Solidity.GoalPins

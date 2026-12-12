import Solidity.Goals.CounterexamplesReplayed
import Solidity.Tools.ResidualFalsify
import Solidity.Calculus.Spec

/-! Pin and controls for the plan goal `counterexamplesReplayed`, and the
residual falsifier at its boundaries. -/

namespace Solidity.Goals.CounterexampleReplay

/-- The committed fixture table meets the goal: a decision, by `decide`. -/
theorem counterexamples_replayed : counterexamplesReplayed := by
  unfold counterexamplesReplayed; decide

/--
info: proved Solidity.Goals.counterexamplesReplayed ← Solidity.Goals.CounterexampleReplay.counterexamples_replayed plan ag1-counterexample-replay
-/
#guard_msgs in
#roadmap_goal counterexamplesReplayed

/-- info: 'Solidity.Goals.CounterexampleReplay.counterexamples_replayed' does not depend on any axioms -/
#guard_msgs in
#print axioms counterexamples_replayed

/-! The decision is not vacuous: a refuted row without a replay, with a
disagreeing replay, or uncertified fails it, and so does a missing fixture. -/
private def holds (fx : List String) (t : List Row) : Bool :=
  fx.all (fun f => t.any (·.source == f)) && t.any (·.verdict == .refuted) &&
    t.all fun r => r.verdict != .refuted || (r.certified && r.replayed)

example : holds fixtures table = true := by decide
example : holds fixtures (⟨"Buggy.sol", "C", "f", .refuted, true, none⟩ :: table) = false := by decide
example : holds fixtures (⟨"Buggy.sol", "C", "f", .refuted, true, some ⟨false, true, "C.f.t.sol"⟩⟩ :: table) = false := by
  decide
example : holds fixtures (⟨"Buggy.sol", "C", "f", .refuted, true, some ⟨true, false, "C.f.t.sol"⟩⟩ :: table) = false := by
  decide
example : holds fixtures (⟨"Buggy.sol", "C", "f", .refuted, false, some ⟨true, true, "C.f.t.sol"⟩⟩ :: table) = false := by
  decide
example : holds ("Missing.sol" :: fixtures) table = false := by decide
example : holds fixtures (table.filter (·.verdict != .refuted)) = false := by decide

end Solidity.Goals.CounterexampleReplay

/-! ## Residual falsification

`Gate.check` (as `scripts/agent-fixtures/counterexamples/Residual.sol`) fails only
at `amount = 1001`. The certified search draws arguments from pools without the
specification's literals and finds nothing; the residual search, widened by the
literal `1000` and its neighbours, finds the instance, and the result is a
kernel-checked proof of the exact goal's negation. -/
namespace Solidity.Examples.ResidualFalsify

def Gate : Contract := contract!{
  uint opened;

  requires amount > 1000;
  ensures \result == 0;
  function check(uint amount) public pure returns (uint) {
    if (amount == 1001) { return 1; }
    return 0;
  }

  ensures \result == amount;
  function same(uint amount) public pure returns (uint) { return amount; }

  requires amount < 0;
  ensures false;
  function vacuous(uint amount) public pure {}
}

def checkSpec : Fml Gate [] := cspec[Gate]{check}
def sameSpec : Fml Gate [] := cspec[Gate]{same}
def vacuousSpec : Fml Gate [] := cspec[Gate]{vacuous}

open Lean Elab Term Meta in
/-- The residual falsifier's controls: the literal-only bug is refuted with a
retained certificate and its report; budget zero, true, vacuous and unrelated
goals give nothing. -/
def residualControls : TermElabM Unit := do
  let goal ← mkAppM ``Fml.Valid #[mkConst ``checkSpec]
  if (← Tools.refuteSource? goal 256).isSome then
    throwError "the certified search was expected to miss the literal-only bug"
  if (← Tools.residualFalsify? goal (some "check") 0).isSome then
    throwError "budget zero must do no search"
  let some found ← Tools.residualFalsify? goal (some "check")
    | throwError "the residual search must refute the literal-only bug"
  unless ← isDefEq (← inferType found.proof) (mkNot goal) do
    throwError "the residual certificate does not negate the exact goal"
  let .ok arguments := found.report.getObjValAs? (Array Json) "arguments"
    | throwError "the residual counterexample must retain its argument"
  unless (arguments[0]!.getObjValAs? String "value").toOption == some "1001" do
    throwError "the residual counterexample must be amount = 1001"
  addDecl <| .thmDecl {
    name := `Solidity.Examples.ResidualFalsify.checkRefuted,
    levelParams := [], type := mkNot goal, value := found.proof}
  let report := Tools.residualReport found `Solidity.Examples.ResidualFalsify.checkRefuted
    (← collectAxioms `Solidity.Examples.ResidualFalsify.checkRefuted)
  unless (report.getObjValAs? Bool "certified").toOption == some true &&
      (report.getObjValAs? String "search").toOption == some "residual" &&
      (report.getObjValAs? Nat "seed").toOption == some Tools.residualSeed do
    throwError "the residual report must name its certificate, search and seed"
  for (name, function) in [(``sameSpec, "same"), (``vacuousSpec, "vacuous")] do
    let goal ← mkAppM ``Fml.Valid #[mkConst name]
    if (← Tools.residualFalsify? goal (some function)).isSome then
      throwError "a true or vacuous specification must not be refuted"
  if (← Tools.residualFalsify? (mkConst ``True)).isSome then
    throwError "an unrelated proposition is not a formula validity goal"

open Lean Elab Command in
run_cmd liftTermElabM residualControls

example : ¬ Fml.Valid checkSpec := checkRefuted

/-- info: 'Solidity.Examples.ResidualFalsify.checkRefuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checkRefuted

end Solidity.Examples.ResidualFalsify

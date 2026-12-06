import Solidity.Source.AssumptionV2.EventApproximation.Family
import Solidity.Examples.Source.AssumptionV2EventRuntime

namespace Solidity.Examples.Source.AssumptionV2EventFamily
open Solidity.Source Solidity.Source.AssumptionV2 Solidity.Roadmap

/-- At the smaller horizon the actual call is already recorded and the
interpreter times out. At the next horizon it receives the answer. -/
theorem actualCallAnswer {E} (G : Glob E) (F : Fr) (a : Address) (input output : Bytes) :
    let actual := { G with callee := fun _ => .answer (.success output) }
    let frame := { F with depth := 0, static := false }
    let invocation : Traversal.Invocation E [] Outcome := .address frame [] [] a 0 input false
    let initial := St.init E
    let call := Event.call a 0 input false
    let answer := Event.answer (.success output) none
    let first := invocation.run actual (Program.legacy actual.prog) none 1
    let later := invocation.run actual (Program.legacy actual.prog) none 2
    EventApprox first later ∧
      first.run (.nil, initial) = (.error (.source .timeout), (.nil, { initial with events := [call] })) ∧
      later.run (.nil, initial) = (.ok (.success output), (.nil, { initial with events := [call, answer] })) := by
  dsimp only
  refine ⟨ClosedEventHorizon.actualInvocation _ _ _ (by decide : 1 ≤ 2) _, ?_⟩
  exact AssumptionV2EventRuntime.external_prefix G F a input output

end Solidity.Examples.Source.AssumptionV2EventFamily

/-- info: 'Solidity.Source.AssumptionV2.ClosedEventHorizon.actualAdjacent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Source.AssumptionV2.ClosedEventHorizon.actualAdjacent

/-- info: 'Solidity.Source.AssumptionV2.ClosedEventHorizon.actualOrdered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Source.AssumptionV2.ClosedEventHorizon.actualOrdered

/-- info: 'Solidity.Source.AssumptionV2.ClosedEventHorizon.actualInvocation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Source.AssumptionV2.ClosedEventHorizon.actualInvocation

/-- info: 'Solidity.Source.AssumptionV2.ClosedEventHorizon.actualEventPrefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Source.AssumptionV2.ClosedEventHorizon.actualEventPrefix

/-- info: 'Solidity.Source.AssumptionV2.ClosedEventHorizon.actualRunEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Source.AssumptionV2.ClosedEventHorizon.actualRunEq

/-- info: 'Solidity.Examples.Source.AssumptionV2EventFamily.actualCallAnswer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.Source.AssumptionV2EventFamily.actualCallAnswer

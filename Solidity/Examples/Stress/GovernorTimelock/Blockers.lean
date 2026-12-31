import Solidity.Frontend.Testing
import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.SurfaceSpec
import Solidity.Calculus.Closers

/-!
# What stops GovernorTimelock, one construct at a time

`Blockers.sol` holds a small function for each thing `GovernorTimelock.sol`
runs into.  `Refused` has the five constructs the solc import refuses and
`Ported` what `GovernorTimelockPort.sol` has in place of each, which it takes:
`callWithData` and `emitData` then send and log no data, so those two are not
the same program.  `HashClause` has a clause of a user's specification that
cannot be stated.  The other two are specifications the import takes and
`sol_auto` does not close: the frame of a write to a two-key mapping, and a
checked sum in a struct with four more fields, which nothing reads.  Beside
each is a weaker or smaller fact that is proved.  `#sol_auto_stops` pins only
that the tactic does not close a goal; it says neither why nor whether the
goal holds.
-/

solc_import "Blockers.ast.json" hash 0x9467323370294225
  as Solidity.Examples.Stress.GovernorTimelock.Blockers.Refused testing
solc_import "Blockers.ast.json" hash 0x9467323370294225
  as Solidity.Examples.Stress.GovernorTimelock.Blockers.Ported testing
solc_import "Blockers.ast.json" hash 0x9467323370294225
  as Solidity.Examples.Stress.GovernorTimelock.Blockers.HashClause testing
solc_import "Blockers.ast.json" hash 0x9467323370294225
  as Solidity.Examples.Stress.GovernorTimelock.Blockers.NestedFrame testing
solc_import "Blockers.ast.json" hash 0x9467323370294225
  as Solidity.Examples.Stress.GovernorTimelock.Blockers.NarrowSum testing
solc_import "Blockers.ast.json" hash 0x9467323370294225
  as Solidity.Examples.Stress.GovernorTimelock.Blockers.WideSum testing

namespace Solidity.Examples.Stress.GovernorTimelock.Blockers
open scoped Scoped

open Lean Elab Command Term Meta in
/-- `#sol_auto_stops φ`: the leaf search of `sol_auto` does not close `φ`,
because no closer applies or because each runs out of the standard heartbeats;
an error where it closes `φ` or fails before the search. -/
elab "#sol_auto_stops " t:term : command => liftTermElabM do
  let goal ← elabType t
  synthesizeSyntheticMVarsNoPostponing
  let g ← mkFreshExprSyntheticOpaqueMVar (← instantiateMVars goal)
  let outcome ← tryCatchRuntimeEx
    (withCurrHeartbeats do
      discard <| Tactic.run g.mvarId! (Tactic.evalTactic (← `(tactic| sol_auto)))
      pure "sol_auto closed the goal")
    fun e => e.toMessageData.toString
  unless outcome.startsWith "sol_auto: no tactic closes" do throwError outcome

/-! ## Refused by the import -/

/-- The refusal of each construct. -/
def refusals : List (String × String) := [
  ("hashIntoStorage", "Blockers.sol:16: p.hash: a write through calldata or a memory binding of it: solc refuses the first and copies calldata to memory for the second, where the model would share the object"),
  ("interfaceCall", "Blockers.sol:17: member access .getPastVotes on a non-struct"),
  ("uncheckedIncrement", "Blockers.sol:18: `++` or `−−` inside an expression in `unchecked`"),
  ("callWithData", "Blockers.sol:19: solidity.lowLevelCall: Arbitrary selector dispatch and byte-oriented external world effects exceed the recognized empty-data payment form."),
  ("emitData", "Blockers.sol:20: data has a narrow element, key or value: it is used through an index, `.length`, `.push`, `.pop` or `delete`, or whole where the same narrow positions are expected, not whole")]

#guard Refused.report.map (fun r => (r.name, r.reason)) == refusals
#guard Refused.report.all fun r => match r.status with
  | .unsupported => r.name != "callWithData"
  | .excluded => r.name == "callWithData"
  | _ => false
#guard Ported.report.map (·.name) == Refused.report.map (·.name)
#guard Ported.report.all fun r => match r.status with | .elaborated => true | _ => false

/-- A clause cannot hash an argument: `stored == keccak256(data)`. -/
example : HashClause.report.map (·.reason) =
    ["Blockers.sol:45: solidity.specificationSyntax: <input>:1:27: expected ';'"] := by decide

/-! ## The frame of a write to a two-key mapping -/

section NestedFrame
local instance : InContract := ⟨NestedFrame⟩

/-- `voted[id][msg.sender] = true` sets that entry. -/
theorem vote_spec : ⊢ spec!{ vote } := by sol_auto

-- With `assignable voted[id][msg.sender]` as well, `sol_auto` stops.
#sol_auto_stops ⊢ spec!{ voteFramed }

-- The part of that frame about `voted`: an unset entry stays unset where
-- one of the two keys differs.
#sol_auto_stops ⊨ᶠ dl!{ voted[k][l] == false →
    [ voted[x][msg.sender] = true; ] (¬(k = x ∧ l = msg.sender) → voted[k][l] == false) }

/-- It is proved where the first key differs. -/
theorem vote_keeps_other_id : ⊨ᶠ dl!{ voted[k][l] == false →
    [ voted[x][msg.sender] = true; ] (k != x → voted[k][l] == false) } := by
  sol_auto

/-- It is proved where the second key differs.  A case split would give the whole
from these two; `sol_auto` does not find it. -/
theorem vote_keeps_other_voter : ⊨ᶠ dl!{ voted[k][l] == false →
    [ voted[x][msg.sender] = true; ] (l != msg.sender → voted[k][l] == false) } := by
  sol_auto

end NestedFrame

/-! ## The width of a struct -/

section NarrowSum
local instance : InContract := ⟨NarrowSum⟩

/-- `outcome` returns `5` only at a quorum, in a struct of two fields. -/
theorem narrow_outcome_spec : ⊢ spec!{ outcome } := by sol_auto

end NarrowSum

section WideSum
local instance : InContract := ⟨WideSum⟩

-- The same function and clause in a struct of six fields: `sol_auto` stops.
#sol_auto_stops ⊢ spec!{ outcome }

end WideSum

/-- info: 'Solidity.Examples.Stress.GovernorTimelock.Blockers.vote_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms vote_spec
/-- info: 'Solidity.Examples.Stress.GovernorTimelock.Blockers.vote_keeps_other_id' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms vote_keeps_other_id
/-- info: 'Solidity.Examples.Stress.GovernorTimelock.Blockers.vote_keeps_other_voter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms vote_keeps_other_voter
/-- info: 'Solidity.Examples.Stress.GovernorTimelock.Blockers.narrow_outcome_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms narrow_outcome_spec

end Solidity.Examples.Stress.GovernorTimelock.Blockers

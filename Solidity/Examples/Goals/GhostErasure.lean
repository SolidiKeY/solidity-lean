import Solidity.Examples.GhostState.History
import Solidity.Calculus.GhostState.Goal

/-!
Checks for the plan goal `ghostErasure`: the pin, its axioms, and that the
ghost code it erases does something.
-/

namespace Solidity.Examples.Goals.GhostErasure

open Solidity.GhostState Solidity.Examples.GhostState.History

example : Solidity.Goals.ghostErasure := ghost_erasure

/--
info: proved Solidity.Goals.ghostErasure ← Solidity.GhostState.ghost_erasure plan dv5-ghost-state
-/
#guard_msgs in
#roadmap_goal Solidity.Goals.ghostErasure

/--
info: 'Solidity.GhostState.ghost_erasure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ghost_erasure

/-- info: 'Solidity.GhostState.GhostTaclet.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GhostTaclet.sound

/--
info: 'Solidity.Examples.GhostState.History.never_paid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms never_paid

/-! ## Ghost code runs

A ghost assignment that reads the parameter leaves its value in the ghost
state: the equation of the goal forgets something. -/

/-- `deposit(3)` from deployment. -/
private def three : State MatchedVault [.val .uint] :=
  (State.init MatchedVault).push (t := .val .uint) ⟨3, rfl⟩

/-- `deposit(2 ** 255)` from `total == 0`: its second addition overflows. -/
private def tooMuch : State MatchedVault [.val .uint] :=
  (State.init MatchedVault).push (t := .val .uint) ⟨2 ^ 255, by decide +kernel⟩

private def historyAfter (σ : State MatchedVault [.val .uint]) : Option (List Int) :=
  (deposit.run σ ⟨([10], ()), ()⟩).toOption.map fun o => o.2.fields.1

-- The history grows by the amount, on top of what it held.
#guard historyAfter three = some [10, 3]
-- A run that reverts keeps no ghost state.
#guard historyAfter tooMuch = none
#guard (Prog.run tooMuch plainDeposit).toOption.isNone

/-! ## A derivation by the rules

`ghost history := []; ghost int n := 1;` ends with `1 == n`, by
rules alone: what is left is `1 == 1`. -/

example {C : Contract} (m : Modality) :
    GhostSteps (C := C) (F := Fields) (Γ := []) (Δ := [])
      dl{ ghostRun[m] gp{ ghost history := .empty ; gp{ ghostVar (.user "n") := some (.num 1) ;
        gp{ } } } ; dl{ ghostEq .num 1 , .var (.local .here) } }
      dl{ ghostUpd history := .empty ; dl{ ghostEq .num 1 , .num 1 } } :=
  .trans (.rule (.ghostAssignment ..)) (.upd _ _ (.trans (.rule (.ghostVariableDeclaration ..))
    (.trans (.decl _ _ (.rule (.ghostEmptyModality ..))) (.rule (.ghostDeclEq ..)))))

/-! ## The notation prints as it is written -/

section
variable {C : Contract} {F : GCtx} {Γ Γ' : Ctx} {Δ Δ' : GCtx} {T : GTy} (m : Modality)
  (x : GVar F Δ T) (y : Var) (e : GExp (Read C Γ) F Δ T) (s : GStmt C F Γ Δ Γ')
  (P : GProg C F Γ Δ Γ' Δ') (Q : GProg C F Γ (T :: Δ) Γ' Δ') (R : GProg C F Γ' Δ Γ' Δ')
  (φ : GSpec C F Γ' Δ') (a b : GExp (Read C Γ) F Δ T) (ψ : GSpec C F Γ Δ)

/--
info: dl{ghostRule dl{ghostRun[m] gp{ghost x := e ; P } ; φ } ⇝ dl{ghostUpd x := e ; dl{ghostRun[m] P ; φ } } } : Prop
-/
#guard_msgs in
#check dl{ ghostRule dl{ ghostRun[m] gp{ ghost x := e ; P } ; φ } ⇝
  dl{ ghostUpd x := e ; dl{ ghostRun[m] P ; φ } } }

/-- info: dl{ghostRun[m] gp{ghostVar y := some e ; Q } ; φ } : GSpec C F Γ Δ -/
#guard_msgs in
#check dl{ ghostRun[m] gp{ ghostVar y := some e ; Q } ; φ }

/-- info: dl{ghostRun[m] gp{s ; R } ; φ } : GSpec C F Γ Δ -/
#guard_msgs in
#check dl{ ghostRun[m] gp{ s ; R } ; φ }

/-- info: dl{ghostImp dl{ghostEq a , b } , dl{ghostNot ψ } } : GSpec C F Γ Δ -/
#guard_msgs in
#check dl{ ghostImp dl{ ghostEq a , b } , dl{ ghostNot ψ } }
end

end Solidity.Examples.Goals.GhostErasure

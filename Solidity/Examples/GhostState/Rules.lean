import Solidity.Calculus.GhostState.Rules

/-! # The ghost rules: a derivation, and their notation -/

namespace Solidity.Examples.GhostState.Rules

open Solidity.GhostState

private abbrev Fields : GCtx := [.seq .int]
private abbrev history {Δ : GCtx} : GVar Fields Δ (.seq .int) := .field .here

/-! ## A derivation by the rules

`ghost history := []; ghost int n := 1;` ends with `1 == n`, by
rules alone: what is left is `1 == 1`. -/

theorem rules_run {C : Contract} (m : Modality) :
    GhostSteps (C := C) (F := Fields) (Γ := []) (Δ := [])
      dl{ ghostRun[m] gp{ ghost history := .empty ; gp{ ghostVar (.user "n") : .int := some (.num 1) ;
        gp{ } } } ; dl{ ghostEq .num 1 , .var (.local .here) } }
      dl{ ghostEq .num 1 , .num 1 } :=
  .trans (.rule (.ghostAssignment ..)) (.trans (.upd _ _ (.trans (.rule
    (.ghostVariableDeclaration ..)) (.trans (.decl _ _ (.rule (.ghostEmptyModality ..)))
    (.rule (.ghostDeclEq ..))))) (.rule (.ghostUpdateEq ..)))

/-- The derivation proves its goal. -/
example {C : Contract} (m : Modality) : (dl{ ghostRun[m] gp{ ghost history := .empty ;
    gp{ ghostVar (.user "n") : .int := some (.num 1) ; gp{ } } } ;
      dl{ ghostEq .num 1 , .var (.local .here) } } : GSpec C Fields [] []).Valid :=
  fun σ g => ((rules_run m).sound σ g).mpr rfl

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

/-- info: dl{ghostRun[m] gp{ghostVar y : T := some e ; Q } ; φ } : GSpec C F Γ Δ -/
#guard_msgs in
#check dl{ ghostRun[m] gp{ ghostVar y : T := some e ; Q } ; φ }

/-- info: dl{ghostRun[m] gp{ghostVar y : T := none ; Q } ; φ } : GSpec C F Γ Δ -/
#guard_msgs in
#check dl{ ghostRun[m] gp{ ghostVar y : T := none ; Q } ; φ }

/-- info: dl{ghostRun[m] gp{s ; R } ; φ } : GSpec C F Γ Δ -/
#guard_msgs in
#check dl{ ghostRun[m] gp{ s ; R } ; φ }

/-- info: dl{ghostImp dl{ghostEq a , b } , dl{ghostNot ψ } } : GSpec C F Γ Δ -/
#guard_msgs in
#check dl{ ghostImp dl{ ghostEq a , b } , dl{ ghostNot ψ } }
end

end Solidity.Examples.GhostState.Rules

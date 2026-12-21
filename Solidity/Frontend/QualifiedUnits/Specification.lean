import Solidity.Frontend.QualifiedUnits.Inheritance

/-! Independent lexical-head and accepted qualified-path judgments. The
relations below do not call the qualified checker. G13 retains expression
typing/access control and overload selection; G14 retains inheritance
validity and C3/override checks. -/
namespace Solidity.Frontend.QualifiedUnits
open Solidity.Source


def ValidScope (P : UnitSet) (u : String) : Option DeclId → Prop
  | none => True
  | some i => i.unit = u ∧ match P.decl? i with
      | none => False
      | some d => Container d.kind

instance instDecidableValidScope (P : UnitSet) (u : String) (scope : Option DeclId) :
    Decidable (ValidScope P u scope) := by
  cases scope with
  | none => exact isTrue True.intro
  | some i =>
    unfold ValidScope
    simp only
    cases P.decl? i <;> simp only <;> infer_instance


end Solidity.Frontend.QualifiedUnits

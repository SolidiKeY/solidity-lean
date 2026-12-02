import Solidity.Correctness.Elab.HoistBasicCongruence

/-! Guards at the operand, ordered arguments, and generated call. -/
namespace Solidity.Examples.ElabTotal.HoistBasicCongruence

open Solidity ElabAgree

variable [FreshNames]

/-- These four forms only request their original operands. -/
example (C : Contract) (rc : ElabRec C) (sc : ElabScope) (op : IncDec) (T : RawTy) :
    let guarded := {rc with hoist := fun e => match e with
      | .num 4 | .num 0 | .incDec _ (.name "i") => rc.hoist e
      | _ => throw "unexpected operand"}
    Agree sc (hoistWith C rc (.field (.num 4) "length"))
      (hoistWith C guarded (.field (.num 4) "length")) ∧
    Agree sc (hoistWith C rc (.index (.num 4) (.num 0)))
      (hoistWith C guarded (.index (.num 4) (.num 0))) ∧
    Agree sc (hoistWith C rc (.index (.num 4) (.incDec op (.name "i"))))
      (hoistWith C guarded (.index (.num 4) (.incDec op (.name "i")))) ∧
    Agree sc (hoistWith C rc (.incDec op (.num 4)))
      (hoistWith C guarded (.incDec op (.num 4))) ∧
    Agree sc (hoistWith C rc (.newArr T (.num 4)))
      (hoistWith C guarded (.newArr T (.num 4))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact hoistWith_field_agree C _ _ _ _ _ (agree_refl _ _)
  · exact hoistWith_index_agree C _ _ _ _ _ (agree_refl _ _) (agree_refl _ _)
  · exact hoistWith_index_agree C _ _ _ _ _ (agree_refl _ _) (agree_refl _ _)
  · exact hoistWith_incDec_agree C _ _ _ _ _ (agree_refl _ _)
  · exact hoistWith_newArr_agree C _ _ _ _ _ (agree_refl _ _)

/-- The named constructor requests its fields in declaration order. -/
example (C : Contract) (rc : ElabRec C) (sc : ElabScope)
    (names : List String) (values : List RawExpr) :
    let fields := (C.structFields "S").map (·.1)
    let expected := RawExpr.call "S"
      (fields.map fun f => (Semantics.lookupBy f (names.zip values)).getD (.num 0))
    let onlyExpected : RawExpr → ElabM (SProg C × RawExpr) := fun e =>
      letI := Classical.propDecidable (e = expected)
      if e = expected then rc.hoist e else throw "unexpected named constructor request"
    let guarded := {rc with hoist := onlyExpected}
    Agree sc (hoistWith C rc (.named "S" names values))
      (hoistWith C guarded (.named "S" names values)) := by
  apply hoistWith_named_agree
  dsimp only
  rw [if_pos rfl]
  exact agree_refl _ _

/-- The modular cases ask for the forward triple or the modulus followed
by the reversed operands. -/
example (C : Contract) (rc : ElabRec C) (sc : ElabScope) (op : ModOp) :
    let guarded := {rc with
      hoist := fun e => match e with
        | .num 3 => rc.hoist e
        | _ => throw "unexpected modulus request"
      hoistArgs := fun args => match args with
        | [.num 1, .num 2, .num 3] | [.num 2, .num 1] => rc.hoistArgs args
        | _ => throw "unexpected modular arguments"}
    let e := RawExpr.modular op (.num 1) (.num 2) (.num 3)
    Agree sc (hoistWith C rc e) (hoistWith C guarded e) := by
  exact hoistWith_modular_agree C _ _ _ _ _ _ _
    (agree_refl _ _) (agree_refl _ _) (agree_refl _ _)

/-- At each direct operand, named or modular entry, replacing the supplied
Hoist callbacks by the actual V2 cut preserves the production run. -/
example (C : Contract) (rc : ElabRec C) (sc : ElabScope) (e : RawExpr)
    (basic : match e with
      | .field .. | .index .. | .incDec .. | .newArr .. | .named .. | .modular .. => True
      | _ => False)
    (K : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) :
    let cut := ElabV2.cut (ElabV2.rank C) (ElabV2.rank C (.hoist e) sc) K
    let full := {rc with hoist := fun a => K (.hoist a)}
    let bounded := {rc with hoist := fun a => cut (.hoist a)}
    Agree sc
      (hoistWith C {full with hoistArgs := hoistArgsWith C full.hoist} e)
      (hoistWith C {bounded with hoistArgs := hoistArgsWith C bounded.hoist} e) := by
  intro cut full bounded
  apply hoistWith_basic_agree_below C full bounded sc e basic
  intro a smaller st memo
  change K (.hoist a) sc st memo = cut (.hoist a) sc st memo
  simp only [cut, ElabV2.cut, if_pos smaller, ReaderT.run]

end Solidity.Examples.ElabTotal.HoistBasicCongruence

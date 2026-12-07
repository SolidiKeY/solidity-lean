import Solidity.Source.ModelWidthV2.Typing

/-! Controls for the unfrozen carrier/typing prototype. These do not prove
producer success, arithmetic evaluation, or accepted-input completeness. -/
namespace Solidity.Examples.Source.ModelWidthV2

open Solidity.Source.ModelWidthV2

/-- The caller carrier admits 255 even at metadata width seven. There is no
new requirement that an existing caller value fit its metadata width. -/
def wideCaller (E : Solidity.Source.Env) : Value E.layout uint7 :=
  .int 255 (by decide)

/-- Zero and greater-than-256 metadata are representable without premises. -/
example : (Ty.integer ⟨false, 0⟩).erase = uint7.erase ∧
    (Ty.integer ⟨false, 257⟩).erase = uint7.erase := ⟨rfl, rfl⟩

/-- Erasure sharing does not authorize relabelling the intrinsic local. -/
theorem cannot_relabel_seven_as_eight :
    ¬ Nonempty (Idx [uint7] (.integer ⟨false, 8⟩)) := by
  rintro ⟨i⟩
  cases i with
  | there i => cases i

/-- The local stays at slot one, behind an unrelated Boolean caller. -/
def callerIndex : Idx [.source .bool, uint7] uint7 := .there .here

example : callerIndex.erase =
    (Solidity.Source.Idx.there .here :
      Solidity.Source.Idx [ .bool, .int Solidity.Source.IntTy.u256 ]
        (.int Solidity.Source.IntTy.u256)) := rfl

/-- A model assignment is intrinsically typed at that exact slot. -/
def callerAssignment (E : Solidity.Source.Env) :
    Expr E [.source .bool, uint7] uint7 :=
  .assign callerIndex (.integer (wideCaller E))

/-- Actual Source local lookup observes the unchanged wide caller value. -/
example (E : Solidity.Source.Env) :
    (Solidity.Source.Locals.cons (.bool true)
      (.cons (wideCaller E) .nil)).get callerIndex.erase = wideCaller E := rfl

/-- Updating the transported integer slot leaves the Boolean prefix intact. -/
example (E : Solidity.Source.Env) (v : Value E.layout uint7) :
    ((Solidity.Source.Locals.cons (.bool true)
      (.cons (wideCaller E) .nil)).set callerIndex.erase v).get .here =
      Solidity.Source.Val.bool true := rfl

/-- A real Source typing derivation can feed the explicit integer embedding.
This establishes a typing endpoint, not evaluation compatibility. -/
def legacyTypedOperand {C : Solidity.Source.Ctx} {e : Solidity.Source.Syn .expr}
    {t : Solidity.Source.IntTy} (d : Solidity.Source.Typed C e (.int t)) :
    Expr C.env (C.tys.map Ty.source) (.integer (Integer.ofSource t)) :=
  .fromSourceInteger (liftTyped d)

/-- Duplicate names are not collapsed by carrier erasure. -/
example :
    (eraseLocals [("x", uint7), ("x", .source .bool)]).map Prod.fst =
      ["x", "x"] := eraseLocals_names _

example : (eraseLocals [("x", uint7), ("x", .source .bool)]).length = 2 :=
  eraseLocals_length _

example (t : Solidity.Source.IntTy) :
    (Integer.ofSource t).signed = t.signed ∧
    (Integer.ofSource t).bits = t.bits :=
  ⟨Integer.ofSource_signed t, Integer.ofSource_bits t⟩

#print axioms cannot_relabel_seven_as_eight
#print axioms Solidity.Source.ModelWidthV2.uint7_carrier

end Solidity.Examples.Source.ModelWidthV2

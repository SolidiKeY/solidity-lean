/-!
# Checked ownership following
The varying computations and the existing, state-indexed Plan constructor are parameters. `Following` stores only actual inventory/encoding/check equations; it assumes no final view, inverse, frame or freshness law. In particular, its result remains the caller's intrinsic Plan type, not an erased state. Matches inspect parameter-only `Option`s, not indexed families (intrinsic Gate G0).
-/

namespace Solidity.Yul.Views.GenericFlow

/-- Intrinsic preparation computations and the checked constructor of an
existing Plan. The inventory computation stays lazy; the constructor receives
every computation equation it needs. -/
structure PreparationShape (Inventory Raw Operation Plan : Type) where
  inventory? : Unit → Option Inventory
  encode? : Inventory → Option Raw
  checkOld : Inventory → Bool
  next? : Raw → Option Inventory
  checkNext : Inventory → Bool
  write? : Raw → Inventory → Option Operation
  build : (old : Inventory) → inventory? () = some old →
    (raw : Raw) → encode? old = some raw → checkOld old = true →
    (next : Inventory) → next? raw = some next → checkNext next = true →
    (op : Operation) → write? raw next = some op → Plan

namespace PreparationShape

variable {Inventory Raw Operation Plan : Type}

/-- The checked output part of a preparation, after the old map has been decoded. -/
abbrev finish? (shape : PreparationShape Inventory Raw Operation Plan) (old : Inventory)
    (oldComputed : shape.inventory? () = some old) (raw : Raw) (encoded : shape.encode? old = some raw)
    (oldChecked : shape.checkOld old = true) : Option Plan :=
  match nextComputed : shape.next? raw with
  | none => none
  | some next =>
    if nextChecked : shape.checkNext next = true then
      match prepared : shape.write? raw next with
      | none => none
      | some op => some (shape.build old oldComputed raw encoded oldChecked next nextComputed nextChecked op prepared)
    else none

/-- The whole checked preparation, with the family's constructor and varying
computations supplied intrinsically. -/
abbrev prepare? (shape : PreparationShape Inventory Raw Operation Plan) : Option Plan :=
  match oldComputed : shape.inventory? () with
  | none => none
  | some old => match encoded : shape.encode? old with
    | none => none
    | some raw =>
      if oldChecked : shape.checkOld old = true then
        shape.finish? old oldComputed raw encoded oldChecked
      else none

theorem finish_eq (shape : PreparationShape Inventory Raw Operation Plan)
    (old oldComputed raw encoded oldChecked) (next : Inventory) (nextComputed : shape.next? raw = some next)
    (nextChecked : shape.checkNext next = true) (op : Operation) (prepared : shape.write? raw next = some op) :
    shape.finish? old oldComputed raw encoded oldChecked =
      some (shape.build old oldComputed raw encoded oldChecked next nextComputed nextChecked op prepared) := by
  unfold finish?
  split
  next absent => rw [absent] at nextComputed; cases nextComputed
  next next' found =>
    have same := Option.some.inj (found.symm.trans nextComputed)
    subst next'
    rw [dif_pos nextChecked]
    split
    next absent => rw [absent] at prepared; cases prepared
    next op' found =>
      have same := Option.some.inj (found.symm.trans prepared)
      subst op'
      rfl

theorem prepare_finish (shape : PreparationShape Inventory Raw Operation Plan)
    (old : Inventory) (oldComputed : shape.inventory? () = some old)
    (raw : Raw) (encoded : shape.encode? old = some raw) (oldChecked : shape.checkOld old = true) :
    shape.prepare? = shape.finish? old oldComputed raw encoded oldChecked := by
  unfold prepare?
  split
  next absent => rw [absent] at oldComputed; cases oldComputed
  next old' found =>
    have same := Option.some.inj (found.symm.trans oldComputed)
    subst old'
    split
    next absent => rw [absent] at encoded; cases encoded
    next raw' found =>
      have same := Option.some.inj (found.symm.trans encoded)
      subst raw'
      rw [dif_pos oldChecked]

end PreparationShape

/-- Already computed input provenance for following preparation. New output
geometry and decoding remain actual checked computations, not law fields. -/
structure Following {Inventory Raw Operation Plan : Type}
    (shape : PreparationShape Inventory Raw Operation Plan) where
  old : Unit → Inventory
  oldComputed : shape.inventory? () = some (old ())
  raw : Raw
  encoded : shape.encode? (old ()) = some raw
  oldChecked : shape.checkOld (old ()) = true

namespace Following

variable {Inventory Raw Operation Plan : Type}
variable {shape : PreparationShape Inventory Raw Operation Plan}

abbrev run? (p : Following shape) : Option Plan :=
  shape.finish? (p.old ()) p.oldComputed p.raw p.encoded p.oldChecked

theorem fresh (p : Following shape) : p.run? = shape.prepare? :=
  (shape.prepare_finish _ _ _ _ _).symm

theorem ready (p : Following shape) (next : Inventory) (computed : shape.next? p.raw = some next)
    (checked : shape.checkNext next = true) (decoded : (shape.write? p.raw next).isSome) : p.run?.isSome := by
  obtain ⟨op,prepared⟩ := Option.isSome_iff_exists.mp decoded
  rw [run?,shape.finish_eq _ _ _ _ _ next computed checked op prepared]
  rfl

/-- A failed actual decoder makes following preparation unsupported, regardless of the new separation check. -/
theorem none_of_write_none (p : Following shape) (next : Inventory) (computed : shape.next? p.raw = some next)
    (missing : shape.write? p.raw next = none) : p.run? = none := by
  unfold run? PreparationShape.finish?
  split
  next absent => rfl
  next next' found =>
    have same := Option.some.inj (found.symm.trans computed)
    subst next'
    split
    next checked =>
      split
      next absent => rfl
      next op prepared => rw [missing] at prepared; cases prepared
    next rejected => rfl

end Following
end Solidity.Yul.Views.GenericFlow

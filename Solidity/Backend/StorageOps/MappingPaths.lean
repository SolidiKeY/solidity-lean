import Solidity.Backend.StorageOps.Traversal

/-!
Mapping preservation along finite typed graph paths, including retained aliases
through arbitrarily many recursive array edges. These are operation-side laws
of the published independent graph meaning, not storage representation frames
or source admission. Clearing retains extents; copying may allocate new paths,
so its law explicitly requires a previously successful mapping read.
-/

namespace Solidity.Backend.StorageOps

open TypeGraph

/-- Default observation commutes with clear, including an absent slot. -/
theorem clear_slot_default {n : Nat} {G : Schema n} {T : TypeGraph.Ty n}
    (slot : Slot G T) :
    slot.clear.getD (Value.dflt T) = (slot.getD (Value.dflt T)).clear := by
  cases slot with
  | absent => exact (Value.clear_dflt T).symm
  | present v => rfl


private theorem clear_mapping_read_aux {n : Nat} {G : Schema n}
    {A B : TypeGraph.Ty n} (path : TypeGraph.Path G A B) (root : Value G A)
    (mapping : ∃ K V, B = TypeGraph.Ty.mapping K V) :
    root.clear.find path = root.find path := by
  induction path with
  | nil =>
    obtain ⟨K, V, equal⟩ := mapping
    subst equal
    cases root
    rfl
  | cons step rest ih =>
    cases step with
    | field position =>
      cases root with
      | node fields => exact ih (fields position) mapping
    | index i =>
      cases root with
      | array extent length live slots =>
        simp only [Value.clear, Value.find, TypeGraph.Path.read, TypeGraph.Step.get]
        by_cases allocated : i.val < extent.val
        · simp only [dif_pos allocated, Option.bind_some]
          by_cases oldLive : i.val < length.val
          · simp only [if_pos oldLive, clear_slot_default]
            exact ih _ mapping
          · simp only [if_neg oldLive]
        · simp only [dif_neg allocated, Option.bind_none]
    | fixed i =>
      cases root with
      | fixed slots =>
        simp only [Value.clear, Value.find, TypeGraph.Path.read, TypeGraph.Step.get]
        split
        · simp only [Option.bind_some, clear_slot_default]
          exact ih _ mapping
        · rfl
    | key k =>
      cases root
      rfl

/-- Clearing keeps the entire result of a mapping-path lookup, including failed
reads. Every retained extent is unchanged; no live-read assertion is made. -/
theorem clear_mapping_read {n : Nat} {G : Schema n} {A : TypeGraph.Ty n}
    {K : PrimTy} {V : TypeGraph.Ty n} (root : Value G A)
    (path : TypeGraph.Path G A (.mapping K V)) :
    root.clear.find path = root.find path :=
  clear_mapping_read_aux path root ⟨K, V, rfl⟩


end Solidity.Backend.StorageOps

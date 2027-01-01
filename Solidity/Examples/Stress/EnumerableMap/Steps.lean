import Solidity.Examples.Stress.EnumerableMap
import Solidity.Examples.Stress.EnumerableMap.Model
import Solidity.Examples.SumInvariants.ERC721Ownership

/-! Project the initialized storage and individual storage operations of
`EnumerableMap` to the key-list model. -/
namespace Solidity.Examples.Stress.EnumerableMap.Invariant
open MappingSum SumInvariants
open SumInvariants.DocsBallot (upd)
open SumInvariants.ERC721Ownership (read_key read_root)
attribute [local semireducible] Path.append Path.index

/-! ## The elements of a word array -/
section Arrays
variable {C : Contract} {s t : Storage C} {r : SRef C (.array (.prim .uint))}
/-- The live elements. -/
def elems (s : Storage C) (r : SRef C (.array (.prim .uint))) : List Word :=
  match s.find r with
  | some (.array e _ _) => e.toList.map SVal.view
  | none => []
theorem elems_frame {T : Ty} {q : SRef C T} {x : SVal T} (ne : q.root ≠ r.root) (h : s.save q x = some t) :
    elems t r = elems s r := by
  unfold elems; rw [Storage.find_save_frame _ h]
  rw [SRef.labels_eq, SRef.labels_eq, Theory.diverges, if_neg]
  simp only [Semantics.Selector.root.injEq]; exact ne
theorem elems_push {x : Word} (h : (s.push r fun _ => some (.prim x)) = some t) :
    (∃ y, s.save r y = some t) ∧ elems t r = elems s r ++ [x] := by
  obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.1 h
  cases v with | array e sh hn =>
  obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.1 h; cases hy
  split at h
  · refine ⟨⟨_, h⟩, ?_⟩; unfold elems; rw [Storage.find_save_same h, hv]
    simp only [SVec.toList_ofList, List.map_append, SVal.view_array]; rfl
  · cases h
theorem elems_pop {keep : Bool} (h : s.pop keep r = some t) :
    (∃ y, s.save r y = some t) ∧ elems t r = (elems s r).dropLast := by
  obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.1 h
  cases v with | array e sh hn =>
  dsimp only at h; split at h
  · cases h
  · refine ⟨⟨_, h⟩, ?_⟩; unfold elems; rw [Storage.find_save_same h, hv]
    simp only [SVec.toList_ofList, SVal.view_array, List.map_dropLast]
theorem elems_delete (h : s.delete r = some t) : (∃ y, s.save r y = some t) ∧ elems t r = [] := by
  obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.1 h
  cases v with | array e sh hn =>
  rw [SVal.defaultOf_array] at h; refine ⟨⟨_, h⟩, ?_⟩; unfold elems; rw [Storage.find_save_same h]
  simp only [SVec.toList, List.map_nil]
/-- A write in bounds. -/
theorem elems_write {i x : Word} (hc : s.checkIndex r (.arr .dyn) i = some ())
    (h : s.save (r.index (.arr .dyn) i) (.prim x) = some t) :
    i.val.toNat < (elems s r).length ∧ elems t r = (elems s r).set i.val.toNat x := by
  obtain ⟨v, hv, hc⟩ := Storage.checkIndex_some hc
  cases v with | @array _ n e sh hn =>
  have hl : i.val.toNat < n := by
    by_cases hl : i.val.toNat < n
    · exact hl
    · cases (if_neg hl : (if i.val.toNat < n then some () else none) = none).symm.trans hc
  have he : i.val.toNat < e.toList.length := by rw [SVec.length_toList]; exact hl
  obtain ⟨x', hs, rfl⟩ := Storage.save_some h
  rw [SVal.save_eq_saveM] at hs
  obtain ⟨y, y', hy, hy', hx⟩ := SVal.saveM_append _ r.path (.at i .nil) _ hs
  have e1 : s.find r = some y := by rw [← hy, ← SVal.find_eq_findM]; rfl
  have e2 : Storage.find (s.set r.hroot x') r = some y' := by
    unfold Storage.find; rw [SFields.get_set_same, SVal.find_eq_findM]; exact SVal.findM_saveM _ _ _ hx
  rw [hv] at e1; cases e1
  simp only [SVal.saveM, List.getElem?_append_left he, List.getElem?_eq_getElem he, Option.bind_eq_bind,
    Option.bind_some, Option.some.injEq] at hy'
  subst hy'
  have hk : (e.toList ++ sh.toList).set i.val.toNat (.prim x) = e.toList.set i.val.toNat (.prim x) ++ sh.toList :=
    List.set_append_left _ _ he
  unfold elems; rw [e2, hv]
  simp only [List.length_map, SVec.toList_ofList, hk]
  refine ⟨he, ?_⟩
  rw [List.take_append_of_le_length (by simp [SVec.length_toList]),
    List.take_of_length_le (by simp [SVec.length_toList]),
    List.map_set]; rfl
end Arrays

/-- What the storage holds. -/
abbrev ix : MapSlot EnumerableMap := ⟨"_index", rfl⟩
abbrev vals : MapSlot EnumerableMap := ⟨"_values", rfl⟩
abbrev arr : SRef EnumerableMap (.array (.prim .uint)) := .ofRoot "_keys" rfl
def model (s : Storage EnumerableMap) : Model :=
  ⟨elems s arr, fun a => readWord s (ix.cell a), fun a => readWord s (vals.cell a)⟩
section Writes
variable {s t : Storage EnumerableMap} {k v : Word}
theorem model_index (h : s.save (ix.cell k) (.prim v) = some t) :
    model t = { model s with index := upd (model s).index k v.val } := by
  unfold model upd; congr 1
  · exact elems_frame (r := arr) (show "_index" ≠ "_keys" by decide) h
  · funext a; dsimp only; split
    · subst_vars; exact read_save h
    · exact read_key (Ne.symm ‹_›) h
  · funext a; exact read_root (show "_index" ≠ "_values" by decide) h
theorem model_value (h : s.save (vals.cell k) (.prim v) = some t) : model t = (model s).put k v.val := by
  unfold model Model.put upd; congr 1
  · exact elems_frame (r := arr) (show "_values" ≠ "_keys" by decide) h
  · funext a; exact read_root (show "_values" ≠ "_index" by decide) h
  · funext a; dsimp only; split
    · subst_vars; exact read_save h
    · exact read_key (Ne.symm ‹_›) h
theorem model_keys {T : Ty} {r : SRef EnumerableMap T} {x : SVal T} (hr : r.root = "_keys")
    (h : s.save r x = some t) : model t = { model s with keys := elems t arr } := by
  unfold model; congr 1
  · funext a; exact read_root (by rw [hr]; exact (show "_keys" ≠ "_index" by decide)) h
  · funext a; exact read_root (by rw [hr]; exact (show "_keys" ≠ "_values" by decide)) h
theorem model_push (h : (s.push arr fun _ => some (.prim v)) = some t) :
    model t = { model s with keys := (model s).keys ++ [v] } := by
  obtain ⟨⟨y, hy⟩, e⟩ := elems_push h; rw [model_keys rfl hy, e]; rfl
theorem model_pop (h : s.pop false arr = some t) : model t = { model s with keys := (model s).keys.dropLast } := by
  obtain ⟨⟨y, hy⟩, e⟩ := elems_pop h; rw [model_keys rfl hy, e]; rfl
theorem model_delete (h : s.delete arr = some t) : model t = { model s with keys := [] } := by
  obtain ⟨⟨y, hy⟩, e⟩ := elems_delete h; rw [model_keys rfl hy, e]
theorem model_owner {r : SRef EnumerableMap (.prim .uint)} (hr : r.root = "owner") (h : s.save r (.prim v) = some t) :
    model t = model s := by
  unfold model; congr 1
  · exact elems_frame (r := arr) (by rw [hr]; exact (show "owner" ≠ "_keys" by decide)) h
  · funext a; exact read_root (by rw [hr]; exact (show "owner" ≠ "_index" by decide)) h
  · funext a; exact read_root (by rw [hr]; exact (show "owner" ≠ "_values" by decide)) h
end Writes

theorem model_init : model (Storage.init EnumerableMap) = ⟨[], fun _ => 0, fun _ => 0⟩ := by
  unfold model; congr 1
  · unfold elems Storage.find Storage.init; dsimp only [arr, SRef.ofRoot]
    rw [SFields.dflt_get (rfl : EnumerableMap.rootType "_keys" = some (.array (.prim .uint))), SVal.dflt_array, SVal.find_nil]
    simp only [SVec.toList, List.map_nil]
  · funext a; exact SumInvariants.ERC721Ownership.read_init ix a
  · funext a; exact SumInvariants.ERC721Ownership.read_init vals a
theorem model_initialized : (model (Storage.init EnumerableMap)).Linked := by
  rw [model_init]
  exact Model.Linked.empty

section KeyObservations
variable {s t : Storage EnumerableMap} {i x : Word}

theorem model_write (hc : s.checkIndex arr (.arr .dyn) i = some ())
    (h : s.save (arr.index (.arr .dyn) i) (.prim x) = some t) :
    model t = { model s with keys := (model s).keys.set i.val.toNat x } := by
  rw [model_keys rfl h, (elems_write hc h).2]
  rfl
end KeyObservations
end Solidity.Examples.Stress.EnumerableMap.Invariant

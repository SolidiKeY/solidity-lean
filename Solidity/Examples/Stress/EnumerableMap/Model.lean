import Solidity.Calculus.Sum.Update

/-!
# The enumerable map as a list of keys and two functions

`Model` is what the contract's storage holds. `Linked` says that the index inverts the key list and
that an absent key has the value 0; `set`, `remove`, `clear` and `put` at a present key keep it and do to
`lookup`, the mathematical map, what their names say.
-/
namespace Solidity.Examples.Stress.EnumerableMap.Invariant
open MappingSum
/-! ## The map as a list of keys and two functions -/
@[ext] structure Model where
  keys : List Word
  index : Word → Int
  value : Word → Int
/-- One entry replaced. -/
def upd (f : Word → Int) (k : Word) (x : Int) : Word → Int := fun a => if a = k then x else f a
namespace Model
variable (m : Model)
def put (k : Word) (x : Int) : Model := { m with value := upd m.value k x }
/-- `set`: a new key goes last, a present one keeps its place. -/
def set (k : Word) (x : Int) : Model :=
  if m.index k = 0 then ⟨m.keys ++ [k], upd m.index k (m.keys.length + 1), upd m.value k x⟩ else m.put k x
/-- The last key moved to position `p`. -/
def swap (p : Int) : Model :=
  match m.keys.getLast? with
  | some l => { m with keys := m.keys.set (p - 1).toNat l, index := upd m.index l p }
  | none => m
/-- The last key dropped, and the entry of `k` cleared. -/
def drop (k : Word) : Model := ⟨m.keys.dropLast, upd m.index k 0, upd m.value k 0⟩
/-- `remove`: swap with the last key unless `k` is last, then pop. -/
def remove (k : Word) : Model :=
  if m.index k = 0 then m else
  if m.index k = m.keys.length then m.drop k else (m.swap (m.index k)).drop k
/-- `clear` after its first `n` keys. -/
def wipe (n : Nat) : Model :=
  ⟨m.keys, fun a => if a ∈ m.keys.take n then 0 else m.index a,
    fun a => if a ∈ m.keys.take n then 0 else m.value a⟩
def clear : Model := { m.wipe m.keys.length with keys := [] }
/-- The mathematical map. -/
def lookup (a : Word) : Option Int := if m.index a = 0 then none else some (m.value a)
/-- The index inverts the key array, and an absent key has the value 0. -/
structure Linked : Prop where
  index : ∀ (n : Nat) a, m.keys[n]? = some a → m.index a = n + 1
  key : ∀ a, m.index a ≠ 0 → ∃ n : Nat, m.keys[n]? = some a
  absent : ∀ a, m.index a = 0 → m.value a = 0
variable {m}
theorem Linked.nodup (h : m.Linked) : m.keys.Nodup := by
  rw [List.Nodup, List.pairwise_iff_getElem]; intro i j hi hj hij e
  have a := h.index i _ (List.getElem?_eq_getElem hi); have b := h.index j _ (List.getElem?_eq_getElem hj)
  rw [e] at a; omega
theorem Linked.empty : Linked ⟨[], fun _ => 0, fun _ => 0⟩ :=
  ⟨fun n a h => by simp at h, fun _ h => (h rfl).elim, fun _ _ => rfl⟩
theorem Linked.put (h : m.Linked) {k : Word} (hk : m.index k ≠ 0) (x : Int) : (m.put k x).Linked :=
  ⟨h.index, h.key, fun a (ha : m.index a = 0) => by
    unfold Model.put upd; dsimp only; rw [if_neg (by rintro rfl; exact hk ha)]; exact h.absent a ha⟩
theorem Linked.set (h : m.Linked) (k : Word) (x : Int) : (m.set k x).Linked := by
  unfold Model.set; split
  · rename_i hk
    refine ⟨fun n a hn => ?_, fun a ha => ?_, fun a ha => ?_⟩ <;> unfold upd at * <;> dsimp only at *
    · rw [List.getElem?_append] at hn; split at hn
      · have := h.index n a hn; rw [if_neg (by rintro rfl; omega)]; exact this
      · rename_i hl
        have : n - m.keys.length = 0 := by
          by_cases e : n - m.keys.length = 0
          · exact e
          · rw [List.getElem?_eq_none (by simp; omega)] at hn; cases hn
        rw [this] at hn; cases hn; rw [if_pos rfl]; omega
    · by_cases e : a = k
      · subst e; exact ⟨m.keys.length, by simp⟩
      · rw [if_neg e] at ha; obtain ⟨n, hn⟩ := h.key a ha
        have hl := (List.getElem?_eq_some_iff.1 hn).1
        exact ⟨n, by rw [List.getElem?_append_left hl]; exact hn⟩
    · by_cases e : a = k
      · subst e; rw [if_pos rfl] at ha; omega
      · rw [if_neg e] at ha ⊢; exact h.absent a ha
  · rename_i hk; exact h.put hk x
theorem Linked.drop (h : m.Linked) {k : Word} (hk : m.index k = m.keys.length) (h0 : m.index k ≠ 0) :
    (m.drop k).Linked := by
  refine ⟨fun n a hn => ?_, fun a ha => ?_, fun a ha => ?_⟩ <;> unfold Model.drop upd at * <;> dsimp only at *
  · rw [List.getElem?_dropLast] at hn; split at hn
    · have := h.index n a hn; rw [if_neg (by rintro rfl; omega)]; exact this
    · cases hn
  · by_cases e : a = k
    · rw [if_pos e] at ha; exact (ha rfl).elim
    · rw [if_neg e] at ha; obtain ⟨n, hn⟩ := h.key a ha
      refine ⟨n, ?_⟩; rw [List.getElem?_dropLast, if_pos]; exact hn
      have hl := (List.getElem?_eq_some_iff.1 hn).1
      by_cases el : n = m.keys.length - 1
      · obtain ⟨j, hj⟩ := h.key k h0; have := h.index j k hj
        have : j = n := by omega
        subst this; rw [hj] at hn; exact (e (Option.some.inj hn).symm).elim
      · omega
  · by_cases e : a = k
    · rw [if_pos e]
    · rw [if_neg e] at ha ⊢; exact h.absent a ha
theorem Linked.swap (h : m.Linked) {k : Word} (hk : m.index k ≠ m.keys.length) (h0 : m.index k ≠ 0) :
    ((m.swap (m.index k)).drop k).Linked := by
  obtain ⟨j, hj⟩ := h.key k h0; have ej := h.index j k hj
  have hl := (List.getElem?_eq_some_iff.1 hj).1
  obtain ⟨l, el⟩ : ∃ l, m.keys[m.keys.length - 1]? = some l := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have il := h.index _ l el
  have es : m.swap (m.index k) = { m with keys := m.keys.set j l, index := upd m.index l (m.index k) } := by
    unfold Model.swap; rw [List.getLast?_eq_getElem?, el]; dsimp only
    rw [show (m.index k - 1).toNat = j by omega]
  have nk : l ≠ k := by rintro rfl; omega
  rw [es]
  refine ⟨fun n a hn => ?_, fun a ha => ?_, fun a ha => ?_⟩ <;> unfold Model.drop upd at * <;> dsimp only at *
  · rw [List.getElem?_dropLast, List.length_set] at hn; split at hn
    · by_cases e : j = n
      · subst e; rw [List.getElem?_set_self hl] at hn; cases hn; rw [if_neg nk, if_pos rfl]; exact ej
      · rw [List.getElem?_set_ne e] at hn; have := h.index n a hn
        rw [if_neg (by rintro rfl; omega), if_neg (by rintro rfl; omega)]; exact this
    · cases hn
  · by_cases e : a = k
    · rw [if_pos e] at ha; exact (ha rfl).elim
    rw [if_neg e] at ha
    by_cases e' : a = l
    · subst e'; refine ⟨j, ?_⟩
      rw [List.getElem?_dropLast, List.length_set, if_pos (by omega), List.getElem?_set_self hl]
    · rw [if_neg e'] at ha; obtain ⟨n, hn⟩ := h.key a ha; refine ⟨n, ?_⟩
      have := (List.getElem?_eq_some_iff.1 hn).1
      have n1 : j ≠ n := by rintro rfl; rw [hj] at hn; exact e (Option.some.inj hn).symm
      have n2 : n ≠ m.keys.length - 1 := by rintro rfl; rw [el] at hn; exact e' (Option.some.inj hn).symm
      rw [List.getElem?_dropLast, List.length_set, if_pos (by omega), List.getElem?_set_ne n1]; exact hn
  · by_cases e : a = k
    · rw [if_pos e]
    rw [if_neg e] at ha ⊢
    by_cases e' : a = l
    · rw [if_pos e'] at ha; exact (h0 ha).elim
    · rw [if_neg e'] at ha; exact h.absent a ha
theorem Linked.remove (h : m.Linked) (k : Word) : (m.remove k).Linked := by
  unfold Model.remove; split
  · exact h
  · rename_i h0; split
    · rename_i hk; exact h.drop hk h0
    · rename_i hk; exact h.swap hk h0
theorem Linked.mem (h : m.Linked) {a : Word} : m.index a ≠ 0 ↔ a ∈ m.keys :=
  ⟨fun ha => List.mem_iff_getElem?.2 (h.key a ha), fun ha => by
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 ha; have := h.index n a hn; omega⟩
theorem Linked.clear_eq (h : m.Linked) : m.clear = ⟨[], fun _ => 0, fun _ => 0⟩ := by
  unfold Model.clear wipe; simp only [List.take_length]; congr 1 <;> funext a <;> split
  · rfl
  · rename_i ha; exact Classical.byContradiction fun e => ha (h.mem.1 e)
  · rfl
  · rename_i ha; exact h.absent a (Classical.byContradiction fun e => ha (h.mem.1 e))

/-! ### What each operation does to the mathematical map -/
theorem lookup_set (k : Word) (x : Int) (a : Word) :
    (m.set k x).lookup a = if a = k then some x else m.lookup a := by
  unfold set put lookup upd; split <;> dsimp only <;> by_cases e : a = k
  · subst e; rw [if_pos rfl, if_pos rfl, if_pos rfl, if_neg (by omega)]
  · rw [if_neg e, if_neg e, if_neg e]
  · subst e; rw [if_pos rfl, if_pos rfl, if_neg ‹_›]
  · rw [if_neg e, if_neg e]
theorem lookup_put {k : Word} (hk : m.index k ≠ 0) (x : Int) (a : Word) :
    (m.put k x).lookup a = if a = k then some x else m.lookup a := by
  unfold put lookup upd; dsimp only; by_cases e : a = k
  · subst e; rw [if_pos rfl, if_pos rfl, if_neg hk]
  · rw [if_neg e, if_neg e]
theorem lookup_remove (h : m.Linked) (k a : Word) :
    (m.remove k).lookup a = if a = k then none else m.lookup a := by
  unfold remove; split
  · rename_i hk; split
    · subst_vars; exact if_pos hk
    · rfl
  rename_i h0
  have key : ∀ n : Model, (n.index a = 0 ↔ m.index a = 0) → n.value a = m.value a →
      (n.drop k).lookup a = if a = k then none else m.lookup a := by
    intro n hi hv; unfold drop lookup upd; dsimp only; by_cases e : a = k
    · simp [e]
    · rw [if_neg e, if_neg e, if_neg e, hv]; simp only [hi]
  split
  · exact key m Iff.rfl rfl
  · apply key <;> unfold swap <;> split
    · rename_i l hl; unfold upd; dsimp only; split
      · rename_i e; subst e
        have := h.mem.2 (List.mem_of_getLast? hl); simp only [h0, this]
      · exact Iff.rfl
    · exact Iff.rfl
    · rfl
    · rfl
theorem lookup_clear (h : m.Linked) (a : Word) : m.clear.lookup a = none := by rw [h.clear_eq]; rfl
end Model
end Solidity.Examples.Stress.EnumerableMap.Invariant

/-!
# DoubleEndedQueue: the queue as a list, on integers

A queue is two `int128` indices and a slot for each index.  Its items are the
slots from `b` up to `e`, the index wrapping from `2^127 - 1` to `-2^127`.
The two lemmas say what one item more at either end does to the list, also
where the index wraps; a pop is a push read backwards.
-/
namespace Solidity.Examples.Stress.DoubleEndedQueue

/-- An integer as an `int128`, as `unchecked` arithmetic leaves it. -/
def wrap (x : Int) : Int := (x + 170141183460469231731687303715884105728) %
  340282366920938463463374607431768211456 - 170141183460469231731687303715884105728

/-- The range of an `int128`. -/
def In128 (x : Int) : Prop :=
  -170141183460469231731687303715884105728 ≤ x ∧ x < 170141183460469231731687303715884105728

/-- How many items lie between the indices, counted around the wrap. -/
def size (b e : Int) : Nat := ((e - b) % 340282366920938463463374607431768211456).toNat

/-- The items from `b` to `e`, front first. -/
def items (b e : Int) (f : Int → Int) : List Int :=
  (List.range (size b e)).map fun i : Nat => f (wrap (b + i))

theorem items_length (b e : Int) (f : Int → Int) : (items b e f).length = size b e := by
  simp only [items, List.length_map, List.length_range]

theorem size_lt (b e : Int) : size b e < 340282366920938463463374607431768211456 := by
  unfold size; omega

/-- Equal indices are the empty queue: a full one keeps a slot free. -/
theorem items_empty {b e : Int} (f : Int → Int) (h : b = e) : items b e f = [] := by
  have : size b e = 0 := by unfold size; omega
  rw [items, this]; rfl

/-- One item more at the back, unless that makes the indices meet. -/
theorem items_back {b e e' : Int} {f f' : Int → Int} (hb : In128 b) (he : In128 e)
    (he' : e' = wrap (e + 1)) (hne : e' ≠ b) (hf : ∀ k, In128 k → k ≠ e → f' k = f k) :
    items b e' f' = items b e f ++ [f' e] := by
  unfold In128 at hb he hf
  have hs : size b e' = size b e + 1 := by unfold size; unfold wrap at he'; omega
  have hlast : wrap (b + (size b e : Int)) = e := by unfold wrap size; omega
  rw [items, hs, List.range_succ, List.map_append, List.map_singleton, hlast, items]
  congr 1
  refine List.map_congr_left fun i hi => ?_
  have hi := List.mem_range.1 hi
  unfold size at hi
  exact hf _ (by unfold wrap; omega) (by unfold wrap; omega)

/-- One item more at the front, unless that makes the indices meet. -/
theorem items_front {b b' e : Int} {f f' : Int → Int} (he : In128 e)
    (hb' : b' = wrap (b - 1)) (hne : b' ≠ e) (hf : ∀ k, In128 k → k ≠ b' → f' k = f k) :
    items b' e f' = f' b' :: items b e f := by
  unfold In128 at he hf
  have hs : size b' e = size b e + 1 := by unfold size; unfold wrap at hb'; omega
  have h0 : wrap (b' + ((0 : Nat) : Int)) = b' := by unfold wrap at hb' ⊢; omega
  rw [items, hs, List.range_succ_eq_map, List.map_cons, h0, List.map_map, items]
  congr 1
  refine List.map_congr_left fun i hi => ?_
  have hi := List.mem_range.1 hi
  unfold size at hi
  have hw : wrap (b' + ((i + 1 : Nat) : Int)) = wrap (b + i) := by
    unfold wrap at hb' ⊢; omega
  show f' (wrap (b' + ((i + 1 : Nat) : Int))) = _
  rw [hw]
  exact hf _ (by unfold wrap; omega) (by unfold wrap at hb' ⊢; omega)

end Solidity.Examples.Stress.DoubleEndedQueue

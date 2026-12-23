import Solidity.Solkey.Taclets.NestedArrays
import Solidity.Taclets.Remaining.Cube.Transfer

/-!
# The cubes' old slots

`fdf` and `fdfTarget` are `uint[2][][2]`: two arrays of rows.  A leaf holds in
every storage, so in every pair of arrays a `delete` clears.  A cleared array
has no live element and keeps its old slots past the end, which a later push
or copy exposes; `cube_old1 v` and `cube_old2 v` split the cleared `v` by its
first one or two old slots, as many as the leaf then exposes.
-/

namespace Solidity.Taclets.Cube

open Solidity

/-- The contract. -/
abbrev NA : Contract := Solkey.Taclets.NestedArrays

/-- `uint[2]` -/
abbrev Row : Ty := .ref (.fixed (.prim .uint) 2)

/-- `uint[2][]`, a slot of `fdf` or `fdfTarget`. -/
abbrev Slot : Ty := .ref (.array Row)

/-- A row. -/
abbrev row (a b : PrimTy.uint.Denote) : SVal Row := .fixed (.cons (.prim a) (.cons (.prim b) .nil))

/-- An array with no live element, its old slots `l`. -/
abbrev cleared (l : SList Row) : SVal Slot := .array .nil l SVal.zero_lt_bound

/-- A cleared array by its first old slot. -/
inductive Old1 : SVal Slot → Prop
  | none : Old1 (cleared .nil)
  | some (a b : PrimTy.uint.Denote) (l : SList Row) : Old1 (cleared (.cons (row a b) l))

/-- A cleared array by its first two old slots. -/
inductive Old2 : SVal Slot → Prop
  | none : Old2 (cleared .nil)
  | one (a b : PrimTy.uint.Denote) : Old2 (cleared (.cons (row a b) .nil))
  | two (a b c d : PrimTy.uint.Denote) (l : SList Row) :
      Old2 (cleared (.cons (row a b) (.cons (row c d) l)))

theorem defaultOf_slot (v : SVal Slot) : ∃ l, v.defaultOf = cleared l := by
  cases v with
  | array e sh h => exact ⟨_, SVal.defaultOf_array e sh h⟩

theorem slots_cases : (l : SList Row) → l = .nil ∨ ∃ a b l', l = .cons (row a b) l'
  | .nil => .inl rfl
  | .cons (.fixed (.cons (.prim a) (.cons (.prim b) .nil))) l => .inr ⟨a, b, l, rfl⟩

theorem old1 (v : SVal Slot) : Old1 v.defaultOf := by
  obtain ⟨l, e⟩ := defaultOf_slot v
  rw [e]
  obtain rfl | ⟨a, b, l, rfl⟩ := slots_cases l
  · exact .none
  · exact .some a b l

theorem old2 (v : SVal Slot) : Old2 v.defaultOf := by
  obtain ⟨l, e⟩ := defaultOf_slot v
  rw [e]
  obtain rfl | ⟨a, b, l, rfl⟩ := slots_cases l
  · exact .none
  · obtain rfl | ⟨c, d, l, rfl⟩ := slots_cases l
    · exact .one a b
    · exact .two a b c d l

/-- Splits the cleared `v` by its first old slot. -/
macro "cube_old1 " v:term : tactic =>
  `(tactic| (have h := old1 $v; generalize SVal.defaultOf $v = w at h ⊢; cases h))

/-- Splits the cleared `v` by its first two old slots. -/
macro "cube_old2 " v:term : tactic =>
  `(tactic| (have h := old2 $v; generalize SVal.defaultOf $v = w at h ⊢; cases h))

/-- The state variables the cubes do not touch, and the rest of a state. -/
structure Rest where
  fixedFixed : SVal (.ref (.fixed Row 2))
  fixedFixedTarget : SVal (.ref (.fixed Row 2))
  dynFixed : SVal Slot
  fixedDyn : SVal (.ref (.fixed (.ref (.array (.prim .uint))) 2))
  fixedDynShort : SVal (.ref (.fixed (.ref (.array (.prim .uint))) 1))
  dynDyn : SVal (.ref (.array (.ref (.array (.prim .uint)))))
  dynDynTarget : SVal (.ref (.array (.ref (.array (.prim .uint)))))
  smallGrid : SVal (.ref (.fixed Row 2))
  bigGrid : SVal (.ref (.fixed (.ref (.fixed (.prim .uint) 3)) 3))
  dynFixedDyn : SVal (.ref (.array (.ref (.fixed (.ref (.array (.prim .uint))) 2))))
  dynFixedDynTarget : SVal (.ref (.array (.ref (.fixed (.ref (.array (.prim .uint))) 2))))
  net : Ledger
  selfBalance : PrimTy.uint.Denote
  tx : TTx

/-- The storage where `fdf` is `[e₀, e₁]` and `fdfTarget` is `[f₀, f₁]`. -/
def Rest.storage (r : Rest) (e₀ e₁ f₀ f₁ : SVal Slot) : Storage NA :=
  .cons r.fixedFixed (.cons r.fixedFixedTarget (.cons r.dynFixed (.cons r.fixedDyn
    (.cons r.fixedDynShort (.cons r.dynDyn (.cons r.dynDynTarget (.cons r.smallGrid
      (.cons r.bigGrid (.cons (.fixed (.cons e₀ (.cons e₁ .nil)))
        (.cons (.fixed (.cons f₀ (.cons f₁ .nil)))
          (.cons r.dynFixedDyn (.cons r.dynFixedDynTarget .nil))))))))))))

/-- The state with that storage and the heap `hp`. -/
def Rest.state (r : Rest) (e₀ e₁ f₀ f₁ : SVal Slot) {H : HTy} (hp : Heap H) : State NA [] :=
  ⟨r.storage e₀ e₁ f₀ f₁, H, hp, (), r.net, r.selfBalance, r.tx⟩

/-- Every state is one of those. -/
theorem state_cases {P : State NA [] → Prop}
    (h : ∀ (r : Rest) (e₀ e₁ f₀ f₁ : SVal Slot) (H : HTy) (hp : Heap H),
      P (r.state e₀ e₁ f₀ f₁ hp)) : (σ : State NA []) → P σ
  | ⟨.cons a (.cons b (.cons c (.cons d (.cons e (.cons f (.cons g (.cons i (.cons j
      (.cons (.fixed (.cons e₀ (.cons e₁ .nil))) (.cons (.fixed (.cons f₀ (.cons f₁ .nil)))
        (.cons k (.cons l .nil)))))))))))), H, hp, (), n, s, t⟩ =>
    h ⟨a, b, c, d, e, f, g, i, j, k, l, n, s, t⟩ e₀ e₁ f₀ f₁ H hp

/-- A leaf is valid where it runs to `true` from every state. -/
theorem valid_of {ψ : Fml NA []}
    (h : ∀ (r : Rest) (e₀ e₁ f₀ f₁ : SVal Slot) (H : HTy) (hp : Heap H) (ω : Vals NA),
      Cfg.chk ⟨ψ, r.state e₀ e₁ f₀ f₁ hp, ω, 0⟩ = true) : Fml.Valid ψ :=
  state_cases fun r e₀ e₁ f₀ f₁ H hp => chk_sound ψ _ (h r e₀ e₁ f₀ f₁ H hp)

/-- A leaf that reads only its own memory is valid where it runs to `true`
from every state with no memory. -/
theorem valid_of_noMem {ψ : Fml NA []} (hψ : ψ.elemMem = true)
    (h : ∀ (r : Rest) (e₀ e₁ f₀ f₁ : SVal Slot) (ω : Vals NA),
      Cfg.chk ⟨ψ, r.state e₀ e₁ f₀ f₁ Heap.empty, ω, 0⟩ = true) : Fml.Valid ψ :=
  state_cases fun r e₀ e₁ f₀ f₁ _ _ => chk_sound ψ _ fun ω =>
    chk_noMem ψ hψ _ ω (h r e₀ e₁ f₀ f₁ ω.unset)

end Solidity.Taclets.Cube

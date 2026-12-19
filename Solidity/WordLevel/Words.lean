import Solidity.WordLevel.ReadCorrect

/-!
# Word-level pilot: full-word storage facts of a geometric view

What Pass A's writes use of `Shrink.LayoutView.Geometric`: a full-word
scalar at offset `0` of a storage slot reads as the slot's word and writes
as `saveSlot`, and the members of a struct of full words lie one per slot
from the struct's slot.  Words below `2 ^ 256` are their own `toWord`.
-/

namespace Solidity.WordLevel

open Solidity.Goals.Shrink
open Solidity.Yul.Views

theorem pow256 : (256 : Nat) ^ 32 = 2 ^ 256 := by decide

theorem toWord_val {n : Nat} (h : n < 2 ^ 256) : (toWord n).val = n := Nat.mod_eq_of_lt h

theorem toWord_inj {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) (h : toWord a = toWord b) :
    a = b := by
  rw [← toWord_val ha, ← toWord_val hb, h]

theorem toWord_self (w : Roadmap.Word) : toWord w.val = w := Fin.ext (toWord_val w.isLt)

theorem two256 : (2 : Nat) ^ 256 =
    115792089237316195423570985008687907853269984665640564039457584007913129639936 := rfl

theorem PrimTy.word_lt : ∀ (p : PrimTy) (v : p.Denote), PrimTy.word p v < 2 ^ 256
  | .bool, b => by rw [two256]; cases b <;> simp [PrimTy.word]
  | .uint, v => by
    have h := v.2
    simp only [PrimTy.inRange, decide_eq_true_eq] at h
    simp only [PrimTy.word]
    have : ((2 ^ 256 : Nat) : Int) = (2 : Int) ^ 256 := by norm_cast
    omega
  | .int, v => by
    simp only [PrimTy.word]
    have hp : (0 : Int) < 2 ^ 256 := by
      have := Int.natCast_pos.mpr (Nat.pow_pos (n := 256) (by decide : 0 < 2))
      simpa only [Int.natCast_pow, Int.cast_ofNat_Int] using this
    have h1 : 0 ≤ v.1 % (2 ^ 256 : Int) := Int.emod_nonneg _ (Int.ne_of_gt hp)
    have h2 : v.1 % (2 ^ 256 : Int) < 2 ^ 256 := Int.emod_lt_of_pos _ hp
    exact (Int.toNat_lt h1).mpr (by simpa only [Int.natCast_pow, Int.cast_ofNat_Int] using h2)

/-- The full-word field of a slot. -/
def f32 : Field := ⟨0, 32, by decide, by decide⟩

variable {V : LayoutView} (hg : V.Geometric) (P : Params)

include hg in
/-- A full word reads as the slot's word. -/
theorem read32 (s : Roadmap.Word) (m : Phys) :
    V.geometry.read P (.scalar 32) ⟨.storage, s.val, 0⟩ m = some (.leaf (m.storage s).val) := by
  have h := (hg.scalar P .storage f32 s m trivial).1
  simp only [Geometry.read]
  have e : f32.width = 32 := rfl
  have o : f32.offset = 0 := rfl
  rw [e, o] at h
  rw [h]
  simp only [Option.map_some, Field.findWord, Field.find, Field.base, Field.modulus, f32,
    Nat.pow_zero, Nat.div_one, Phys.slots, pow256]
  rw [Nat.mod_eq_of_lt (m.storage s).isLt]

include hg in
/-- A full word writes as `saveSlot`. -/
theorem write32 (s : Roadmap.Word) (v : Nat) (hv : v < 2 ^ 256) (m : Phys) :
    V.geometry.write P (.scalar 32) ⟨.storage, s.val, 0⟩ (.leaf v) m =
      some (m.withStorage (saveSlot m.storage s (toWord v))) := by
  have hv' : v < f32.modulus := by simp only [Field.modulus, f32, pow256]; exact hv
  have h := (hg.scalar P .storage f32 s m trivial).2.1 ⟨v, hv'⟩
  have e : f32.width = 32 := rfl
  have o : f32.offset = 0 := rfl
  rw [e, o] at h
  have c : (0 < 32 ∧ 32 ≤ 32 ∧ v < 256 ^ 32) := ⟨by decide, by decide, by rw [pow256]; exact hv⟩
  simp only [Geometry.write, if_pos c]
  rw [h]
  have hs : f32.saveWord (m.storage s) ⟨v, hv'⟩ = toWord v := by
    apply Fin.ext
    have hw := (m.storage s).isLt
    simp only [Field.saveWord, Field.save, Field.base, Field.modulus, f32, Nat.pow_zero,
      Nat.mod_one, Nat.div_one, Nat.one_mul, Nat.zero_add, pow256, toWord_val hv]
    rw [Nat.div_eq_of_lt hw]; simp
  simp only [Phys.withSlots, patchScalarSlot, Phys.slots, hs]

/-- Struct members of full words start a slot each. -/
theorem memberStart_words : ∀ (ds : List (Name × Ty)) (c i : Nat), c % 32 = 0 → i < ds.length →
    Layout.memberStart (ds.map fun _ => .scalar 32) c i = c + 32 * i
  | [], _, _, _, h => absurd h (by simp)
  | _ :: _, c, 0, hc, _ => by simp [Layout.memberStart, packedStart, hc]
  | _ :: ds, c, i + 1, hc, h => by
    simp only [List.map_cons, Layout.memberStart, packedStart, hc, Nat.zero_add,
      Nat.le_refl, if_true]
    rw [memberStart_words ds (c + 32) i (by omega) (by simp at h; omega)]
    omega

/-- The end of a struct of full words. -/
theorem memberEnd_words : ∀ (ds : List (Name × Ty)) (c : Nat), c % 32 = 0 →
    Layout.memberEnd (ds.map fun _ => .scalar 32) c = c + 32 * ds.length
  | [], _, _ => by simp [Layout.memberEnd]
  | _ :: ds, c, hc => by
    simp only [List.map_cons, Layout.memberEnd, packedStart, hc, Nat.zero_add,
      Nat.le_refl, if_true, List.length_cons]
    rw [memberEnd_words ds (c + 32) (by omega)]
    omega

/-- A struct of full words takes one slot per member. -/
theorem slots_words (ds : List (Name × Ty)) :
    Layout.slots (.struct (ds.map fun _ => .scalar 32)) = ds.length := by
  simp only [Layout.slots]
  rw [memberEnd_words ds 0 (by decide)]
  omega

include hg in
/-- Member `i` of a struct of full words at slot `base` is slot `base + i`. -/
theorem field32 (ds : List (Name × Ty)) (base i : Nat) (hi : i < ds.length) :
    V.geometry.field P (ds.map fun _ => .scalar 32) ⟨.storage, base, 0⟩ i =
      ⟨.storage, (toWord (base + i)).val, 0⟩ := by
  have h := (hg.field P .storage (ds.map fun _ => .scalar 32) base i (by simpa using hi)).1 trivial
  rw [h, memberStart_words ds 0 i (by decide) hi]
  have e1 : (0 + 32 * i) / 32 = i := by omega
  have e2 : (0 + 32 * i) % 32 = 0 := by omega
  rw [e1, e2]

end Solidity.WordLevel

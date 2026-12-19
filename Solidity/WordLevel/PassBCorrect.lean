import Solidity.WordLevel.PassB
import Solidity.WordLevel.Words

/-!
# Word-level pilot: Pass B simulates

On full-word storage programs (`WStmt.Words`) and a view with the existing
placements, the EVM code of a word statement runs to a machine that the
statement's result represents: the view's machine is `physOf` of the
EVM's, each word local `x` is the memory cell `x`, and the stack is as it
was.
-/

namespace Solidity.WordLevel

open Solidity.Goals.Shrink
open Solidity.Yul.Views

/-- A word as an EVM stack word. -/
def ew (n : Nat) : Evm.Word := .val ⟨n % Evm.W, Nat.mod_lt _ Evm.W_pos⟩

/-- **Pass B's relation**: the view's machine is the EVM's storage read by
`physOf`, every local is its memory cell. -/
structure SimB (ws : WState) (e : Evm.Machine) : Prop where
  phys : ws.phys = physOf e
  locals : ∀ x, e.mem x = ew (ws.locals x)
  bound : ∀ x, ws.locals x < 2 ^ 256

theorem physOf_write (m : Evm.Machine) (k : Nat) (hk : k < 2 ^ 256) (v : Nat) (hv : v < 2 ^ 256) :
    physOf { m with store := Evm.WordStore.write m.store (.root k) v } =
      (physOf m).withStorage (saveSlot (physOf m).storage (toWord k) (toWord v)) := by
  simp only [physOf, Phys.withStorage, Phys.mk.injEq, and_true]
  funext w
  apply Fin.ext
  by_cases h : w = toWord k
  · subst h
    simp only [saveSlot, if_true, Evm.WordStore.write, Evm.upd, toWord_val hk, toWord_val hv]
    simp only [Evm.W]
    exact Nat.mod_eq_of_lt hv
  · have h' : Evm.Slot.root w.val ≠ Evm.Slot.root k := fun e => by
      cases e; exact h (toWord_self w).symm
    simp only [saveSlot, if_neg h, Evm.WordStore.write, Evm.upd, if_neg h']

variable {V : LayoutView} (hg : V.Geometric) (P : Params)

include hg in
/-- An expression's code pushes its word. -/
theorem WExpr.toEvm_run {e : WExpr} (he : e.Words) {ws : WState} {m : Evm.Machine}
    (hs : SimB ws m) :
    ∃ v, e.eval V.geometry P ws = some v ∧ v < 2 ^ 256 ∧
      ∀ c, Evm.exec (e.toEvm ++ c) 0 m = Evm.exec c 0 { m with stack := ew v :: m.stack } := by
  cases e with
  | lit n => exact ⟨n, rfl, he, fun c => rfl⟩
  | var x =>
    refine ⟨ws.locals x, rfl, hs.bound x, fun c => ?_⟩
    show Evm.exec c 0 { m with stack := m.mem x :: m.stack } = _
    rw [hs.locals x]
  | load w l =>
    obtain ⟨rfl, hr, ho, hw⟩ := he
    obtain ⟨r, k, o⟩ := l
    simp only at hr ho hw; subst hr; subst ho
    have hl : (⟨.storage, k, 0⟩ : Goals.Shrink.Loc) = ⟨.storage, (toWord k).val, 0⟩ := by rw [toWord_val hw]
    refine ⟨((physOf m).storage (toWord k)).val, ?_, ((physOf m).storage (toWord k)).isLt, fun c => ?_⟩
    · simp only [WExpr.eval]; rw [hl, read32 hg P, hs.phys]
    · show Evm.exec c 0 { m with stack := .val (m.store.cells (.root k)) :: m.stack } = _
      congr 3
      simp only [ew, physOf, toWord_val hw]
      congr 1; apply Fin.ext
      exact (Nat.mod_eq_of_lt (m.store.cells (.root k)).isLt).symm

include hg in
/-- **Pass B's statements**: a full-word storage statement and its code
run in step, and keep `SimB`. -/
theorem WStmt.toEvm_run : ∀ (s : WStmt), s.Words → ∀ (ws : WState) (m : Evm.Machine), SimB ws m →
    ∃ ws' m', s.run V.geometry P ws = some ws' ∧
      (∀ c, Evm.exec (s.toEvm ++ c) 0 m = Evm.exec c 0 m') ∧ SimB ws' m' ∧ m'.stack = m.stack
  | .skip, _, ws, m, hs => ⟨ws, m, rfl, fun _ => rfl, hs, rfl⟩
  | .seq a b, ⟨ha, hb⟩, ws, m, hs => by
    obtain ⟨w₁, m₁, r₁, c₁, s₁, k₁⟩ := WStmt.toEvm_run a ha ws m hs
    obtain ⟨w₂, m₂, r₂, c₂, s₂, k₂⟩ := WStmt.toEvm_run b hb w₁ m₁ s₁
    refine ⟨w₂, m₂, ?_, fun c => ?_, s₂, k₂.trans k₁⟩
    · simp only [WStmt.run, r₁, Option.bind_some, r₂]
    · simp only [WStmt.toEvm, List.append_assoc, c₁, c₂]
  | .set x e, he, ws, m, hs => by
    obtain ⟨v, ev, hv, ce⟩ := WExpr.toEvm_run hg P he hs
    refine ⟨{ ws with locals := fun y => if y = x then v else ws.locals y },
      { m with mem := Evm.upd m.mem x (ew v) }, ?_, fun c => ?_, ⟨hs.phys, fun y => ?_, fun y => ?_⟩, rfl⟩
    · simp only [WStmt.run, ev, Option.map_some]
    · simp only [WStmt.toEvm, List.append_assoc, List.cons_append, List.nil_append, ce]; rfl
    · by_cases h : y = x
      · subst h; simp [Evm.upd]
      · simp only [Evm.upd, if_neg h]; exact hs.locals y
    · by_cases h : y = x
      · simp only [if_pos h]; exact hv
      · simp only [if_neg h]; exact hs.bound y
  | .store w l e, ⟨hw32, hr, ho, hw, he⟩, ws, m, hs => by
    subst hw32
    obtain ⟨v, ev, hv, ce⟩ := WExpr.toEvm_run hg P he hs
    obtain ⟨r, k, o⟩ := l
    simp only at hr ho hw; subst hr; subst ho
    have hl : (⟨.storage, k, 0⟩ : Goals.Shrink.Loc) = ⟨.storage, (toWord k).val, 0⟩ := by rw [toWord_val hw]
    refine ⟨{ ws with phys := ws.phys.withStorage (saveSlot ws.phys.storage (toWord k) (toWord v)) },
      { m with store := Evm.WordStore.write m.store (.root k) v }, ?_, fun c => ?_,
      ⟨?_, hs.locals, hs.bound⟩, rfl⟩
    · simp only [WStmt.run, ev]
      rw [hl]
      show (V.geometry.write P (.scalar 32) ⟨.storage, (toWord k).val, 0⟩ (.leaf v) ws.phys).bind _ = _
      rw [write32 hg P _ _ hv]; rfl
    · simp only [WStmt.toEvm, List.append_assoc, List.cons_append, List.nil_append, ce]
      show Evm.exec c 0 { m with store := Evm.WordStore.write m.store (.root k) (v % Evm.W) } = _
      rw [Nat.mod_eq_of_lt (show v < Evm.W from hv)]
    · simp only
      rw [physOf_write m k hw v hv, hs.phys]

end Solidity.WordLevel

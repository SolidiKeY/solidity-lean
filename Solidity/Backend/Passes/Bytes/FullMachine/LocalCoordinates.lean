import Solidity.Backend.Passes.Bytes.FullMachine.EnvironmentInput
import Solidity.Backend.Passes.ClosedValues

/-!
# Intrinsic local coordinates independent of the frame base

Use the existing level and update definitions, retaining symbolic machine words.
These are coordinate laws on selected local cells, not a physical heap rebase,
not a context-size bound and not a byte-entry or compiler-wide premise.
-/
namespace Solidity.Backend.Passes.Bytes.FullMachine.V2.LocalCoordinates

/-- The existing intrinsic local offset depends on its context position only. -/
theorem relative {Γ : Ctx} {t : LTy} (b : Nat) (i : Idx Γ t) :
    Evm.lvl b i - b = Evm.lvl 0 i := by
  simp only [Evm.lvl, Nat.zero_add, Nat.add_sub_cancel_left]

theorem reconstruct {Γ : Ctx} {t : LTy} (b : Nat) (i : Idx Γ t) :
    b + Evm.lvl 0 i = Evm.lvl b i := by
  simp only [Evm.lvl, Nat.zero_add]

/-- Reindex the existing memory; no machine evaluator is introduced. -/
def view (b : Nat) (memory : Nat → Evm.Word) : Nat → Evm.Word :=
  fun offset => memory (b + offset)

theorem read {Γ : Ctx} {t : LTy} (b : Nat) (memory : Nat → Evm.Word)
    (i : Idx Γ t) : view b memory (Evm.lvl 0 i) = memory (Evm.lvl b i) := by
  simp only [view, reconstruct]

/-- Existing logical updates commute with the local-coordinate view. -/
theorem update (b offset : Nat) (memory : Nat → Evm.Word) (value : Evm.Word) :
    view b (Evm.upd memory (b + offset) value) = Evm.upd (view b memory) offset value := by
  funext k
  simp only [view, Evm.upd, Nat.add_left_cancel_iff]

theorem update_local {Γ : Ctx} {t : LTy} (b : Nat) (memory : Nat → Evm.Word)
    (i : Idx Γ t) (value : Evm.Word) :
    view b (Evm.upd memory (Evm.lvl b i) value) =
      Evm.upd (view b memory) (Evm.lvl 0 i) value := by
  rw [← reconstruct b i]
  exact update b (Evm.lvl 0 i) memory value

/-- Context extension preserves each existing relative local coordinate. -/
theorem extension {Γ Δ : Ctx} {t : LTy} (h : Ext Γ Δ) (i : Idx Γ t) :
    Evm.lvl 0 (i.ext h) = Evm.lvl 0 i := Evm.lvl_ext 0 h i

/-- Distinct local positions stay distinct after removing an arbitrary base. -/
theorem positions {Γ : Ctx} {t u : LTy} (i : Idx Γ t) (j : Idx Γ u) :
    Evm.lvl 0 i = Evm.lvl 0 j ↔ i.toNat = j.toNat := Evm.lvl_eq_iff 0 i j

/-- Source primitive values retain the original intrinsic representation. -/
theorem value {C : Contract} {Γ : Ctx} {F : Evm.Frag Γ} {b L : Nat}
    {source : Solidity.State C Γ} {machine : Evm.Machine}
    (sim : Evm.Sim C L b F source machine) {p : PrimTy} (i : Idx Γ (.val p)) :
    Evm.ReprV p (source.env.get i) (view b machine.mem (Evm.lvl 0 i)) := by
  simpa only [read, Evm.Machine.memAt, Evm.cell] using sim.vals i

/-- The unchanged compiler Input determines the full primitive byte word.
This derives a value image, without asserting a physical address or footprint. -/
theorem input_word {C : Contract} {Γ Δ : Ctx} {F : Evm.Frag Γ}
    {P : Solidity.Prog C Γ Δ} {b L frame : Nat}
    (r : Evm.Compiler.Compilation b F P) {base : Nat → Fin Evm.W}
    {source : Solidity.State C Γ} {machine : Evm.Machine}
    (input : r.Input L frame base source machine) {p : PrimTy} (i : Idx Γ (.val p)) :
    ∃ word : Fin Evm.W, view b machine.mem (Evm.lvl 0 i) = .val word ∧
      Scalar.encodeValue p (source.env.get i) = BitVec.ofNat 256 word.val :=
  ClosedValues.represented_word (value (EnvironmentInput.input_sim r input) i)

#print axioms input_word
#print axioms relative
#print axioms reconstruct
#print axioms read
#print axioms update
#print axioms update_local
#print axioms extension
#print axioms positions
#print axioms value

end Solidity.Backend.Passes.Bytes.FullMachine.V2.LocalCoordinates

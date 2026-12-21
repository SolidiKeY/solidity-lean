import Solidity.Backend.CompilerTotal
import Solidity.Storage.Representation.Transport
import Solidity.Backend.Passes.Bytes.Stage
import Solidity.Yul.World.LoadV2Port
import Solidity.Backend.Passes.ClosedValues
import Solidity.Evm.MachineV3
import Solidity.Backend.MemoryOps.PhysicalByteJournal
import Solidity.Backend.Failure.Correct

/-!
# Checks of the physical-fit layout facts and their coverage boundary

A two-local context exercises fit, isolation, lifetime and the nonwrapping
address. The boundary check instantiates `compiler_total` at a compiled empty
program whose context violates `Fits`: compilation does not imply fit, so
`Fits` stays an explicit numeric condition and no accepted program is excluded.
-/
namespace Solidity.Examples.Backend.BytesFullMachine.PhysicalFit
open Backend.AbiWorld.PublicCompilerTotal
open Backend.Passes.Bytes.FullMachine.V2
open Backend.Passes.Bytes.FullMachine.V2.PhysicalFit

/-- Outer `uint` local and inner `bool` local. -/
abbrev two : Ctx := [.val .bool, .val .uint]

/-- The innermost local, at cell 1. -/
def inner : Idx two (.val .bool) := .here
/-- The outermost local, at cell 0. -/
def outer : Idx two (.val .uint) := .there .here

/-- The assigned byte coordinates of the two locals and one environment word. -/
theorem starts : (Owner.cell outer).start = 160 ∧ (Owner.cell inner).start = 192 ∧
    (Owner.environment .selfAddress : Owner two).start = 128 := ⟨rfl, rfl, rfl⟩

/-- The small context satisfies the fit condition. -/
theorem two_fits : Fits two := (by decide : 160 + 32 * 2 ≤ 2 ^ 256)

/-- Every owner of the small context has a nonwrapping machine address. -/
theorem addressed (owner : Owner two) :
    ∃ word : Backend.Scalar.Word, word.toNat = owner.start ∧
      ∀ j, j < 32 → (word + BitVec.ofNat 256 j).toNat = owner.start + j :=
  address owner ((fits_iff two).mpr two_fits owner)

/-- The two locals and the last environment word are pairwise disjoint. -/
theorem isolated :
    ((Owner.cell outer).start + 32 ≤ (Owner.cell inner).start ∨
      (Owner.cell inner).start + 32 ≤ (Owner.cell outer).start) ∧
    ((Owner.environment .selfAddress : Owner two).start + 32 ≤ (Owner.cell outer).start ∨
      (Owner.cell outer).start + 32 ≤ (Owner.environment .selfAddress : Owner two).start) :=
  ⟨apart (.cell outer) (.cell inner) (fun same => Nat.succ_ne_zero 0 same),
    apart (.environment .selfAddress) (.cell outer) (fun same => same)⟩

/-- Writing the inner local leaves the outer local's image in place. -/
theorem preserved (memory : Backend.Environment.Memory) (value : Nat) :
    Backend.Environment.readMemory
      (Backend.Environment.writeBytes memory 192 (Semantics.wordBytes value)) 160 32 =
      Backend.Environment.readMemory memory 160 32 :=
  write_preserves (.cell inner) (.cell outer) (fun same => Nat.succ_ne_zero 0 same.symm)
    memory value

/-- Declaring the inner local neither moves nor reuses the outer coordinate. -/
theorem lifetime (single : Idx [.val .uint] (.val .uint)) :
    (Owner.cell (single.ext (.push (t := .val .bool) .refl))).start =
        (Owner.cell single).start ∧
      ((Owner.cell single).start + 32 ≤ (Owner.cell inner).start ∨
        (Owner.cell inner).start + 32 ≤ (Owner.cell single).start) := by
  refine ⟨survives _ single, extended_apart (.push .refl) single inner ?_⟩
  cases single with
  | here => decide
  | there i => cases i

/-- A same-position pair is one owner, so `apart` rightly does not apply. -/
theorem same_owner : (Owner.cell outer).Same (.cell outer) := rfl

/-- Coverage boundary: a `ProgOk`, compiled, statically unrefused program whose
context violates `Fits`; its innermost local has no in-range byte coordinate. -/
theorem accepted_not_fit (C : Contract) :
    let Γ : Ctx := List.replicate (2 ^ 251) (.val .uint)
    ProgOk [] (Solidity.Prog.nil (C := C) (Γ := Γ)) ∧
    (∃ r : Evm.Compiler.Compilation 0 (Evm.Frag.init Γ) (Solidity.Prog.nil (C := C)),
      Evm.Compiler.compile 0 (Evm.Frag.init Γ) .nil = some r ∧
      Backend.Passes.WholeProgram.staticRefused r 1 0 = false) ∧
    ¬ Fits Γ ∧ ¬ ∀ owner : Owner Γ, owner.start + 32 ≤ 2 ^ 256 := by
  intro Γ
  have unfit : ¬ Fits Γ := by
    simp only [Γ, Fits, List.length_replicate]
    omega
  refine ⟨.nil, Backend.compiler_total C Γ Γ .nil .nil 0 1 0 (by decide), unfit, ?_⟩
  exact fun all => unfit ((fits_iff Γ).mp all)

#print axioms starts
#print axioms two_fits
#print axioms addressed
#print axioms isolated
#print axioms preserved
#print axioms lifetime
#print axioms same_owner
#print axioms accepted_not_fit

end Solidity.Examples.Backend.BytesFullMachine.PhysicalFit

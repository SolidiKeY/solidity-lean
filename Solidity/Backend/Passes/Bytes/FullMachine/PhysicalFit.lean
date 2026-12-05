import Solidity.Backend.Passes.Bytes.FullMachine.LocalFrameBase
import Solidity.Backend.Passes.Bytes.FullMachine.MemoryReads
import Solidity.Backend.Passes.Bytes.FullMachine.Accepted
import Solidity.Backend.Passes.Bytes.FullMachine.CheckFragment

/-!
# Physical fit, isolation, lifetime and reached coordinates of the byte layout

The existing byte-state layout assigns the five environment words to the
prefix `[0, 160)` (`EnvironmentEntry.address`) and local `i` to the word at
byte `160 + 32 * Evm.lvl 0 i` (`EntryRelocation`, `LocalFrame`). This module
names those owners and proves, additively and without a new premise on
compiler acceptance:

1. fit: environment words always fit; all owners fit exactly when
   `Γ = [] ∨ Fits Γ` (`fits_iff`), and a fitting owner has a 256-bit address
   whose 32 byte offsets do not wrap (`address`);
2. isolation: distinct owners occupy disjoint ranges (`apart`), and a word
   write to one leaves every other image unchanged (`write_preserves`);
3. lifetime: a local keeps its coordinate under context extension and no
   other local of the extended context takes it (`survives`, `fresh_apart`);
4. reached coordinates: a checked word store changes only bytes of its owner
   (`store_reaches`), a word read depends only on them (`read_reaches`),
   indexed loads of certified value code name assigned locals (`value_reads`,
   `object_value_reads`), and the v1 accepted scalar stage exits with every
   byte of memory unchanged (`accepted_untouched`).

Coverage boundary. `Fits Γ` is a numeric condition, not a consequence of
acceptance: accepted programs exist in contexts that violate it (see the
examples module). The failure scratch payload at byte 0 is disjoint from every
local (`scratch_cell`) but overlaps the environment prefix (`scratch_overlaps`);
only its terminal position separates them. There is no concrete `Producer`, so
no statement here is about an execution of produced bytes: statement-level
stores, dynamic `mloadAt` heap accesses and reserved frame cells beyond
`Γ.length` are not covered. Every fact is stated for the existing byte-state
representation (`EntryRelocation.memory`); none depends on BXA-REP1.

`Owner`, `Owner.start`, `Owner.Same` and `Fits` are an unfrozen draft interface.
-/
namespace Solidity.Backend.Passes.Bytes.FullMachine.V2.PhysicalFit
open Evm (lvl)
open Selection

/-- An owner of one 32-byte word in the existing byte-state layout. -/
inductive Owner (Γ : Ctx) : Type where
  | environment (key : EnvKey)
  | cell {t : LTy} (i : Idx Γ t)

/-- First byte of the owner's word: the existing coordinates, not a new layout. -/
def Owner.start {Γ : Ctx} : Owner Γ → Nat
  | .environment key => (EnvironmentEntry.address key).toNat
  | .cell i => 160 + 32 * lvl 0 i

/-- Two names of one owner: the same key, or the same local position. -/
def Owner.Same {Γ : Ctx} : Owner Γ → Owner Γ → Prop
  | .environment key, .environment other => key = other
  | .cell i, .cell j => i.toNat = j.toNat
  | _, _ => False

/-- The numeric condition under which every local word of `Γ` is addressable. -/
def Fits (Γ : Ctx) : Prop := 160 + 32 * Γ.length ≤ 2 ^ 256

/-! ## Fit and nonwrapping -/

theorem environment_fits {Γ : Ctx} (key : EnvKey) :
    (Owner.environment key : Owner Γ).start + 32 ≤ 2 ^ 256 :=
  Nat.le_trans (EnvironmentEntry.address_end key) (by decide)

theorem cell_fits {Γ : Ctx} (fits : Fits Γ) {t : LTy} (i : Idx Γ t) :
    (Owner.cell i).start + 32 ≤ 2 ^ 256 := by
  have inside := Evm.lvl_lt 0 i
  simp only [Owner.start, Fits] at *
  omega

/-- Exact boundary: all assigned words fit iff the context is empty or `Fits`. -/
theorem fits_iff (Γ : Ctx) :
    (∀ owner : Owner Γ, owner.start + 32 ≤ 2 ^ 256) ↔ Γ = [] ∨ Fits Γ := by
  constructor
  · intro all
    cases Γ with
    | nil => exact Or.inl rfl
    | cons t Γ =>
      have last := all (.cell (Idx.here : Idx (t :: Γ) t))
      simp only [Owner.start, Evm.lvl_here] at last
      refine Or.inr ?_
      simp only [Fits, List.length_cons]
      omega
  · rintro (rfl | fits) owner
    · cases owner with
      | environment key => exact environment_fits key
      | cell i => cases i
    · cases owner with
      | environment key => exact environment_fits key
      | cell i => exact cell_fits fits i

/-- A fitting owner has a machine address; none of its 32 byte offsets wraps. -/
theorem address {Γ : Ctx} (owner : Owner Γ) (inside : owner.start + 32 ≤ 2 ^ 256) :
    ∃ word : Scalar.Word, word.toNat = owner.start ∧
      ∀ j, j < 32 → (word + BitVec.ofNat 256 j).toNat = owner.start + j := by
  have start : (BitVec.ofNat 256 owner.start).toNat = owner.start := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨BitVec.ofNat 256 owner.start, start, ?_⟩
  intro j small
  rw [BitVec.toNat_add, start, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := j) (by omega)]
  exact Nat.mod_eq_of_lt (by omega)

/-- Fit is inherited by every context the current one extends. -/
theorem fits_of_extension {Γ Δ : Ctx} (h : Ext Γ Δ) (fits : Fits Δ) : Fits Γ := by
  have length := h.length_eq
  simp only [Fits] at *
  omega

/-! ## Isolation -/

private theorem keys_apart (key other : EnvKey) (distinct : key ≠ other) :
    (EnvironmentEntry.address key).toNat + 32 ≤ (EnvironmentEntry.address other).toNat ∨
      (EnvironmentEntry.address other).toNat + 32 ≤ (EnvironmentEntry.address key).toNat := by
  cases key <;> cases other <;>
    first | exact absurd rfl distinct | exact Or.inl (by decide) | exact Or.inr (by decide)

/-- Distinct owners occupy disjoint byte ranges. -/
theorem apart {Γ : Ctx} (owner other : Owner Γ) (distinct : ¬ owner.Same other) :
    owner.start + 32 ≤ other.start ∨ other.start + 32 ≤ owner.start := by
  cases owner with
  | environment key =>
    cases other with
    | environment selected => exact keys_apart key selected distinct
    | cell j =>
      have prefixed := EnvironmentEntry.address_end key
      simp only [Owner.start]
      omega
  | cell i =>
    cases other with
    | environment selected =>
      have prefixed := EnvironmentEntry.address_end selected
      simp only [Owner.start]
      omega
    | cell j =>
      have different : lvl 0 i ≠ lvl 0 j := fun equal =>
        distinct ((LocalCoordinates.positions i j).mp equal)
      simp only [Owner.start]
      omega

/-- A word write at one owner preserves the 32-byte image of every other owner. -/
theorem write_preserves {Γ : Ctx} (owner other : Owner Γ) (distinct : ¬ owner.Same other)
    (memory : Environment.Memory) (value : Nat) :
    Environment.readMemory
      (Environment.writeBytes memory owner.start (Semantics.wordBytes value)) other.start 32 =
      Environment.readMemory memory other.start 32 := by
  apply MemoryOps.Physical.readMemory_write_frame
  rw [Environment.wordBytes_length]
  exact (apart owner other distinct).symm

/-- The failure scratch payload at byte 0 ends below every local word. -/
theorem scratch_cell {Γ : Ctx} (assertion : Bool) {t : LTy} (i : Idx Γ t) :
    0 + (CheckFragment.input assertion).bytes.length ≤ (Owner.cell i).start := by
  have short : (CheckFragment.input assertion).bytes.length ≤ 36 := by
    rw [CheckFragment.input_length]
    cases assertion <;> decide
  simp only [Owner.start]
  omega

/-- Boundary: the panic payload is not spatially disjoint from the environment. -/
theorem scratch_overlaps {Γ : Ctx} :
    (Owner.environment .msgValue : Owner Γ).start <
      0 + (CheckFragment.input true).bytes.length := by
  rw [CheckFragment.input_length]
  exact (by decide : (EnvironmentEntry.address .msgValue).toNat < 0 + 36)

/-! ## Lifetime -/

/-- A live local keeps its coordinate in every extension of its context. -/
theorem survives {Γ Δ : Ctx} (h : Ext Γ Δ) {t : LTy} (i : Idx Γ t) :
    (Owner.cell (i.ext h)).start = (Owner.cell i).start := by
  simp only [Owner.start, LocalCoordinates.extension]

/-- No other local of the extended context reuses a surviving coordinate. -/
theorem fresh_apart {Γ Δ : Ctx} (h : Ext Γ Δ) {t u : LTy} (i : Idx Γ t) (j : Idx Δ u)
    (fresh : j.toNat ≠ (i.ext h).toNat) :
    (Owner.cell i).start + 32 ≤ (Owner.cell j).start ∨
      (Owner.cell j).start + 32 ≤ (Owner.cell i).start := by
  rw [← survives h i]
  exact apart (.cell (i.ext h)) (.cell j) (fun same => fresh same.symm)

/-! ## Reached coordinates -/

/-- A word write at an owner changes only bytes of that owner. -/
theorem write_reaches {Γ : Ctx} (owner : Owner Γ) (memory : Environment.Memory)
    (value byte : Nat)
    (changed : Environment.writeBytes memory owner.start (Semantics.wordBytes value) byte ≠
      memory byte) : owner.start ≤ byte ∧ byte < owner.start + 32 := by
  refine Classical.byContradiction fun outside => changed ?_
  apply Environment.writeBytes_frame
  rw [Environment.wordBytes_length]
  omega

/-- A word read at an owner depends only on bytes of that owner. -/
theorem read_reaches {Γ : Ctx} (owner : Owner Γ) (memory other : Environment.Memory)
    (agree : ∀ byte, owner.start ≤ byte → byte < owner.start + 32 →
      memory byte = other byte) :
    Environment.readMemory memory owner.start 32 =
      Environment.readMemory other owner.start 32 :=
  MemoryOps.Physical.readMemory_congr _ _ _ _ fun _ small =>
    agree _ (Nat.le_add_right _ _) (Nat.add_lt_add_left small _)

/-- The actual checked store at an owner's address reaches only that owner. -/
theorem store_reaches {Γ : Ctx} (owner : Owner Γ) (before after : List UInt8) (s : State)
    (destination value : Scalar.Word) (tail : Scalar.Stack)
    (coordinate : destination.toNat = owner.start) (capacity : tail.length + 2 ≤ 1024) :
    ∃ final : State,
      checkedAdvance 2 (before ++ (encode (WordWrite.code destination) ++ after))
        (s.withControl ⟨before.length, value :: tail⟩) = some (final, none) ∧
      ∀ byte, final.data.memory byte ≠ s.data.memory byte →
        owner.start ≤ byte ∧ byte < owner.start + 32 := by
  refine ⟨_, WordWrite.placed before after s destination value tail capacity, ?_⟩
  intro byte changed
  simp only [WordWrite.result, coordinate] at changed
  exact write_reaches owner s.data.memory value.toNat byte changed

/-- Every indexed load of certified memory-value code is an assigned local,
and its relocated byte coordinate is that owner's start. -/
theorem value_reads {C : Contract} {Γ : Ctx} {b : Nat} {F : Evm.Frag Γ} {p : PrimTy}
    {e : Val C Γ p} {code : List Evm.Instr} (cert : Evm.Memory.ValFrag b F e code)
    {cell : Nat} (load : Evm.Instr.mload cell ∈ code) :
    ∃ (t : LTy) (i : Idx Γ t), cell = lvl b i ∧
      160 + 32 * (cell - b) = (Owner.cell i).start := by
  obtain ⟨t, i, rfl⟩ := MemoryReads.value_cell cert load
  exact ⟨t, i, rfl, by simp only [Owner.start, LocalCoordinates.relative]⟩

theorem object_value_reads {C : Contract} {Γ : Ctx} {b : Nat} {F : Evm.Frag Γ}
    {p : PrimTy} {e : Val C Γ p} {code : List Evm.Instr}
    (cert : Evm.Memory.Objects.ValFrag b F e code)
    {cell : Nat} (load : Evm.Instr.mload cell ∈ code) :
    ∃ (t : LTy) (i : Idx Γ t), cell = lvl b i ∧
      160 + 32 * (cell - b) = (Owner.cell i).start := by
  obtain ⟨t, i, rfl⟩ := MemoryReads.object_value_cell cert load
  exact ⟨t, i, rfl, by simp only [Owner.start, LocalCoordinates.relative]⟩

/-- The v1 accepted scalar stage reaches no memory coordinate: from any v2
state its checked run exits successfully with every byte unchanged. -/
theorem accepted_untouched {ir : List Evm.Instr} {n : Nat}
    (accepted : Bytes.Accepted ir n) (s : State) (input : Scalar.Stack)
    (height : input.length = n) (m : Evm.Machine) (stack : m.stack = irStack input) :
    ∃ (count : Nat) (final : State),
      checkedAdvance (count + 1) accepted.bytes (s.withControl ⟨0, input⟩) =
        some (final, some (.completed (.success []))) ∧
      final.data.memory = s.data.memory := by
  obtain ⟨output, actual⟩ := accepted.never_faults input height m stack
  obtain ⟨count, run⟩ := accepted_checked_forward accepted s input output height m stack actual
  exact ⟨count, _, run, rfl⟩

#print axioms environment_fits
#print axioms cell_fits
#print axioms fits_iff
#print axioms address
#print axioms fits_of_extension
#print axioms apart
#print axioms write_preserves
#print axioms scratch_cell
#print axioms scratch_overlaps
#print axioms survives
#print axioms fresh_apart
#print axioms write_reaches
#print axioms read_reaches
#print axioms store_reaches
#print axioms value_reads
#print axioms object_value_reads
#print axioms accepted_untouched

end Solidity.Backend.Passes.Bytes.FullMachine.V2.PhysicalFit

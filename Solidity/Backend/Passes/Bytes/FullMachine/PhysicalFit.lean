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

1. fit: all owners fit exactly when `Fits Γ` (`fits_iff`), and a fitting owner
   has a 256-bit address whose 32 byte offsets do not wrap (`address`);
2. isolation: distinct owners occupy disjoint ranges (`apart`), a word write to
   one leaves every other image unchanged (`write_preserves`), and a write at
   any local keeps all five environment images of the relocated entry
   (`cell_write_environment`);
3. lifetime: a local keeps its coordinate under context extension and no
   other position of the extended context takes it (`survives`, `extended_apart`);
4. reached coordinates: a checked word store changes only bytes of its owner
   (`store_reaches`), a checked word load depends only on them (`load_reaches`),
   indexed loads of certified value code name assigned locals (`value_reads`,
   `object_value_reads`), and the v1 accepted scalar stage exits with memory
   unchanged (`accepted_memory_unchanged`).

`environment_image` and `cell_recover` tie the owners to the existing relocated
entry `EntryRelocation.memory`; the remaining facts hold for any byte memory.

Coverage boundary.
- `Fits Γ` is a numeric condition, not a consequence of compilation: compiled,
  statically unrefused programs exist in contexts that violate it (examples
  module). Byte memory is `Nat`-indexed, so an unfit word would lie beyond
  `2 ^ 256` rather than wrap; fit is what gives it a machine address.
- The failure scratch payload at byte 0 is disjoint from every local
  (`scratch_cell`) but overlaps the environment prefix (`scratch_overlaps`).
  That it is written only by terminal emission is not proved here.
- Lifetime is positional stability under `Ext` only: scope exit, redeclaration
  and execution-level liveness are not covered.
- There is no concrete `Producer`, so nothing here is about an execution of
  produced bytes. `store_reaches` and `load_reaches` concern the existing
  `WordWrite.code`/`WordRead.code` fragments at an owner's address; the read
  provenance is syntactic and limited to `ValFrag` value code. Statement-level
  loads and stores, dynamic `mloadAt` heap accesses and reserved frame cells
  beyond `Γ.length` are not covered.
- v1 `Bytes.Accepted` code is scalar and names no local; for it only the
  endpoint fact that memory is unchanged is proved, not a per-step trace.
- No fact depends on BXA-REP1: all are stated for the existing byte state.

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

/-- Environment words lie in the 160-byte prefix, in every context. -/
theorem environment_fits {Γ : Ctx} (key : EnvKey) :
    (Owner.environment key : Owner Γ).start + 32 ≤ 2 ^ 256 :=
  Nat.le_trans (EnvironmentEntry.address_end key) (by decide)

/-- Under `Fits`, every local word ends inside the 256-bit address space. -/
theorem cell_fits {Γ : Ctx} (fits : Fits Γ) {t : LTy} (i : Idx Γ t) :
    (Owner.cell i).start + 32 ≤ 2 ^ 256 := by
  have inside := Evm.lvl_lt 0 i
  simp only [Owner.start, Fits] at *
  omega

/-- Exact boundary: all assigned words fit iff `Fits Γ`. -/
theorem fits_iff (Γ : Ctx) :
    (∀ owner : Owner Γ, owner.start + 32 ≤ 2 ^ 256) ↔ Fits Γ := by
  constructor
  · intro all
    cases Γ with
    | nil => exact (by decide : 160 + 32 * 0 ≤ 2 ^ 256)
    | cons t Γ =>
      have last := all (.cell (Idx.here : Idx (t :: Γ) t))
      simp only [Owner.start, Evm.lvl_here] at last
      simp only [Fits, List.length_cons]
      omega
  · intro fits owner
    cases owner with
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

/-- The relocated entry holds each environment value at its owner's start. -/
theorem environment_image {C : Contract} {Γ : Ctx} (source : Solidity.State C Γ)
    (bytes : Environment.Memory) (key : EnvKey) :
    Environment.readMemory (EntryRelocation.memory source bytes)
      (Owner.environment key : Owner Γ).start 32 =
      Semantics.wordBytes (Scalar.encodeValue .uint (source.envVal key)).toNat :=
  EntryRelocation.image source bytes key

/-- A local owner's word in the relocated entry is the pre-entry word of its cell. -/
theorem cell_recover {C : Contract} {Γ : Ctx} (source : Solidity.State C Γ)
    (bytes : Environment.Memory) {t : LTy} (i : Idx Γ t) :
    Environment.readMemory (EntryRelocation.memory source bytes) (Owner.cell i).start 32 =
      Environment.readMemory bytes (32 * lvl 0 i) 32 :=
  EntryRelocation.read_recover source bytes (32 * lvl 0 i) 32

/-- Any payload written at a local owner keeps all five environment images. -/
theorem cell_write_environment {C : Contract} {Γ : Ctx} (source : Solidity.State C Γ)
    (bytes : Environment.Memory) {t : LTy} (i : Idx Γ t) (payload : List UInt8)
    (key : EnvKey) :
    Environment.readMemory
      (Environment.writeBytes (EntryRelocation.memory source bytes) (Owner.cell i).start
        payload) (Owner.environment key : Owner Γ).start 32 =
      Semantics.wordBytes (Scalar.encodeValue .uint (source.envVal key)).toNat :=
  EnvironmentIsolation.write_image source bytes _ payload (Nat.le_add_right 160 _) key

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

/-- No other position of the extended context holds a surviving coordinate. -/
theorem extended_apart {Γ Δ : Ctx} (h : Ext Γ Δ) {t u : LTy} (i : Idx Γ t) (j : Idx Δ u)
    (other : j.toNat ≠ (i.ext h).toNat) :
    (Owner.cell i).start + 32 ≤ (Owner.cell j).start ∨
      (Owner.cell j).start + 32 ≤ (Owner.cell i).start := by
  rw [← survives h i]
  exact apart (.cell (i.ext h)) (.cell j) (fun same => other same.symm)

/-! ## Reached coordinates -/

/-- A word write at an owner changes only bytes of that owner. -/
theorem write_reaches {Γ : Ctx} (owner : Owner Γ) (memory : Environment.Memory)
    (value byte : Nat)
    (changed : Environment.writeBytes memory owner.start (Semantics.wordBytes value) byte ≠
      memory byte) : owner.start ≤ byte ∧ byte < owner.start + 32 := by
  refine Decidable.byContradiction fun outside => changed ?_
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

/-- The actual checked load at an owner's address depends only on that owner:
any memory agreeing on its 32 bytes yields the same pushed word. -/
theorem load_reaches {Γ : Ctx} (owner : Owner Γ) (before after : List UInt8) (s : State)
    (other : Environment.Memory) (selected value : Scalar.Word) (tail : Scalar.Stack)
    (coordinate : selected.toNat = owner.start)
    (image : Environment.readMemory s.data.memory selected.toNat 32 =
      Semantics.wordBytes value.toNat)
    (agree : ∀ byte, owner.start ≤ byte → byte < owner.start + 32 →
      other byte = s.data.memory byte) (capacity : tail.length + 1 ≤ 1024) :
    let changed : State := { s with data := ⟨s.data.stack, other⟩ }
    checkedAdvance 2 (before ++ (encode (WordRead.code selected) ++ after))
      (changed.withControl ⟨before.length, tail⟩) =
      some (changed.withControl ⟨before.length + 34, value :: tail⟩, none) := by
  intro changed
  refine WordRead.placed before after changed selected value tail ?_ capacity
  rw [← image, coordinate]
  exact read_reaches owner other s.data.memory agree

/-- Every indexed load of certified memory-value code is an assigned local,
and its relocated byte coordinate is that owner's start. -/
theorem value_reads {C : Contract} {Γ : Ctx} {b : Nat} {F : Evm.Frag Γ} {p : PrimTy}
    {e : Val C Γ p} {code : List Evm.Instr} (cert : Evm.Memory.ValFrag b F e code)
    {cell : Nat} (load : Evm.Instr.mload cell ∈ code) :
    ∃ (t : LTy) (i : Idx Γ t), cell = lvl b i ∧
      160 + 32 * (cell - b) = (Owner.cell i).start := by
  obtain ⟨t, i, rfl⟩ := MemoryReads.value_cell cert load
  exact ⟨t, i, rfl, by simp only [Owner.start, LocalCoordinates.relative]⟩

/-- The same provenance for the object compiler's value certificates. -/
theorem object_value_reads {C : Contract} {Γ : Ctx} {b : Nat} {F : Evm.Frag Γ}
    {p : PrimTy} {e : Val C Γ p} {code : List Evm.Instr}
    (cert : Evm.Memory.Objects.ValFrag b F e code)
    {cell : Nat} (load : Evm.Instr.mload cell ∈ code) :
    ∃ (t : LTy) (i : Idx Γ t), cell = lvl b i ∧
      160 + 32 * (cell - b) = (Owner.cell i).start := by
  obtain ⟨t, i, rfl⟩ := MemoryReads.object_value_cell cert load
  exact ⟨t, i, rfl, by simp only [Owner.start, LocalCoordinates.relative]⟩

/-- Endpoint fact for the v1 accepted scalar stage, whose code names no local:
from any v2 state its checked run exits successfully with memory unchanged. -/
theorem accepted_memory_unchanged {ir : List Evm.Instr} {n : Nat}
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
#print axioms extended_apart
#print axioms environment_image
#print axioms cell_recover
#print axioms cell_write_environment
#print axioms load_reaches
#print axioms write_reaches
#print axioms read_reaches
#print axioms store_reaches
#print axioms value_reads
#print axioms object_value_reads
#print axioms accepted_memory_unchanged

end Solidity.Backend.Passes.Bytes.FullMachine.V2.PhysicalFit

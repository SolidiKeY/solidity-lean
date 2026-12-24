import Solidity.Backend.Creation.Constructor
import Solidity.Backend.Creation.LinkLayout
import Solidity.Backend.Creation.Immutables
import Solidity.Backend.Creation.Provenance

/-!
# Mutation kills: creation code, linking and immutables

Each theorem is a law of a definition of `Backend/Creation/` that one small change of the
definition breaks, where the modules using the definition still checked or failed only in
a proof script.  The docstrings name the change.
-/

namespace Solidity.MutationKillsBackendCreation

open Solidity.Backend Solidity.Backend.Creation

/-- Every library reference of an assembled artifact names 20 bytes inside its runtime,
counted from the artifact's own link base.  Mutant: `fromAssembly` records base `0`. -/
theorem fromAssembly_refs_in_runtime [DecidableEq L] {base : Nat}
    {link : Lib → Option (Vector UInt8 20)} {items : List (Item L Lib)} {out : Assembled Lib}
    (h : assemble base link items = some out) (args : List UInt8)
    (fits : (encode out.code).length < 256 ^ 32) :
    ∀ r ∈ (fromAssembly base out args fits).runtimeLinks,
      (fromAssembly base out args fits).linkBase ≤ r.1 ∧
        r.1 + 20 ≤ (fromAssembly base out args fits).linkBase +
          (fromAssembly base out args fits).runtime.length :=
  (assembler_regions h).1

/-- An assembly with an unlinked library is not deployable.
Mutant: `fromAssembly` drops the link references. -/
theorem fromAssembly_unlinked_refused (base : Nat) (out : Assembled Lib) (args : List UInt8)
    (fits : (encode out.code).length < 256 ^ 32) (h : out.linkRefs ≠ []) :
    deployable (fromAssembly base out args fits) = none :=
  unresolved_refused _ h

/-- A linked artifact is closed: no reference is left, and its origin is zero.
Mutant: `linkedArtifact` keeps the link base of the unlinked artifact. -/
theorem linkedArtifact_closed (a : Artifact Lib) (table : LinkTable a)
    (addresses : Lib → Vector UInt8 20) :
    (linkedArtifact a table addresses).runtimeLinks = [] ∧
      (linkedArtifact a table addresses).linkBase = 0 := ⟨rfl, rfl⟩

/-- Resolving known libraries lists their addresses in the order of the sites.
Mutant: `resolve` appends each address after those of the later sites. -/
theorem resolve_known (sites : List (LinkSite total Lib)) (addresses : Lib → Vector UInt8 20) :
    resolve sites (fun l => some (addresses l)) = some (sites.map fun s => addresses s.library) := by
  induction sites with
  | nil => rfl
  | cons s rest ih => simp only [resolve, ih]; rfl

/-- An accepted immutable table holds exactly the patches that were checked.
Mutant: `checkImmutableTable` returns the empty table. -/
theorem checkImmutableTable_patches {patches : List (ImmutablePatch total Key)}
    {table : ImmutableTable total Key} (h : checkImmutableTable patches = some table) :
    table.patches = patches := by
  unfold checkImmutableTable at h
  split at h <;> cases h
  rfl

/-- An accepted immutable patch writes the given value, for the given key, at the given
offset.  Mutants: `immutablePatch?` writes at offset `0`; it writes the zero word. -/
theorem immutablePatch?_exact {key : Key} {offset : Nat} {value : Vector UInt8 32}
    {p : ImmutablePatch total Key} (h : immutablePatch? total key offset value = some p) :
    p.key = key ∧ p.location.offset = offset ∧ p.value = value := by
  unfold immutablePatch? at h
  split at h <;> cases h
  exact ⟨rfl, rfl, rfl⟩

/-- An artifact with its libraries linked and its immutables written is deployable.
Mutant: `combinedArtifact` keeps the resolved references. -/
theorem combinedArtifact_deployable (a : Artifact Lib) (links : LinkTable a)
    (table : ImmutableTable a.runtime.length Key) (addresses : Lib → Vector UInt8 20)
    (h : compatible table links.sites = true) :
    deployable (combinedArtifact a links table addresses h) =
      some (combinedArtifact a links table addresses h).payload := rfl

/-- Writing the immutables first leaves the library sites to be linked where they were.
Mutants: `patchedArtifact` drops the references; it resets the link base to `0`. -/
theorem patchedArtifact_origin (a : Artifact Lib) (links : LinkTable a)
    (table : ImmutableTable a.runtime.length Key) :
    (patchedArtifact a table).runtimeLinks =
      links.sites.map fun s => ((patchedArtifact a table).linkBase + s.location.offset, s.library) :=
  links.origin

/-- A memory write makes memory reach the end of the written range and never shrinks it.
Mutant: `writeBytes` grows memory by one byte less. -/
theorem writeBytes_length (memory bytes : List UInt8) (offset : Nat) :
    (writeBytes memory offset bytes).length = max memory.length (offset + bytes.length) := by
  simp only [writeBytes, patchAt, List.length_append, List.length_take, List.length_drop,
    List.length_replicate]
  omega

/-- The creation slice gives no meaning to an instruction other than PUSH, CODECOPY, RETURN
and REVERT.  Mutant: `effect` skips an unsupported instruction. -/
theorem effect_unsupported (code : List UInt8) (o : Op) (stack : List StackWord)
    (memory : List UInt8) (hc : o ≠ .CODECOPY) (hr : o ≠ .RETURN) (hv : o ≠ .REVERT) :
    effect code (.op o) stack memory = none := by
  unfold effect
  split <;> simp_all

/-- Running off the end of the code has no outcome, so no constructor succeeds that way.
Mutant: `run` returns empty code when no instruction can be fetched. -/
theorem no_exec_past_end (code : List UInt8) (stack : List StackWord) (memory : List UInt8)
    (result : Outcome) : ¬ Exec code [] stack memory result := by
  rintro ⟨_ | _, h⟩ <;> cases h

/-- The source range of a generated range lies in the source file: it has all its bytes.
Mutant: `Provenance.sourceRange` may end one byte past the file. -/
theorem sourceRange_length (p : Provenance a) :
    ((p.source.bytes.drop p.sourceRange.offset).take p.sourceWidth).length = p.sourceWidth := by
  have h : p.sourceRange.offset + p.sourceWidth ≤ p.source.bytes.length := p.sourceRange.bounds
  rw [List.length_take, List.length_drop]
  omega

end Solidity.MutationKillsBackendCreation

/-- info: 'Solidity.MutationKillsBackendCreation.fromAssembly_refs_in_runtime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.MutationKillsBackendCreation.fromAssembly_refs_in_runtime
/-- info: 'Solidity.MutationKillsBackendCreation.fromAssembly_unlinked_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.MutationKillsBackendCreation.fromAssembly_unlinked_refused
/-- info: 'Solidity.MutationKillsBackendCreation.linkedArtifact_closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Solidity.MutationKillsBackendCreation.linkedArtifact_closed
/-- info: 'Solidity.MutationKillsBackendCreation.resolve_known' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms Solidity.MutationKillsBackendCreation.resolve_known
/-- info: 'Solidity.MutationKillsBackendCreation.checkImmutableTable_patches' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.MutationKillsBackendCreation.checkImmutableTable_patches
/-- info: 'Solidity.MutationKillsBackendCreation.immutablePatch?_exact' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.MutationKillsBackendCreation.immutablePatch?_exact
/-- info: 'Solidity.MutationKillsBackendCreation.combinedArtifact_deployable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.MutationKillsBackendCreation.combinedArtifact_deployable
/-- info: 'Solidity.MutationKillsBackendCreation.patchedArtifact_origin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Solidity.MutationKillsBackendCreation.patchedArtifact_origin
/-- info: 'Solidity.MutationKillsBackendCreation.writeBytes_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Solidity.MutationKillsBackendCreation.writeBytes_length
/-- info: 'Solidity.MutationKillsBackendCreation.effect_unsupported' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.MutationKillsBackendCreation.effect_unsupported
/-- info: 'Solidity.MutationKillsBackendCreation.no_exec_past_end' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Solidity.MutationKillsBackendCreation.no_exec_past_end
/-- info: 'Solidity.MutationKillsBackendCreation.sourceRange_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.MutationKillsBackendCreation.sourceRange_length

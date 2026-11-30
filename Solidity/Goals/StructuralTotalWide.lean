import Solidity.Goals.TotalWide
import Solidity.Backend.CompilerTotalWideStructuralCoreProgramSyntax
import Solidity.Backend.CompilerTotalWideStructuralReferenceArraySyntax
import Solidity.Backend.CompilerTotalWideStructuralLoopSyntax
import Solidity.Backend.CompilerTotalWideStructuralCopyConstructionSyntax
import Solidity.Backend.CompilerTotalWideStructuralMemoryCopySyntax
import Solidity.Backend.CompilerTotalWideStructuralCallsSyntax

/-! Structural accepted-language totality, separate from the frozen recognizer
preimage theorem. Each domain below is independent source syntax. H1658 retains
unconditional acceptance and exact conditional resource boundaries for both the
candidate and selected compilation, without requiring those boundaries as premises. -/
namespace Solidity.Goals.StructuralCoverage
open Backend.CompilerTotalWide.Structural

/-- All eleven source languages start with the fresh frame's alias knowledge. -/
def BranchDomain {C : Contract} {Γ Δ : Ctx} (family : AcceptedCoverage.Branch)
    (b : Nat) (P : Prog C Γ Δ) : Prop :=
  let K := AliasEnv.initial Γ
  match family with
  | .core => ∃ L e, CoreProgSyntax K P L e
  | .memory => ∃ L, FiniteMemoryProgSyntax b K P L
  | .referenceArrays => ∃ L, ReferenceArrayProgSyntax K P L
  | .objects => ∃ L, ObjectProgSyntax K P L
  | .construction => ∃ L, ConstructionProgSyntax b K P L
  | .memoryLoops => ∃ L, MemoryLoopProgSyntax b K P L
  | .memoryLoopScopes => ∃ L, MemoryLoopScopeProgSyntax b K P L
  | .memoryCalls => ∃ L, MemoryCallsProgSyntax b K P L
  | .memoryCopy => ∃ L, MemoryCopyProgSyntax b K P L
  | .fixedMemory => ∃ L, FixedMemoryProgSyntax K P L
  | .copyConstruction => ∃ L, CopyConstructionProgSyntax b K P L

/-- The union imposes no priority exclusion and no numeric execution-resource premise. -/
def Domain {C : Contract} {Γ Δ : Ctx} (b : Nat) (P : Prog C Γ Δ) : Prop :=
  ∃ family, BranchDomain family b P

/-- Bidirectional recognition plus candidate and public acceptance. The selected
result may belong to an earlier branch and has its own resource characterization. -/
def BranchTotal (family : AcceptedCoverage.Branch) : Prop :=
  ∀ (C : Contract) (Γ Δ : Ctx) (b : Nat) (P : Prog C Γ Δ),
    (BranchDomain family b P ↔ ∃ branchResult,
      AcceptedCoverage.candidate family b P = some branchResult) ∧
    (BranchDomain family b P → ∃ branchResult result,
      AcceptedCoverage.candidate family b P = some branchResult ∧
      Evm.Compiler.compile b (Evm.Frag.init Γ) P = some result ∧
      (∀ L frame, Backend.Passes.WholeProgram.staticRefused branchResult L frame = false ↔
        AcceptedCoverage.Fits branchResult L frame) ∧
      (∀ L frame, Backend.Passes.WholeProgram.staticRefused result L frame = false ↔
        AcceptedCoverage.Fits result L frame))

end Solidity.Goals.StructuralCoverage

namespace Solidity.Goals
open Solidity.Goal

/-- Exact structural language coverage of the frozen public compiler endpoint.
This is admission and static-refusal coverage, not a new source/world, byte-level
or external-EVM correctness claim. The original ProgOk fragment remains included. -/
@[goal Solidity.Backend.compiler_structural_total_wide "ac-accepted-coverage"]
def compilerStructuralTotalWide : Prop :=
  (∀ family, StructuralCoverage.BranchTotal family) ∧
  (∀ (C : Contract) (Γ Δ : Ctx) (b : Nat) (P : Prog C Γ Δ),
    StructuralCoverage.Domain b P ↔
      ∃ result, Evm.Compiler.compile b (Evm.Frag.init Γ) P = some result ∧
        ∀ L frame, Backend.Passes.WholeProgram.staticRefused result L frame = false ↔
          AcceptedCoverage.Fits result L frame) ∧
  (∀ (C : Contract) (Γ Δ : Ctx) (b : Nat) (P : Prog C Γ Δ),
    Backend.AbiWorld.PublicCompilerTotal.ProgOk [] P → StructuralCoverage.BranchDomain .core b P)

end Solidity.Goals

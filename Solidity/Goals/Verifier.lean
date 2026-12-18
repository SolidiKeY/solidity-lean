import Solidity.Goals.Taclets
import Solidity.Goals.IntrinsicStorage
import Solidity.Goals.IntrinsicSession
import Solidity.Calculus.Proves
import Solidity.Calculus.PremiseSound
import Solidity.Calculus.RuleShapes

/-! The verifier finish line (H9970, `vf0-verifier-statement`): storage and memory verification is done when calculus
soundness, the KeY taclet partition, rule-table claims for the taclets below, and both intrinsic-semantics goals hold.
Each is an `@[goal]`; `projectFinished` (`Goals/Finish.lean`) remains parked, not replaced. -/

namespace Solidity.Goals

open Solidity.Goal

/-- For every contract and rule set, what a derivation `H ⊢ φ` proves holds in every typed state (`Proves.sound`);
empty-context derivations prove valid formulas (`Proves.fmlValid`); every rule fired by the strategy is sound (`Stmt.sound`). -/
@[goal Solidity.Finish.calculus_sound "vf0-verifier-statement"]
def calculusSound : Prop :=
  (∀ (C : Contract) (R : RuleSet) {Γ₀ Γ : Ctx} {H : Hyps C Γ₀ Γ} {φ : Fml C Γ},
      Proves C R Γ₀ H φ → ∀ σ, holds σ (H.wrap φ)) ∧
    (∀ (C : Contract) (R : RuleSet) {φ : Fml C []}, Proves C R [] .nil φ → Fml.Valid φ) ∧
    (∀ C : Contract, Stmt.Sound C)

/-- The storage and memory KeY taclets the verifier must cover. -/
def storageMemoryTaclets : List KeyTaclet :=
  [.memoryFieldRead_unfold_rightSndResult, .memoryIndexRead_unfold_rightSndResult,
    .memoryFieldWriteCaptureSrc, .memoryIndexWriteMemRefRhsCapture,
    .memoryIndexWriteStorageRefRhsCapture, .storageCopyAssignmentValue,
    .storagePopReferenceDiscard, .storagePopReference_unfold_leftFstReceiver,
    .storagePopReference_unfold_leftCallReceiver, .storageFieldRead_unfold_rightCallReceiver,
    .storageIndexRead_unfold_rightCallReceiver, .storageLocalRootPush_unfold_leftCallReceiver]

@[goal Solidity.Finish.storage_memory_taclets_claimed]
def storageMemoryTacletsClaimed : Prop :=
  ∀ t ∈ storageMemoryTaclets, RuleShapes.claims t = true

@[goal Solidity.Finish.verifier_finished ← calculusSound tacletsPartitioned
    storageMemoryTacletsClaimed intrinsicStorageAccounting intrinsicSessionSemantics]
def verifierFinished : Prop :=
  calculusSound ∧ tacletsPartitioned ∧ storageMemoryTacletsClaimed ∧
    intrinsicStorageAccounting ∧ intrinsicSessionSemantics

end Solidity.Goals

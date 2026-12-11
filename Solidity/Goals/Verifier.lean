import Solidity.Goals.Taclets
import Solidity.Goals.IntrinsicStorage
import Solidity.Goals.IntrinsicSession
import Solidity.Calculus.Proves
import Solidity.Calculus.PremiseSound
import Solidity.Calculus.RuleShapes

/-! The verifier finish line (H9970, plan step `vf0-verifier-statement`): the project
as a verifier for storage and memory programs is done when the calculus is sound,
the KeY taclets are partitioned, the storage and memory taclets below are claimed by
the rule table, and the two intrinsic-semantics goals hold. Each component is its
own `@[goal]`; `projectFinished` (`Goals/Finish.lean`) is parked, not replaced. -/

namespace Solidity.Goals

open Solidity.Goal

/-- The calculus is sound, for every contract and rule set: what a derivation
`H ⊢ φ` proves holds in every typed state (`Proves.sound`), a derivation with an
empty context proves a valid formula (`Proves.fmlValid`), and every rule the
strategy fires is sound (`Stmt.sound`). -/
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

/-- Each storage and memory taclet is claimed by a row of the rule table. -/
@[goal Solidity.Finish.storage_memory_taclets_claimed]
def storageMemoryTacletsClaimed : Prop :=
  ∀ t ∈ storageMemoryTaclets, RuleShapes.claims t = true

/-- The verifier finish line (H9970). -/
@[goal Solidity.Finish.verifier_finished ← calculusSound tacletsPartitioned
    storageMemoryTacletsClaimed intrinsicStorageAccounting intrinsicSessionSemantics]
def verifierFinished : Prop :=
  calculusSound ∧ tacletsPartitioned ∧ storageMemoryTacletsClaimed ∧
    intrinsicStorageAccounting ∧ intrinsicSessionSemantics

end Solidity.Goals

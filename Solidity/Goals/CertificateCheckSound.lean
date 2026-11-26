import Solidity.Tools.Goal
import Solidity.Automation.Certificate

/-! The plan goal `certificateCheckSound` (`vu3a-certificate-kernel`), one module per goal. -/

namespace Solidity.Goals

open Solidity.Goal

@[goal Solidity.Automation.Certificate.check_sound "vu3a-certificate-kernel"]
def certificateCheckSound : Prop :=
  (∀ (C : Contract) (R : RuleSet) (Γ : Ctx) (H : Hyps C [] Γ) (φ : Fml C Γ),
    Automation.Certificate C R H φ → Proves C R [] H φ) ∧
  (∀ (C : Contract) (φ : Decide.LFml C), Automation.LeafWitness φ → φ.Valid) ∧
  (∀ (C : Contract) (drop : Decide.LFml C → Bool) (ψ : Fml C []),
    Automation.Leaf.check drop ψ = some true → Fml.Valid ψ) ∧
  (∀ (C : Contract) (drop : Decide.LFml C → Bool) (ψ : Fml C []),
    Seq.checkCore ψ = some true → Automation.Leaf.check drop ψ = some true)

end Solidity.Goals

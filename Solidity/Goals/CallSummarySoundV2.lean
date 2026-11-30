import Solidity.Tools.Goal
import Solidity.Automation.SummaryCache
import Solidity.Automation.SummaryContracts

namespace Solidity.Goals

open Solidity Solidity.Goal Solidity.Automation.Summary

/-- Intrinsic contract validity and call-site reuse, directly or through a positive cache verdict. -/
@[goal Solidity.Automation.Summary.call_summary_sound "cs1-call-summary-sound"]
def callSummarySound_v2 : Prop :=
∀ (C : Contract) (ps rs Γf : Ctx)
    (specs : Key → Specification C ps rs Γf) (key : Key),
  let spec := specs key
  let agrees : Prop :=
    (∀ {Γ Γ' : Ctx} (ret : CallRet Γ rs Γ'),
      FunContract ret spec.body spec.requires spec.ensures spec.modality) ∧
    (∀ {Γ Γ' Γ₂ Γ₀ : Ctx} (H : Hyps C [] Γ) (f : Name)
        (args : Args C Γ ps) (ret : CallRet Γ rs Γ')
        (ω : Prog C Γ' Γ₂) (κ : Frames C Γ₂ Γ₀) (φ : Fml C Γ₀),
      Fml.Valid (H.wrap (Fml.callPre args spec.requires spec.modality)) →
      Fml.Valid (H.wrap
        (Fml.callPost spec.mutability args ret spec.ensures ω κ φ spec.modality)) →
      Fml.Valid (H.wrap
        (.modal spec.modality (.cons (.call f args ret spec.body) ω) κ φ)))
  (spec.Certified → agrees) ∧
    (∀ (cache : Cache (fun k => (specs k).Certified))
        (verify : (k : Key) → Option (Verdict (fun k => (specs k).Certified) k)),
      (∃ certificate : spec.Certified,
        (cache.check key verify).1 = some (.proved certificate)) → agrees)

end Solidity.Goals

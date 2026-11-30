import Solidity.Goals.CallSummarySoundV2

namespace Solidity.Automation.Summary

/-- Proof-carrying summaries preserve the intrinsic contract and caller obligations. -/
theorem call_summary_sound : Solidity.Goals.callSummarySound_v2 :=
  fun _C _ps _rs _Γf specs key =>
    ⟨fun certificate =>
      ⟨certificate.contract,
        fun _H _f _args _ret _ω _κ _φ pre post =>
          (specs key).use certificate pre post⟩,
     fun _cache _verify ⟨certificate, _positive⟩ =>
      ⟨certificate.contract,
        fun _H _f _args _ret _ω _κ _φ pre post =>
          (specs key).use certificate pre post⟩⟩

end Solidity.Automation.Summary

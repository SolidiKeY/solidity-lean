import Solidity.Tools.Goal
import Solidity.Automation.SummaryCache
import Solidity.Automation.SummaryContracts

namespace Solidity.Goals

open Solidity Solidity.Goal Solidity.Automation.Summary

/-- Actual intrinsic call/callee correspondence from direct or returned certificates. -/
@[goal Solidity.Automation.Summary.call_summary_sound "cs1-call-summary-sound"]
def callSummarySound_v2 : Prop :=
∀ (contracts : Key → Contract) (ps rs finals : Key → Ctx)
    (specs : (k : Key) → Specification (contracts k) (ps k) (rs k) (finals k))
    (key : Key),
  let spec := specs key
  let agrees : Prop :=
    ∀ {Γ Γ' : Ctx} (f : Name) (args : Args (contracts key) Γ (ps key))
        (ret : CallRet Γ (rs key) Γ') (σ : State (contracts key) Γ),
      holds σ (Fml.callPre args spec.requires spec.modality) →
      let run := Stmt.run σ (.call f args ret spec.body)
      (∀ e, run = .error e → spec.modality.onTHalt e ∧ e ≠ .panic) ∧
      (∀ o : Out (contracts key) σ.H Γ', run = .ok o →
        ∃ (a : TEnv (contracts key) σ.H (ps key))
          (b : Out (contracts key) (ret.enterT (σ.withEnv a)).st.H (finals key)),
          args.evalT σ = .ok a ∧
          Prog.run (ret.enterT (σ.withEnv a)).st spec.body = .ok b ∧
          holds ((b.st.drop spec.body.ext).withOlds (rs key) σ.net σ.storage)
            spec.ensures ∧
          TGFrame spec.mutability (ret.enterT (σ.withEnv a)).st b.st ∧
          TLocAgree 0 (Prog.writesAt 0 spec.body)
            (ret.enterT (σ.withEnv a)).st.env (TEnv.drop spec.body.ext b.st.env) ∧
          o = ⟨b.st.withEnv
            (ret.leaveT
              (TEnv.wk ((ret.enterT (σ.withEnv a)).ext.trans b.ext) Γ σ.env)
              (TEnv.take (rs key) (TEnv.drop spec.body.ext b.st.env))),
            (ret.enterT (σ.withEnv a)).ext.trans b.ext⟩)
  (spec.Certified → agrees) ∧
    (∀ (cache : Cache (fun k => (specs k).Certified))
        (verify : (k : Key) → Option (Verdict (fun k => (specs k).Certified) k)),
      (match (cache.check key verify).1 with
       | some (.proved _) => True
       | _ => False) → agrees)

end Solidity.Goals

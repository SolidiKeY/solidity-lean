import Solidity.Automation.SummaryCache
import Solidity.Automation.SummaryContracts

namespace Solidity.Automation.Summary

/-- Extract the proof from an observed positive result of the actual cache/checker operation. -/
theorem Cache.check_positive_certifies {valid : Key → Prop} (cache : Cache valid)
    (key : Key) (verify : (k : Key) → Option (Verdict valid k))
    (accepted : match (cache.check key verify).1 with
      | some (.proved _) => True
      | _ => False) : valid key := by
  cases h : (cache.check key verify).1 with
  | none => simp only [h] at accepted
  | some verdict =>
    cases verdict with
    | proved certificate => exact certificate
    | refuted rejected => simp only [h] at accepted

/-- Every completed intrinsic call has an actual callee execution, its certified
post-state, and precisely the return environment produced by that execution.
All halt cases retain the original modality and exclude panic. -/
theorem Specification.call_run_agrees {C : Contract} {ps rs Γf : Ctx}
    (spec : Specification C ps rs Γf) (certificate : spec.Certified)
    {Γ Γ' : Ctx} (f : Name) (args : Args C Γ ps) (ret : CallRet Γ rs Γ')
    (σ : State C Γ)
    (pre : holds σ (Fml.callPre args spec.requires spec.modality)) :
    spec.modality.afterRunTR
      (fun o : Out C σ.H Γ' =>
        ∃ (a : TEnv C σ.H ps)
          (b : Out C (ret.enterT (σ.withEnv a)).st.H Γf),
          args.evalT σ = .ok a ∧
          Prog.run (ret.enterT (σ.withEnv a)).st spec.body = .ok b ∧
          holds ((b.st.drop spec.body.ext).withOlds rs σ.net σ.storage) spec.ensures ∧
          TGFrame spec.mutability (ret.enterT (σ.withEnv a)).st b.st ∧
          TLocAgree 0 (Prog.writesAt 0 spec.body)
            (ret.enterT (σ.withEnv a)).st.env (TEnv.drop spec.body.ext b.st.env) ∧
          o = ⟨b.st.withEnv
            (ret.leaveT
              (TEnv.wk ((ret.enterT (σ.withEnv a)).ext.trans b.ext) Γ σ.env)
              (TEnv.take rs (TEnv.drop spec.body.ext b.st.env))),
            (ret.enterT (σ.withEnv a)).ext.trans b.ext⟩)
      (Stmt.run σ (.call f args ret spec.body)) := by
  obtain ⟨argsHalt, requires⟩ := holds_callPre pre
  change spec.modality.afterRunTR _ (TRun.call args ret spec.body.ext spec.body.runR σ)
  rw [TRun.call_eq]
  cases hA : args.evalT σ with
  | error e =>
    exact ⟨(argsHalt e hA).1, fun hp => (argsHalt e hA).2 (by cases hp; rfl)⟩
  | ok a =>
    have contract := certificate.contract ret (σ.withEnv a) (requires a hA)
    change spec.modality.afterRunTR _
      (TRun.callFrom ret spec.body.ext spec.body.runR σ (ret.enterT (σ.withEnv a)))
    unfold TRun.callFrom
    cases hB : spec.body.runR (ret.enterT (σ.withEnv a)).st with
    | error e =>
      rw [show Prog.run (ret.enterT (σ.withEnv a)).st spec.body =
        spec.body.runR (ret.enterT (σ.withEnv a)).st from rfl, hB] at contract
      exact ⟨contract.1, fun hp => contract.2 (by cases hp; rfl)⟩
    | ok b =>
      have bodyRun : Prog.run (ret.enterT (σ.withEnv a)).st spec.body = .ok b := hB
      rw [bodyRun] at contract
      obtain ⟨globalFrame, localFrame⟩ := Prog.run_frame spec.body certificate.within 0 bodyRun
      exact ⟨⟨a, b, rfl, bodyRun, contract.1, globalFrame, localFrame, rfl⟩, nofun⟩

/-- All outcomes of the intrinsic call agree with the actual callee and the summary;
no termination assumption drops the error cases. -/
theorem Specification.call_run_outcomes {C : Contract} {ps rs Γf : Ctx}
    (spec : Specification C ps rs Γf) (certificate : spec.Certified)
    {Γ Γ' : Ctx} (f : Name) (args : Args C Γ ps) (ret : CallRet Γ rs Γ')
    (σ : State C Γ)
    (pre : holds σ (Fml.callPre args spec.requires spec.modality)) :
      let run := Stmt.run σ (.call f args ret spec.body)
      (∀ e, run = .error e → spec.modality.onTHalt e ∧ e ≠ .panic) ∧
      (∀ o : Out (C) σ.H Γ', run = .ok o →
        ∃ (a : TEnv (C) σ.H ps)
          (b : Out (C) (ret.enterT (σ.withEnv a)).st.H Γf),
          args.evalT σ = .ok a ∧
          Prog.run (ret.enterT (σ.withEnv a)).st spec.body = .ok b ∧
          holds ((b.st.drop spec.body.ext).withOlds rs σ.net σ.storage)
            spec.ensures ∧
          TGFrame spec.mutability (ret.enterT (σ.withEnv a)).st b.st ∧
          TLocAgree 0 (Prog.writesAt 0 spec.body)
            (ret.enterT (σ.withEnv a)).st.env (TEnv.drop spec.body.ext b.st.env) ∧
          o = ⟨b.st.withEnv
            (ret.leaveT
              (TEnv.wk ((ret.enterT (σ.withEnv a)).ext.trans b.ext) Γ σ.env)
              (TEnv.take rs (TEnv.drop spec.body.ext b.st.env))),
            (ret.enterT (σ.withEnv a)).ext.trans b.ext⟩) := by
  have agreement := spec.call_run_agrees certificate f args ret σ pre
  constructor
  · intro e halt
    rw [halt] at agreement
    exact ⟨agreement.1, fun hp => agreement.2 (by cases hp; rfl)⟩
  · intro o finished
    rw [finished] at agreement
    exact agreement.1

end Solidity.Automation.Summary

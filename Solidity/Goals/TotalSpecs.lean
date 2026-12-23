import Solidity.Tools.Goal
import Solidity.Calculus.TotalSpec.Basic

/-! Total function specifications (ts1, new modules; Lean only, SolKey
41aa6f4ec0 has no such rule).  Box contracts (`FunContract`,
`docs/function-specs.md`) hold of a body that always reverts.  A total
specification (`TotalSpec`, `Calculus/TotalSpec/Basic.lean`) is JML's
`normal_behavior` / `exceptional_behavior` pair as KeY reads it. -/

namespace Solidity.Goals

open Solidity

/-- For a callee `body` entered by `ret`, `requires` `req`, `ensures` `ens`
and frame formula `frame` (assignable): the total spec means (a) and
(b); where `req` fails at the arguments the call statement reverts; the
diamond use rule and the box one (owing no `req`) are sound; and it is the
box contract, strictly stronger: an always-reverting body meets every box
contract and no total specification whose `req` can hold. -/
@[goal Solidity.TotalSpec.totalFunctionSpecs_proof "ts1-total-spec-new-modules"]
def totalFunctionSpecs : Prop :=
  ∀ (C : Contract) (Γ rs Γ' ps Γf : Ctx) (ret : CallRet Γ rs Γ') (body : Prog C (rs ++ ps) Γf)
    (req : Fml C ps) (ens frame : Fml C (rs ++ (Olds ++ ps))),
  -- the body, entered at the frame `σ` as the call enters it, reverts
  let reverts (σ : State C ps) := ∃ e, Prog.run (ret.enterT σ).st body = .error e ∧
    (e = .revert ∨ ∃ d, e = .revertWith d)
  -- (a) requires → the body returns (diamond: no revert, panic or divergence;
  -- exhaustion accepted, decision 15) with `ensures` and the frame, `\old` the
  -- entry state; (b) ¬requires → it reverts, a run that returns no state.
  (TotalSpec ret body req ens frame ↔
    (∀ σ : State C ps, holds σ req → Modality.diamond.afterRunTR
      (fun τ => holds (τ.withOlds rs σ.net σ.storage) (.and ens frame))
      ((Prog.run (ret.enterT σ).st body).map fun o => o.st.drop body.ext)) ∧
    (∀ σ : State C ps, ¬ holds σ req → reverts σ)) ∧
  (TotalSpec ret body req ens frame →
    -- ¬requires at the arguments: the call statement reverts.
    (∀ (f : Name) (args : Args C Γ ps) (σ : State C Γ) (a : TEnv C σ.H ps),
      args.evalT σ = .ok a → ¬ holds (σ.withEnv a) req →
      ∃ e, Stmt.run σ (.call f args ret body) = .error e ∧
        (e = .revert ∨ ∃ d, e = .revertWith d)) ∧
    ∀ (Γ₂ Γ₀ : Ctx) (H : Hyps C [] Γ) (μ : Mutability) (f : Name) (args : Args C Γ ps)
      (ω : Prog C Γ' Γ₂) (κ : Frames C Γ₂ Γ₀) (φ : Fml C Γ₀),
      Prog.within μ body = true → writesRets ret.nVals body = true →
      -- the diamond use rule, KeY's `useOperationContract` …
      (Fml.Valid (H.wrap (Fml.callPre args req .diamond)) →
        Fml.Valid (H.wrap (Fml.callPost μ args ret (.and ens frame) ω κ φ .diamond)) →
        Fml.Valid (H.wrap (.modal .diamond (.cons (.call f args ret body) ω) κ φ))) ∧
      -- … and the box one, owing no `requires`.
      (Fml.Valid (H.wrap (Fml.callPre args .tt .box)) →
        Fml.Valid (H.wrap (Fml.callPost μ args ret (.and ens frame) ω κ φ .box)) →
        Fml.Valid (H.wrap (.modal .box (.cons (.call f args ret body) ω) κ φ)))) ∧
  (TotalSpec ret body req ens frame → FunContract ret body req (.and ens frame) .box) ∧
  ((∀ σ : State C ps, reverts σ) →
    FunContract ret body req (.and ens frame) .box ∧
      ((∃ σ : State C ps, holds σ req) → ¬ TotalSpec ret body req ens frame))

end Solidity.Goals

import Solidity.Tools.Goal
import Solidity.Calculus.TotalSpec.Use

/-! Total function specifications (ts1, new modules only; Lean only, SolKey
41aa6f4ec0 has no such rule).  Today's function contracts are box only
(`FunContract`, `docs/function-specs.md`): a body that always reverts meets
every one.  A total specification (`TotalSpec`, `Calculus/TotalSpec/`) is
JML's `normal_behavior` / `exceptional_behavior` pair as KeY reads it: where
`requires` holds the body returns normally (the diamond) with `ensures` and
the assignable frame; where it fails the body reverts, so no state is
returned and the state is unchanged.  Its use rule is KeY's diamond
`useOperationContract`, and at the box it owes no `requires`. -/

namespace Solidity.Goals

open Solidity

/-- The total specification form, its reading, and sound use rules at the
diamond and the box; a total specification is a box contract, strictly
stronger: an always-reverting body meets every box contract and no total
specification whose `requires` can hold. -/
@[goal Solidity.TotalSpec.totalFunctionSpecs_proof "ts1-total-spec-new-modules"]
def totalFunctionSpecs : Prop :=
  -- (a) requires → the body returns normally (diamond: no revert, panic or
  -- divergence) with `ensures` and the frame, `\old` the entry state; and
  -- (b) ¬requires → the body reverts (an `.error` run returns no state).
  (∀ (C : Contract) (Γ rs Γ' ps Γf : Ctx) (ret : CallRet Γ rs Γ')
    (body : Prog C (rs ++ ps) Γf) (req : Fml C ps) (ens frame : Fml C (rs ++ (Olds ++ ps))),
    TotalSpec ret body req ens frame ↔
      (∀ σ : State C ps, holds σ req →
        Modality.diamond.afterRunTR
          (fun τ => holds (τ.withOlds rs σ.net σ.storage) (.and ens frame))
          ((Prog.run (ret.enterT σ).st body).map fun o => o.st.drop body.ext)) ∧
      (∀ σ : State C ps, ¬ holds σ req →
        ∃ e, Prog.run (ret.enterT σ).st body = .error e ∧
          (e = .revert ∨ ∃ d, e = .revertWith d))) ∧
  -- At a call site, ¬requires at the arguments: the call statement reverts.
  (∀ (C : Contract) (Γ rs Γ' ps Γf : Ctx) (ret : CallRet Γ rs Γ')
    (body : Prog C (rs ++ ps) Γf) (req : Fml C ps) (ens frame : Fml C (rs ++ (Olds ++ ps))),
    TotalSpec ret body req ens frame →
    ∀ (f : Name) (args : Args C Γ ps) (σ : State C Γ) (a : TEnv C σ.H ps),
      args.evalT σ = .ok a → ¬ holds (σ.withEnv a) req →
      ∃ e, Stmt.run σ (.call f args ret body) = .error e ∧
        (e = .revert ∨ ∃ d, e = .revertWith d)) ∧
  -- The diamond use rule (KeY's `useOperationContract` at the diamond).
  (∀ (C : Contract) (Γ rs Γ' ps Γf Γ₂ Γ₀ : Ctx) (H : Hyps C [] Γ) (μ : Mutability) (f : Name)
    (args : Args C Γ ps) (ret : CallRet Γ rs Γ') (body : Prog C (rs ++ ps) Γf)
    (ω : Prog C Γ' Γ₂) (κ : Frames C Γ₂ Γ₀) (φ : Fml C Γ₀) (req : Fml C ps)
    (ens frame : Fml C (rs ++ (Olds ++ ps))),
    TotalSpec ret body req ens frame →
    Fml.Valid (H.wrap (Fml.callPre args req .diamond)) →
    Fml.Valid (H.wrap (Fml.callPost μ args ret (.and ens frame) ω κ φ .diamond)) →
    Prog.within μ body = true → writesRets ret.nVals body = true →
    Fml.Valid (H.wrap (.modal .diamond (.cons (.call f args ret body) ω) κ φ))) ∧
  -- The box use rule, owing no `requires`.
  (∀ (C : Contract) (Γ rs Γ' ps Γf Γ₂ Γ₀ : Ctx) (H : Hyps C [] Γ) (μ : Mutability) (f : Name)
    (args : Args C Γ ps) (ret : CallRet Γ rs Γ') (body : Prog C (rs ++ ps) Γf)
    (ω : Prog C Γ' Γ₂) (κ : Frames C Γ₂ Γ₀) (φ : Fml C Γ₀) (req : Fml C ps)
    (ens frame : Fml C (rs ++ (Olds ++ ps))),
    TotalSpec ret body req ens frame →
    Fml.Valid (H.wrap (Fml.callPre args .tt .box)) →
    Fml.Valid (H.wrap (Fml.callPost μ args ret (.and ens frame) ω κ φ .box)) →
    Prog.within μ body = true → writesRets ret.nVals body = true →
    Fml.Valid (H.wrap (.modal .box (.cons (.call f args ret body) ω) κ φ))) ∧
  -- A total specification is the box contract of its `requires`, `ensures`
  -- and frame …
  (∀ (C : Contract) (Γ rs Γ' ps Γf : Ctx) (ret : CallRet Γ rs Γ')
    (body : Prog C (rs ++ ps) Γf) (req : Fml C ps) (ens frame : Fml C (rs ++ (Olds ++ ps))),
    TotalSpec ret body req ens frame → FunContract ret body req (.and ens frame) .box) ∧
  -- … strictly stronger: a body that always reverts meets every box
  -- contract, and no total specification whose `requires` holds somewhere.
  (∀ (C : Contract) (Γ rs Γ' ps Γf : Ctx) (ret : CallRet Γ rs Γ')
    (body : Prog C (rs ++ ps) Γf) (req : Fml C ps) (ens frame : Fml C (rs ++ (Olds ++ ps))),
    (∀ σ : State C ps, ∃ e, Prog.run (ret.enterT σ).st body = .error e ∧
      (e = .revert ∨ ∃ d, e = .revertWith d)) →
    FunContract ret body req (.and ens frame) .box ∧
      ((∃ σ : State C ps, holds σ req) → ¬ TotalSpec ret body req ens frame))

end Solidity.Goals

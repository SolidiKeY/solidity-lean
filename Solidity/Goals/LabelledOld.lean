import Solidity.Tools.Goal
import Solidity.Calculus.LabelledOld.Rules
import Solidity.Examples.LabelledOld.Programs

/-! # Labelled old states and two-state predicates (dv6) -/

namespace Solidity.Goals

open Solidity.Goal Solidity.LabelledOld
open Solidity.Examples.LabelledOld

/-- **Dafny's labelled old states.**  `label L:` captures the storage and the
ledger; a claim at an assertion, a loop's head or the end reads the current
state and the states at the labels it names (`\old@L(e)`), `entry` the label
of today's `\old`.

Clause 4 covers the postconditions that the renaming `Fml.ren?` accepts: `tt`, `eq`, `not`,
`and`, `imp`, `all` and `allocAll`. Clause 6 is partial correctness: a run may revert or
diverge. Clauses 7 and 8 are about the example programs of
`Examples/LabelledOld/Programs.lean` only. -/
@[goal Solidity.Examples.Goals.LabelledOld.labelled_old "dv6-labelled-old"]
def labelledOld : Prop :=
  -- 1. capture
  (∀ {C : Contract} {Γ : Ctx} (h : History C) (L : Label) (σ : State C Γ),
    h.capture L σ L = some (σ.storage, σ.net) ∧ ∀ M, M ≠ L → h.capture L σ M = h M) ∧
  (∀ {C : Contract} {Γ : Ctx} (L : Label) (φ : TwoState C Γ) (σ : State C Γ),
    holds σ (.upd .box (snapAt L) φ) ↔
      holds (σ.withEnv (TEnv.olds σ.net σ.storage σ.env)) φ) ∧
  -- 2. lookup
  (∀ {C : Contract} {Γ Γ' : Ctx} (L : Name) (P : Prog C Γ Γ') (φ : TwoState C Γ')
    (σ : State C Γ) (h : History C) (t : Config C Γ'),
    (Labelled.label L (.code P .nil)).run (σ, h) = .ok t →
      ((φ.since (.named L)).Holds t ↔
        holds (t.1.withEnv (TEnv.olds σ.net σ.storage t.1.env)) φ)) ∧
  -- 3. erasure
  (∀ {C : Contract} {Γ Γ' : Ctx} (P : Labelled C Γ Γ') (s : Config C Γ),
    (P.run s).map Prod.fst = Prog.runSt s.1 P.erase) ∧
  -- 4. the entry label is today's `\old`
  (∀ {C : Contract} {Γ : Ctx}, (snapAt .entry : Upd C Γ (Olds ++ Γ)) = snapOld) ∧
  (∀ {C : Contract} {Γ rs Γ' ps Γf : Ctx} (ret : CallRet Γ rs Γ') (P : Labelled C (rs ++ ps) Γf)
    (req : Fml C ps) (ens : Fml C (rs ++ (Olds ++ ps))) (ens' : TwoState C (rs ++ ps)) (m : Modality),
    ens.ren? (Ren.olds rs ps) = some ens' →
      (FunContract ret P.erase req ens m ↔ ∀ σ : State C ps, holds σ req →
        m.afterRunTR (ens'.since .entry).Holds
          ((P.run ((ret.enterT σ).st, History.entry σ)).map (Labelled.dropC P.ext)))) ∧
  -- 5. refusal
  (∀ {C : Contract} {Γ Γ' : Ctx} (req : Fml C Γ) (P : Labelled C Γ Γ') (ens : Claim C Γ'),
    MissesLabel P ens → ∃ r, P.obligation req ens = .error r) ∧
  -- 6. soundness
  (∀ {C : Contract} {Γ Γ' : Ctx} (req : Fml C Γ) (P : Labelled C Γ Γ') (ens : Claim C Γ')
    (φ : Fml C Γ), P.obligation req ens = .ok φ → (∀ σ, holds σ φ) → Correct req P ens) ∧
  -- 7. a loop related to the state before it
  ((∃ φ, Grow.program.obligation .tt Grow.ensures = .ok φ ∧ Fml.Valid φ) ∧
    Correct .tt Grow.program Grow.ensures) ∧
  -- 8. reads refused, and one that is not
  (oneBranch.obligation .tt (.now .tt) = .error (.outOfScope (.named "here")) ∧
    afterLoop.obligation .tt (.now .tt) = .error (.outOfScope (.named "here")) ∧
    ∃ φ, insideBranch.obligation .tt (.now .tt) = .ok φ)

end Solidity.Goals

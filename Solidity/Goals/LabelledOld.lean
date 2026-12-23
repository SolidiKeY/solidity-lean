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
of today's `\old`.  For every contract:

1. *Capture.*  A capture records the state's storage and ledger at its label and
   no other label's; past `{old@L := storage ‖ oldNet@L := net}` a formula reads
   the state with that pair declared.
2. *Lookup.*  A two-state predicate since `L` reads, however the statements after
   the label changed the state, the storage and the ledger of the state at the label.
3. *Erasure.*  The marks do not change what the program does.
4. *Entry.*  The entry's capture is the update of today's obligations, and a
   function contract holds exactly where its postcondition, read as a claim at
   `entry`, holds after the body, under either modality (for a postcondition
   without programs or updates, which is what the renaming `Fml.ren?` reads).
5. *Refusal.*  Where some control path to a read does not capture the label
   it reads, the program has no obligation.
6. *Soundness.*  Where the obligation is valid, every claim the run comes to
   holds, the run does not panic, and the postcondition holds where it ends
   (partial correctness: a run may revert or diverge).

And over the standard example (`Examples/LabelledOld/Programs.lean`):

7. a loop whose invariant and assertion relate the state to the one at the
   label `before`, past a write that makes it differ from the entry's, has a
   valid obligation, and is correct;
8. a read after a branch or a loop body that captured the label is refused for that
   label, and the read inside the branch is not. -/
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

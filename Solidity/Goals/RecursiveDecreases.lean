import Solidity.Tools.Goal
import Solidity.Calculus.TotalRecursion.Basic

/-! Total correctness of recursive functions with a `decreases` measure
(dv3, Lean only).  Recursive contracts (`RecContract`,
`Calculus/Recursion.lean`) accept an exhausted unrolling; a total one does
not. -/

namespace Solidity.Goals

open Solidity Solidity.TotalRecursion

/-- For a group `F` of (mutually) recursive functions with contracts and
lexicographic measures of `uint` components, entered from outside with an
unrolling of `D` frames (`recDepth` in a source program): if each function's frame
returns with `ensures`, knowing its callees' contracts only at strictly smaller
measures — stated over runs (`Decreases`) or in the calculus, as diamond
contracts, for bodies that cannot be exhausted otherwise (`Measured`,
`Unbounded`) — then every call whose arguments
meet `requires`, and whose measure has fewer than `D` tuples of `F.bound` below it, returns
where `ensures` holds.  The run is `.ok`: it is not exhausted (nor does it
revert, panic or diverge).  So a function that somewhere in its
`requires` returns at no depth, or returns outside `ensures`, has neither
obligation, whatever its group's measure.  A function that does terminate may
still be given a measure that does not decrease; its frame obligation then
fails, which this statement does not say. -/
@[goal Solidity.TotalRecursion.recursive_decreases "dv3-recursive-decreases"]
def recursiveDecreases : Prop :=
  ∀ (C : Contract) (ι : Type) [DecidableEq ι] (n : Nat) (F : RecGroup C ι n),
  (F.Decreases ∨ (∃ μ, F.Measured μ) →
    ∀ (i : ι) (D : Nat) (Γ Γ' : Ctx) (f : Name) (args : Args C Γ (F.ps i))
      (ret : CallRet Γ (F.rs i) Γ') (σ : State C Γ) (a : TEnv C σ.H (F.ps i)),
      args.evalT σ = .ok a → holds (σ.withEnv a) (F.requires i) →
      weight F.bound (F.rank i (σ.withEnv a)) < D →
      -- the body, entered as the call enters it, returns with `ensures` …
      ∃ b : Out C (ret.enterT (σ.withEnv a)).st.H (F.rs i ++ F.ps i),
        Prog.run (ret.enterT (σ.withEnv a)).st (F.callBody D i ()) = .ok b ∧
        holds ((b.st.drop (F.callBody D i ()).ext).withOlds (F.rs i) σ.net σ.storage)
          (F.ensures i) ∧
        -- … and so does the call statement, its results left to the caller.
        Stmt.run σ (.callRec f D args ret (F.callBody D i)) = .ok
          ⟨b.st.withEnv (ret.leaveT
            (TEnv.wk ((ret.enterT (σ.withEnv a)).ext.trans b.ext) Γ σ.env)
            (TEnv.take (F.rs i) (TEnv.drop (F.callBody D i ()).ext b.st.env))),
            (ret.enterT (σ.withEnv a)).ext.trans b.ext⟩) ∧
  -- a function that does not is refused
  ((∃ i σ, holds σ (F.requires i) ∧ ∀ D, ¬ F.Returns i (F.callBody D i ()) σ) →
    ¬ F.Decreases ∧ ∀ μ, ¬ F.Measured μ)

end Solidity.Goals

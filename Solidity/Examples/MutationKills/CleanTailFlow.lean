import Solidity.Typing.CleanTailFlow.Accepts
import Solidity.Goals.CleanTailFlowCheck
import Solidity.Typing.Constructibility
import Solidity.Calculus.Surface

/-!
# Mutation kills: the flow-sensitive clean-tail check

`declLocal_keeps_stale`, `declMem_keeps_stale` and `callRec_refused` are false under a
one-change mutant of `Stmt.flow` (`Typing/CleanTailFlow.lean`), although the modules
naming it still checked under that mutant (mutation run of the protocol in
`docs/audits/direction-tools/mutation-run/`).  `goal_iff_sound` pins the form of
`Goals.cleanTailFlowCheck`: under such a mutant of the goal its proof no longer checks,
which does not show its statement false.
-/

namespace Solidity.Examples.MutationKills.CleanTailFlow

local instance : InContract := ⟨Tokens⟩

open scoped Scoped

/-- A value declared after the `pop` does not hide that `r` dangles: it takes an entry
of its own in the stale set. -/
theorem declLocal_keeps_stale : (sol{
    Token storage r = tokens.push(); tokens.pop(); uint y = 1; r.value = 7; } :
    Prog Tokens [] _).exposesNoneFlow = false := by decide

/-- Nor does a memory local. -/
theorem declMem_keeps_stale : (sol{
    Token storage r = tokens.push(); tokens.pop(); Token memory m; r.value = 7; } :
    Prog Tokens [] _).exposesNoneFlow = false := by decide

/-- A program that starts with a recursive call is refused, whatever the call and the
rest. -/
theorem callRec_refused {C : Contract} {Γ Γ₁ Γ₂ ps rs : Ctx} (f : Name) (d : Nat)
    (args : Args C Γ ps) (ret : CallRet Γ rs Γ₁) (body : Unit → Prog C (rs ++ ps) (rs ++ ps))
    (P : Prog C Γ₁ Γ₂) :
    (Prog.cons (.callRec f d args ret body) P).exposesNoneFlow = false := rfl

/-- The goal has two halves: the flow check accepts what `exposesNone` does, and it is
sound.  The first is the theorem `Prog.exposesNoneFlow_of_exposesNone`, so the goal is
equivalent to the second.  This does not prove the goal. -/
theorem goal_iff_sound : Goals.cleanTailFlowCheck ↔
    ∀ {C : Contract} {Γ Γ' : Ctx} (P : Prog C Γ Γ'), P.exposesNoneFlow = true →
      ∀ σ : State C Γ, σ.storage.CleanTail → Γ.hasAlias = false →
        ∀ o : Out C σ.H Γ', P.run σ = .ok o → o.st.storage.CleanTail :=
  ⟨fun h _ _ _ P => (h P).2, fun h _ _ _ P => ⟨P.exposesNoneFlow_of_exposesNone, h P⟩⟩

end Solidity.Examples.MutationKills.CleanTailFlow

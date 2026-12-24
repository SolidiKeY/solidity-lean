import Solidity.Tools.Goal
import Solidity.Typing.CleanTailFlow

namespace Solidity.Goals

/-- **The flow-sensitive clean-tail check is sound, and refuses nothing that
the flow-insensitive one accepts.**

`Prog.exposesNone` refuses a release of storage (a `pop`, `delete` or
assignment of more than a word) while a storage alias is held.
`Prog.exposesNoneFlow` refuses a write through an alias that a release may have
left dangling; receiver calls, `try` and `catch` it accepts only where
`exposesNone`'s test does, with no such alias in scope, and a recursive call
never.  For every program:

1. what `exposesNone` accepts, `exposesNoneFlow` accepts;
2. if `exposesNoneFlow` accepts it, and its context holds no storage alias,
   every successful run from a storage with clean array tails ends in one. -/
@[goal Solidity.CleanTailFlow.clean_tail_flow_check "ct1a-clean-tail-flow-analysis"]
def cleanTailFlowCheck : Prop :=
  ∀ {C : Contract} {Γ Γ' : Ctx} (P : Prog C Γ Γ'),
    (P.exposesNone = true → P.exposesNoneFlow = true) ∧
    (P.exposesNoneFlow = true → ∀ (σ : State C Γ), σ.storage.CleanTail → Γ.hasAlias = false →
      ∀ (o : Out C σ.H Γ'), P.run σ = .ok o → o.st.storage.CleanTail)

end Solidity.Goals

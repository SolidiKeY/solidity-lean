import Solidity.Goals.Playground
import Solidity.Site.Playground.Sound
import Solidity.Site.Playground.RetryAgree
import Solidity.Site.Playground.Witnessed
import Solidity.Site.Playground.Refuses

/-! # The playground goal from its proved conjuncts

Plan step `pg-playground-compose`: `Solidity.Goals.playground` assembled from the
theorems already proved for each conjunct, under the one open hypothesis
`RetryAgreeProof.ObligationsAgree` (the H10080 gap: it needs equations for the
partial `elabStmtP` and the `lowerLoop` relation; `Frontend.hasLoopReturn` is
structural, `LoopReturnProof.hasLoopReturn_eq`). The goal itself stays open. -/

namespace Solidity.Site.Playground

theorem playground_of_obligationsAgree (hA : RetryAgreeProof.ObligationsAgree) :
    Solidity.Goals.playground :=
  ⟨fun request rows goals h =>
      ⟨SoundProof.checkWithGoals_sound request rows goals h,
        CoveredRetryProof.checkWithGoals_covered request rows goals h,
        RetryAgreeProof.checkWithGoals_retrySound_of_obligationsAgree request rows goals h hA⟩,
    WitnessedProof.check_witnessed, RefusesProof.refuses_all, unsupported_labelled⟩

end Solidity.Site.Playground

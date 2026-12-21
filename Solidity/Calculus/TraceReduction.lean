import Solidity.Calculus.ReadTrace
import Solidity.Calculus.QueryReadBounds
import Solidity.Calculus.ProgramReduction

/-!
# Original-source countermodels from dependent read occurrences

Exact program/update normalization produces the same typed leaf used by
the query reader. Occurrence values determine the read locations during
replay; only an alias-consistent false trace is materialized. The resulting
certificate refutes the original formula, including its universal prefix.
This interface replays solver-supplied values; it does not choose them.
-/

namespace Solidity.Decide

open ReadRealization Semantics

variable {C : Contract}

/-- Source equivalences and the leaf's original typed query syntax. -/
structure TraceReduction (φ : Fml C []) where
  normalization : DeclarationReduction φ
  source : SourceReduction normalization.formula
  sentence : ReadSentence source.leaf.elim

/-- Unsupported syntax and normalization budgets have no semantic verdict. -/
def traceReduction? (φ : Fml C []) : Option (TraceReduction φ) := do
  let d ← ProgramNormalization.ofFormula? 2048 φ
  let r ← sourceReduction? d.formula
  let sentence ← ReadSentence.ofFormula? r.leaf.elim
  return ⟨d, r, sentence⟩

namespace TraceReduction


end TraceReduction

end Solidity.Decide

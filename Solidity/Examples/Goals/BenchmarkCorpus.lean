import Solidity.Goals.BenchmarkCorpus
import Solidity.Examples.BenchmarkCorpus.CorpusVerdicts

/-! Pin and negative control for the plan goal `benchmarkCorpus`. -/

namespace Solidity.Goals

/--
info: proved Solidity.Goals.benchmarkCorpus ← Solidity.Benchmark.corpus_verdicts plan bc-benchmark-corpus
-/
#guard_msgs in
#roadmap_goal benchmarkCorpus

/-- The goal is the draft statement, unchanged. -/
example : benchmarkCorpus = Solidity.Examples.Benchmark.CorpusStatement.CorpusVerdictsClosed := rfl

end Solidity.Goals

namespace Solidity.Examples.Goals.BenchmarkCorpus

open Solidity Solidity.Examples.Benchmark.CorpusCensus
open Solidity.Examples.Benchmark.SolcVerify.CaseAnalysisSimple
open scoped Solidity.Scoped

/-- **Negative control.** `CaseAnalysisSimple.wrongdefault`, recorded refuted, misrecorded as
proved: its verdict is false, so the entry does not close. -/
def flipped : Entry := md% SolcVerify.CaseAnalysisSimple {
  CaseAnalysisSimple: [correct ✓ correct_spec, wrongdefault ✓ wrongdefault_refuted] }

theorem flipped_not_closed : ¬ Entry.Holds flipped :=
  fun h => wrongdefault_refuted h.1.2.1

-- `bench_close` refuses it: the named theorem is not the recorded statement.
/--
error: Solidity.Examples.Benchmark.SolcVerify.CaseAnalysisSimple.wrongdefault_refuted: not the recorded statement
-/
#guard_msgs in
example : Entry.Holds flipped := by bench_close

end Solidity.Examples.Goals.BenchmarkCorpus

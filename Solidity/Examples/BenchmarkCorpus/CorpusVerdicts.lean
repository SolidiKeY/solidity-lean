import Solidity.Examples.BenchmarkCorpus.CorpusStatement

/-! Verdict closure for the recorded corpus. Coverage and partition are checked separately by
`#bench_census` and the `censusCounts` guard in the imported statement module. -/

namespace Solidity.Benchmark

/-- Every recorded proved or refuted verdict holds at its specified obligation.
Unknown verdicts remain as recorded in `CorpusCensus` and `CorpusStatement`, the original-source
exclusions as recorded in `CorpusStatement`. -/
theorem corpus_verdicts :
    Solidity.Examples.Benchmark.CorpusStatement.CorpusVerdictsClosed :=
  Solidity.Examples.Benchmark.CorpusStatement.corpusVerdictsClosed

end Solidity.Benchmark

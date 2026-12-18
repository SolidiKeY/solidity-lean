import Solidity.Tools.Goal
import Solidity.Examples.BenchmarkCorpus.CorpusStatement

/-! The plan goal `benchmarkCorpus` (`bc-benchmark-corpus`), one module per goal.

**Corpus verdict closure.** Every recorded proved and every recorded refuted verdict of the
benchmark census `census1 ++ census2` (`Examples/BenchmarkCorpus/CorpusCensus.lean`,
`CorpusStatement.lean`) holds at its specified obligation: `⊢ spec[C]{f}` for a proved entry,
`¬ ⊢ spec[C]{f}` for a refuted one, elaborated from the contract `C` itself. An unknown verdict
asserts nothing; the unknown entries, the governance UNKNOWN ledger (`unknownLedger`), the
original-source verdict (`originalSourceVerdict`) and the DutchAuction exclusion
(`dutchAuctionExclusion`) stay as recorded there. Coverage and the partition of the specified
functions are checked when the census builds (`#bench_census`, the `censusCounts` guard), not
stated here. This is exactly `CorpusStatement.CorpusVerdictsClosed`. -/

namespace Solidity.Goals

open Solidity.Goal
open Solidity.Examples.Benchmark.CorpusCensus (AllHold Entry census1)
open Solidity.Examples.Benchmark.CorpusStatement (census2)

@[goal Solidity.Benchmark.corpus_verdicts "bc-benchmark-corpus"]
def benchmarkCorpus : Prop := AllHold Entry.Holds census1 ∧ AllHold Entry.Holds census2

end Solidity.Goals

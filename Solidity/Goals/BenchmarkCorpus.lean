import Solidity.Tools.Goal

/-! The plan goal `benchmarkCorpus` (`bc-benchmark-corpus`), one module per goal. -/

namespace Solidity.Goals

open Solidity.Goal

@[goal Solidity.Benchmark.corpus_verdicts "bc-benchmark-corpus"]
def benchmarkCorpus : Prop := Unstated

end Solidity.Goals

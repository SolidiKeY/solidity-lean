# Benchmark corpus comparison

Run `node --test scripts/fast-mode-corpus/*.test.mjs` with the pinned Lean
and native toolchain available. It executes the complete discovered benchmark
corpus and compares both modes with `verdicts.json` when the pin contains
only matching verdicts. Known disagreements or unavailable verdicts in the
pin fail immediately; a mismatch, failed mode, unplanned function, or changed
pin also fails the live comparison.

To refresh the checker fixture deliberately, run
`node scripts/fast-mode-corpus/run.mjs --write-pin` and review the resulting
`verdicts.json`. The command writes the table only after every discovered
function is planned and both modes have been attempted. A JSON `null` is an
unavailable verdict, never agreement. A table can record disagreement or
unavailable verdicts, but the command and the test still exit nonzero for
those conditions. Diagnostic logs and proof-search output belong outside the
repository.

The runner takes the repository writer lock by default. A caller that already
holds that lock, such as a serialized gate, can explicitly set
`FM_CORPUS_LOCK_HELD=1` to avoid taking it twice; never set it without holding
the lock. The toolchain must run with one Lean thread and sufficient memory.

As in the existing fast interface, non-ready frontend rows are classifications
rather than executed native obligations. Modeled getters absent from an imported
report are checked as separately identified synthetic obligations. A native
verdict is not a Lean theorem or a claim about external EVM execution.

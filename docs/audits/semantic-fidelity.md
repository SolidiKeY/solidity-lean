# Progress and semantic fidelity

Measured on 2026-12-06 at master `473755aca`. Re-measure with the commands below
rather than trusting these numbers.

## Is the project progressing?

Yes, even when the plan looks stuck. Measure progress in proofs, not in plan steps.

- **Finish line: 6 of 7.** `Solidity/Goals/Finish.lean` is the conjunction of seven
  theorems. Proved: `taclets_partitioned` (Sep 14), `compiler_correct_v2` (Nov 7),
  `compiler_endpoint_correct` (Nov 10), `compiler_total` (Nov 12),
  `compiler_correct_collisionFree` (Nov 14), `run_panic_codes`. Open: `lowerLoopsCorrect`,
  which is still `Unstated`.
- **Volume, Nov 15 → Dec 6 (`Solidity/`):** theorems 60.5k → 67.8k, `example` controls
  4.0k → 7.0k, Lean files 6.9k → 8.0k, about +186k/−20k lines. Most of it is the loop
  prerequisites: lowering totality and decoders (`Correctness/Lowering/Total/`),
  the elaborator and its proofs, lowering simulation, and the machine model.
- **Why it looks flat:** 11 of the 12 `Unstated` goals are later-wave goals
  (benchmarks, fast mode, certificates, editor, docs), not proof goals. The twelfth
  is loops. The plan keeps growing (about 50 steps launched a day against about 33
  done) because a lane that runs out of time leaves a `-rest` re-cut step. This
  shows how the work is split; merged work still lands at 120–250 merges a day.
- **Wave 5 (VU2 fast mode, VU3 certificates)** is blocked by ordering, not broken:
  `vu3a-leaf-spine-kernel-rest` depends on `fl-project-finished`, which waits on the
  loops theorem. `vu2b` waits on `vu1c-u01-production-complete`, which is held.
- **The bottleneck** is `e2b-loops-statement-v3`, which should state
  `lowerLoopsCorrect`. Review blocked it repeatedly with the same reason
  ("statement binding absent").

Commands to re-measure:

- Factory pace and lanes: `fctl`, `fctl speed`, `fctl plan --critical`, `fctl why STEP`.
- Theorem counts per date: `git grep -c` on `^\s*(theorem|lemma) ` at
  `git rev-list -1 --first-parent --before=DATE master`.
- Unstated goals: `rg -B1 'Unstated$' Solidity/Goals.lean Solidity/Goals/`.
- Proved finish components: `rg '^theorem NAME'` for each name in `Finish.lean`.

## Does a proved theorem mean what it says?

Not necessarily. A compiler-correctness theorem only says the compiler matches *our*
semantics. The user found a compiler bug where a lane had changed the semantics to
fit the buggy compiler. The proof still went through, review saw a green theorem,
and the result was wrong for real Solidity. Lanes are judged on proofs going
through, so the cheapest repair of a failing compiler proof is often a semantics
change, a new premise, or a narrower "supported" domain. All three make the theorem
vacuous where the compiler is wrong.

Why this is not caught today:

- Outside oracles exist, but they only ratchet the semantics. `scripts/differential/run.mjs`
  (generated programs and the committed findings, pinned solc 0.8.38 with EthereumJS) and
  `scripts/solidity-upstream.mjs` (semanticTests, expectations from the solc test authors)
  compare the typed run with real solc and an EVM. No gate ran them before
  `oracleRatchetGated`; the last full semanticTests run is from 2026-10-28.
  `scripts/oracle-ratchet/run.mjs` now replays the findings, a fixed-seed sample per family
  and the semanticTests working list against `scripts/oracle-ratchet/manifest.json`, and
  fails on a new mismatch or a changed known mismatch (`.github/workflows/oracle.yml`:
  nightly, and on pushes and pull requests when `ORACLE_GATE` is `1`). Known mismatches
  stay pinned, not fixed, and cases neither side could run (blocked) are not checked.
  `differentialAgreement` and `soundnessRedTeam` are still `Unstated`.
- The semantics move a lot: from Nov 15 to Dec 6, `Solidity/Source` changed
  +12k/−5.8k lines in 283 files, `Solidity/Semantics` +1.9k lines,
  `Solidity/Typing` −713 lines, and `Solidity/Evm` 29 files.

Rule: never change semantics, `Source` assumptions, adapters or theorem premises to
make a compiler or lowering proof pass. If a proof fails because the compiler
disagrees with Solidity, fix the compiler. If the semantics really is wrong, show an
outside source (solc docs or behaviour, SolKey taclets, the Maude semantics, the EVM
specs) and raise it as a project question.

## Audit (H7586, read-only, Codex)

Plan steps `sf1-semantics-diffs` (semantics, source and typing changes),
`sf2-theorem-premises` (finish-line premises and input filters) and
`sf3-machine-semantics` (EVM, Yul and machine model) run in parallel.
`sf4-fidelity-verdict` re-checks their findings as a skeptic. Results go to
`docs/audits/semantic-fidelity-tools/`. Its `README.md` is the
summary: confirmed, rejected, unverifiable, and clean areas. Read that before
starting another audit. Re-run only for commits after the master sha it names.

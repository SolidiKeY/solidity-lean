# Progress and semantic fidelity

The fidelity section below records measurements from 2026-12-06 at master `473755aca`; re-measure
with the commands here rather than trusting its numbers.

## Is the project progressing?

Measure progress in proofs, not in plan steps. The status is checked by Lean, so read it
there: `#roadmap` in `Solidity/Examples/Goals.lean` prints every goal, and the files in
`Solidity/Examples/Goals/` pin them. The finish line (`Solidity/Goals/Finish.lean`,
seven components) has been pinned `proved` since 2026-12-27.

Commands to re-measure:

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

## Audit (read-only, Codex)

Three parallel audits cover semantics, source and typing changes (sf1);
finish-line premises and input filters (sf2); and
the EVM, Yul and machine model (sf3).
A verdict step (sf4) re-checks their findings as a skeptic. Results go to
`docs/audits/semantic-fidelity-tools/`. Its `README.md` is the
summary: confirmed, rejected, unverifiable, and clean areas. Read that before
starting another audit. Re-run only for commits after the master sha it names.

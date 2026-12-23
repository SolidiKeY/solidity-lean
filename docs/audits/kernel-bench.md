# Audit: Lean 4 kernel benchmark (2026-12-22)

Can the project switch to a faster kernel? This audit compares three
checkers on this repository's own `.olean` files, at master `16245420`,
toolchain v4.24.0, on a 4-core / 15 GB cloud VM. The scripts are in
[`scripts/bench/kernels/`](../../scripts/bench/kernels/): `setup.sh` pins and
builds the checkers, and `run.sh` times them. Lake and the core library are
unchanged.

## 1. Verdict

* **The build cannot switch kernels.** Lean 4.24's elaborator calls its
  built-in C++ kernel for every declaration, and nothing lets another
  kernel take its place. The only way around it is `debug.skipKernelTC`
  followed by a separate check, which changes what a green build means
  (see §4).
* **On the trust replay (A04), nanoda is 3–4× faster end to end on 4
  threads, and 1.7–1.9× on 1 thread.** `scripts/trust/trust-recheck.sh`
  runs `lean4checker --fresh Solidity.Theorems`, which is single-threaded
  and took 476–620 s. lean4export plus nanoda took 126–152 s on 4 threads
  (export 67 s, check 59–85 s) and 252–359 s on 1 thread. Comparisons pair
  runs from the same time window. nanoda is also an independent second
  kernel. It checked all 129,941 declarations with only
  `propext`, `Classical.choice`, `Quot.sound` and `Lean.trustCompiler`
  allowed. Note: the script's default `TRUST_REPLAY_TIMEOUT=300` is below
  the C++ replay's time on this VM.
* **nanoda's speed depends on the workload, and on the hotspots it gives
  no clear gain.** Single-threaded, nanoda's time as a fraction of the C++
  kernel's:
  * `Solidity.Theorems` closure: 0.39–0.47× (whole-process wall time).
  * RevertData's proofs: 0.64× (sum of per-declaration times). Subtracting
    an imports-only run instead gives about 134 s, slower than C++, but
    that estimate also includes parsing a 1.1 GB larger export and a
    different time window.
  * OpenLoops walk stages: about the same; nanoda's per-declaration sum
    was 1.10× the C++ process time, measured in a different window and
    within this VM's noise.
* **lean4lean is not a candidate.** It is 1.25× slower than C++ per
  declaration and needs patches at v4.24. With the `--fresh` backport it
  rejects `FloatSpec.mk` from Lean's own `Init` ("universe level … too
  big"). Whether the old level normalizer or the backport causes this was
  not investigated; upstream has rewritten level normalization since.
* **Running the same kernel on more threads does not help.** RevertData
  takes 151 s at `-j1`, 159 s at `-j4` and 170 s at `-j4 -DElab.async=true`.
* **For hotspot modules, the lever is reducing the kernel's work.** Kernel
  time is 76 % of RevertData's elaboration: 151 s, or 36 s with
  `debug.skipKernelTC`; peak memory 6.1 GB, or 1.7 GB. In a replay of the
  module's declarations, two of them and their helper lemmas (`customData`,
  `panicSelector`) take 86 s of the 122 s of C++ kernel time. OpenLoops' stages grow 28 → 74 → 114 → 222 s. These are the
  targets of [U03 and U04](../feature-work/trust-usability.md): leaf
  deciders by reflection, and small certificates instead of replaying the
  search. A faster kernel multiplies whatever cost remains, so the two
  approaches combine. U03 moves the cost into kernel evaluation (`Nat` and
  `decide` reduction), so rerun this benchmark on its output before
  choosing a kernel for it.

## 2. Checkers

| Name | What it is | Revision | Local changes |
|---|---|---|---|
| cpp-kernel | Lean's C++ kernel replaying `.olean` files (lean4checker) | `da26eb05` (v4.24.0, the revision the trust replay pins) | none |
| nanoda | independent kernel in Rust, reads lean4export NDJSON (format 3.1.0) | nanoda_lib `7aa17cf6`, lean4export `f7f95b22` (v4.24.0) | `nanoda.patch` |
| lean4lean | the kernel rewritten in Lean | `4faf5140` (last commit before v4.26), with batteries v4.24.0 | `lean4lean.patch` |

What the patches do:

* **nanoda** expands string literals to `String.ofList`, which is the
  v4.25+ representation. Without the patch it rejects
  `Solidity.instFreshNames._proof_1` (`prefixesValid … = true := by
  decide`). That is a false rejection, not a soundness problem. The patch
  falls back to `String.mk` when the export has no `String.ofList`; Lean
  v4.24's own kernel does the same (`try_string_lit_expansion`). The patch
  also prints each declaration's check time when `NANODA_TRACE=1` is set.
* **lean4lean** needed four changes. The port to v4.24 (a now-private
  import function). The upstream fixes for `--fresh`, which imported
  nothing and was quadratic. Its unfolding fuel, a hard limit of 1,000
  steps, raised: unpatched it fails RevertData with "deterministic
  timeout", which the C++ kernel has no equivalent of. And `--compare`
  now prints lean4lean's and the C++ kernel's time for every declaration
  in the same environment.

## 3. Measurements

All times are wall seconds, single-threaded unless a thread count is
given. Repeated runs on this VM varied by up to 30 % in the same direction
for all checkers; only ratios taken in the same time window are compared.

**RevertData, own declarations** (50 declarations, imports trusted):

| | C++ | lean4lean | nanoda |
|---|---|---|---|
| per-declaration sum, same run window | 122.2 | 152.9 | 78.1 |
| `customData` | 33.9 | 50.3 | 18.0 |
| `panicSelector` | 25.5 | 30.4 | 14.1 |
| `customData._proof_1_1` | 17.1 | 18.8 | 10.8 |
| whole process | 103.5 / 149.9 (2 runs) | 125.4 | not measured directly; see note |

Note: nanoda has no module-only mode. It checks the whole import
closure: 427 s on 1 thread and 128 s on 4, against 293 s and 84 s for
the imports alone. Exporting takes 106 s for 1.47 GB.

**`Solidity.Theorems` with its whole closure** (`--fresh`, 129,944
declarations, Init included; this is the trust-replay workload):

| | runs (s) | peak RSS |
|---|---|---|
| C++ (`lean4checker --fresh`) | 475.8, 619.5 | 2.0 GB |
| nanoda, 1 thread | 185.5, 232.7, 291.9 | 1.4 GB |
| nanoda, 4 threads | 58.9, 85.1, 80.7; 71.9 with the strict axiom list (skips `sorryAx`, `Lean.ofReduceBool`, `Lean.ofReduceNat`, which nothing uses) | 1.5–1.6 GB |
| lean4export | 66.8 | 2.6 GB |
| lean4lean `--fresh` | fails in `Init` (`FloatSpec.mk`); see §1 | |

**OpenLoops `binomialRowsNine`**, now split into Stage1–3 and Finish, own
declarations:

| module | C++ (process) | nanoda (declaration sum) |
|---|---|---|
| Stage1 | 28.0 | 33.1 |
| Stage2 | 74.2 | 88.9 |
| Stage3 | 113.8 | 130.8 |
| Finish | 222.2 (9.0 GB) | 228.5 |
| total | 438.2 | 481.3 |

The C++ figures are process wall times, which include environment loading;
nanoda's are sums of per-declaration times. The C++ runs (19:41–19:49) and
the nanoda run (19:51–20:05) were sequential, so VM drift affects the
comparison. nanoda's
closure check, which takes in Lean's metaprogramming library, needs 847 s
on 1 thread and 275 s on 4. The export takes 105 s for 1.4 GB.

**RevertData elaboration** (`lake env lean --tstack=131072 …`):

| options | wall | peak RSS |
|---|---|---|
| `-j1` (the lakefile's setting) | 150.7 | 6.1 GB |
| `-j1 -Ddebug.skipKernelTC=true` | 35.8 | 1.7 GB |
| `-j4` | 159.0 | 6.4 GB |
| `-j4 -DElab.async=true` | 169.9 | 6.3 GB |

## 4. Options and costs

1. **Use nanoda for the trust replay** (low risk; recommended). Add it to
   `trust-recheck.sh`, or run it next to the existing replay: lean4export
   followed by nanoda with the strict axiom list. That makes the replay
   faster and makes it a check by a second kernel, which A04 asks for.
   This needs the user's approval for the dependency, like the existing
   `TRUST_INSTALL_CHECKER`. It also means carrying `nanoda.patch` until
   the toolchain reaches v4.25+, where stock nanoda works.
2. **Skip the in-build kernel check and check with nanoda in CI** (not
   recommended now). Elaboration drops from 151 to 36 s, but each edit
   then needs an export (≈ 105 s) and a re-check of the whole closure
   (≈ 84–128 s on 4 threads), because nanoda has no incremental mode.
   That is slower per edit than today and faster only as a batch. A green
   local build would no longer mean that Lean's kernel had checked the
   proofs. This is a trust change for the user to decide
   ([semantic fidelity](semantic-fidelity.md)), and on the walk proofs it
   gains nothing.
3. **Reduce the kernel's work: U03 and U04** (recommended for the
   hotspots). These attack the 86 s in RevertData and the growing cost of
   the OpenLoops stages directly, and they speed up every kernel.
4. **A newer toolchain's kernel** was not measured. It would mean porting
   the repository; nanoda and lean4lean would then work unpatched.

## 5. Adopted: no kernel in the editor

The language server's file workers run with `-Ddebug.skipKernelTC=true`
(`scripts/lean-mcp/bin/lake` for the MCP server, `.vscode/settings.json`
for VS Code). Measured with the server on RevertData: 144.8 s with the
kernel, 42.2 s without, and no errors either way. `lake build`, `gate.sh`
and CI are unchanged, so Lean's C++ kernel still checks every declaration
before a merge. Kernel-only errors surface there instead of in the editor.
The reverse also happens: the memory-replay commands
(`Solidity/Calculus/MemoryLoopReplay.lean`) refuse to run when the kernel is
skipped, so the `TestSuite` files using them report "memory replay requires
kernel checking" in the editor only. Open those with
`SOLIDITY_EDITOR_KERNEL=1` (MCP server) or without the VS Code flag.
Lake 4.24's `moreServerOptions` cannot carry this: for modules of a library,
`lake setup-file` passes the build's `leanOptions` instead.

## 6. Reproducing

```bash
KERNELS_INSTALL=1 bash scripts/bench/kernels/setup.sh   # needs cargo
lake build Solidity.Examples.Tactics.RevertData && python3 scripts/ci/restore-lake-artifacts.py
bash scripts/bench/kernels/run.sh Solidity.Examples.Tactics.RevertData module
bash scripts/bench/kernels/run.sh Solidity.Theorems fresh
```

For the per-declaration comparison, run `lean4lean --compare MODULE` and
nanoda with `NANODA_TRACE=1`, then join the two logs with
`scripts/bench/kernels/join.py CMP_LOG NANODA_LOG`.

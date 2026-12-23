# Heartbeat collector

The shared speed metric: heartbeats, not wall time (H1076). One thread, synchronous
elaboration (`Elab.async=false`, so kernel checking counts) and a 128 MiB stack
(`--tstack=131072`) give the same count on idle, loaded and repeated runs. Wall
time is reported as well, but it is informational only.

```
scripts/heartbeats/collect.sh [--timeout S] MODULE|PATH.lean...
scripts/heartbeats/collect.sh --write BASELINE.json MODULE...
scripts/heartbeats/collect.sh --check BASELINE.json [--tolerance PCT] [--min UNITS] MODULE...
scripts/heartbeats/collect.sh --lake [the options above] MODULE...
```

Imports must already be built (`lake build`, or `lake build` of the module's
imports). The driver `hbcollect` (`Tools/Heartbeats/Main.lean`) is a lake exe
outside the default targets and outside the core; `collect.sh` builds it. It elaborates the
module itself with `Lean.Elab.Frontend.processCommand` and reads
`IO.getNumHeartbeats` around each command. `trace.profiler.useHeartbeats` was
tried first. It only lists every command at threshold 0, which dumps the whole
trace tree, and collecting traces inflates the counts (by 20–40% on the fixture).

Output: one JSON line per module on stdout. Heartbeats are in `maxHeartbeats`
units (raw / 1000, three exact decimals). `heartbeats` is the sum of
`commands`. The header (imports) is counted separately.

```json
{"module":"M", "file":"M.lean", "heartbeats":313.457, "wall_s":0.06, "import_heartbeats":1041.558,
 "import_wall_s":0.2, "errors":0, "commands":[{"line":7,"kind":"theorem","name":"heavy","heartbeats":235.348}, …]}
```

A `.lean` path outside the checkout is named by its basename. `name` is the
declared name under the current namespace, or `null` (`example`, `#eval`,
anonymous `instance`, …). Exit status: 0 = success, 1 = elaboration
errors or ratchet failure, 2 = usage or build error, 124 = `--timeout` expired.
`--timeout` is only a backstop against hangs and is off by default.

## One elaboration (`--lake`)

Without `--lake` the collector writes no build product, so a module that is counted
and then built is elaborated twice. With `--lake` the counted run is the module's
`lake build` (H1088): `collect.sh` runs `lake build MODULE` with `LEAN_SYSROOT` set to
a temporary copy of the toolchain made of links, whose `bin/lean` starts
`hbcollect --lean` for that one module and the real `lean` for anything else. The
driver takes the arguments Lake gives `lean` (`-o`, `-i`, `-c`, `--setup`, `--json`),
reads the imports Lake resolved, writes the `.olean`, `.ilean` and `.c`, and prints its
messages as `lean --json` does. Lake hashes the files and writes the trace itself, and
a trace names the toolchain by `lean --githash`, so Lake with the real `lean` then
takes the module as up to date and builds its importers against it. The JSON line and
the counts are the same as without `--lake`.

- A module that is already up to date is not elaborated: no line, a note on stderr,
  exit status unchanged. `--timeout` covers the whole `lake build`, imports included.
- The `.olean` is byte for byte the one `lean -DElab.async=false` writes. It can differ
  from the default (asynchronous) `lean`'s in the order of its constants, so an
  importer built against the other one is rebuilt once.
- The `.ilean` lists the imports but no references: info trees stay off, because
  recording them changes the counts. Editor "find references" for such a module needs a
  normal rebuild of it.
- In `--lake` mode, `ModuleSetup.dynlibs` are loaded in setup order with the pinned
  Lean loader before imports. A loader failure stops the counted module before its
  `.olean`/`.ilean`/`.c` artifacts or heartbeat report are written.
- Files with a `module` header, plugins, `leanOptions` and other `lean`
  arguments are refused (exit 2) rather than built differently, and so is a `.lean`
  path outside the checkout.
- `--check` and `--write` see only the modules that were elaborated.

`scripts/ci/build-slow-examples.sh` uses this for every slow module it has to rebuild.

## Ratchet

Baselines are JSON (`collect.d/ratchet.py`). `--write` records each module's total,
plus every command of at least `min_units` (default 10), keyed by name or
`kind#n`. It keeps other modules already in the file, and it refuses to write a
module that has errors. `--check` fails when a module or recorded
command exceeds its baseline by more than `--tolerance` percent (default 1) and by
more than 1 unit. A decrease, a new entry or a removed entry only prints. Baselines are
per module and per declaration, never one global number: milliseconds per heartbeat
vary 2.5× across modules. Regenerate them with `--write` on the merged head (or
the merge base) and check them in; consumers (hb1–hb3) own their baseline files.

`collect.sh --write` also records with each module it writes the environment its count was
measured under (below), as `environment` in the module's entry and the environment
itself under `environments`. `--check` does not compare a module whose baseline names
another environment: it prints `MISMATCH` with the entries that differ instead of a
heartbeat delta, and fails. A module written without one is compared as before; so
are the modules of a baseline written by calling `collect.d/ratchet.py` without
`--lean`.

## What a count depends on

A count is deterministic for the module's source, the `.olean` files of every module it
imports (directly or not), the toolchain and the options above. The same source and the
same `.olean` of the module itself can still cost more or less to elaborate under other
imports. `collect.sh` always elaborates, so its line is measured on the imports in place.
The library ratchet (`library/ratchet.py`) also reuses counts it kept from earlier
builds. It keeps each one under a fingerprint of all those inputs, writes them to
`records/<Module>.inputs.json`, and never compares a count kept under other inputs
(H10183: keyed by the `.olean` alone, one stale count reached three gates of an
unchanged closure as +2%).

The environment is part of those inputs: the toolchain by `lean --githash` and by the
sha256 of `bin/lean` and `lib/lean/lib*.so` (one name can stand for another build), for
`collect.sh` also the source of its driver, the machine, the counting options and the `LEAN_*`
variables (and `LD_PRELOAD`) other than paths and `LEAN_NUM_THREADS`. Each run writes it
to `DIR/environment.json`; `write` puts its fingerprint in a third column of each row it
writes and the environment on a `# environment FP JSON` line of that file; rows written
earlier have two columns and are compared as before. `check` compares a count only with
a baseline measured under the same environment and otherwise reports `MISMATCH`, names
the entries that differ and fails: no delta and no pass across environments (H10202).
For the library ratchet the environment also has a `runtime` entry, so a baseline is
bound to the compiler it was measured with (below).

Measured for H10202 on 071cd2c60c8b merged onto f675d15456: the count of
`Solidity.Tools.CreationTryReplay` and `LibraryTryReplay` (8201109/8030345 raw) is the
same fresh from the ratchet's build and compiled afterwards, over imports built with
`Elab.async=false` or by a plain `lake build` (71 of 83 import `.olean` hashes differ
between the two), with `-o`/`-i`/`-c`/`--json`/`-R`, with `LEAN_NUM_THREADS` set or not,
`-j1` or not, and with or without `--tstack`. Options do change it: `-j4` +0.009,
`linter.all=true` +1.3, `diagnostics=true` +31, `linter.unusedVariables=false` -45,
`linter.all=false` -46 units. Elaboration options therefore belong in the environment;
the variant of an import's `.olean` did not change these counts.

Self-test: `python3 -B tests/heartbeats/test_collect.py`. It writes its fixture
(no new Lean lines under `tests/`) to a temporary file and checks that the
fixture's `decide +kernel` proof is counted, that repeated runs agree and that
the ratchet behaves as described. For `--lake` it sets up a small Lake project in a
temporary directory and checks that the counts equal the plain collector's, that Lake
takes the module as up to date, and that an importer builds without elaborating it again.

### Canonical replay

`ratchet.py build` builds through a copy of `lakefile.toml` whose `weakLeanArgs` add
`-j1`, `-DElab.async=false` and the HeartbeatLinter plugin. The plugin's output,
`build-records/<Module>.tsv` (failed attempts under `build-records/failed/`), only names
the modules this build elaborated, decides whether an accepted record counts as from
this build (below) and helps diagnosis; no count, store entry or baseline comes from it.
Every count comes from one route (`ROUTE` in `ratchet.py`): the pinned `lean` run on the
module's source with `--setup` and no output arguments. The setup is Lake's own (`lake
query --json +M:olean +M:setup`, one query for both), with the import artifacts of the
**whole** import closure pinned to the queried `.olean` paths, as Lake's own build does;
the setup facet names only direct imports, and a search of `.lake/build` for the rest
can find a stale file. A module from a vendored root such as LeanTeX is replayed under
its Lake root. Lean's environment is reduced to its `LEAN_*`, `LC_*` and `LANG`
variables, `PATH`, `HOME`, `LD_LIBRARY_PATH`, `LD_PRELOAD` and the observer's output
directory, with `LEAN_PATH` set to the toolchain's `lib/lean`. Its stdout and stderr
stay outside the checkout, and the scratch directory also outside the toolchain's
`src/lean` and `lib/lean` and every `LEAN_SRC_PATH` root. `LEAN_NUM_THREADS` is set to
1. The argv and environment that run are the ones hashed into the key, compared again
just before the run.

Each accepted record is `records/<Module>.tsv` (it must end with the `eoi` row: a stream
cut short by `#exit` or a crash is incomplete), its `.sha256` seal over the bytes and
the input key, `records/<Module>.inputs.json` and, for a record replayed by that
command, `records/<Module>.setup.json`. The key covers the route, the source sha256, the
module's and every transitive import's `.olean` hash, the setup, the argv, the replay
environment, the observer bytes, the toolchain modules, the native libraries in load
order, the external inputs below and the environment fingerprint. `check` counts the
targets by provenance (and names each `unequal` one): `from this build` (fresh: the
build's observer stream has the same bytes as the accepted record), `kept for the same
inputs` (a sealed store entry under the same key), `compiled now` (replayed by this
command) or `unequal` to its build record. On a difference the build log names the first
differing command, both rows, the raw totals and the input and environment fingerprints.
The store (`$HEARTBEATS_STORE`, else `heartbeats` in the shared Lake cache, else
`.lake/build/heartbeats`, in a subdirectory per observer source and toolchain) is read
only through the seal: a torn, damaged, incomplete or concurrently published entry is a
miss and the module is replayed. A replay is published only after every acceptance check
has passed, by writing a temporary file and renaming it.

### Loader and compiler identity

Before a replay and again at acceptance the ratchet resolves the native dependencies of
`lean`, of the observer and of each setup `dynlib` and `plugin`, in the order Lean loads
them, with the kernel-selected ELF interpreter under the replay's loader variables
(`$ORIGIN`, `$LIB` and `$PLATFORM` expanded as glibc does; `/etc/ld.so.cache` and
`/etc/ld.so.preload` watched). The selected files and their bytes are part of the key; a
different resolution at acceptance fails the measurement. The toolchain tree (`lib/lean`
`.olean`, `.ir` and `.so` files) is hashed once per run and its file list checked again
at acceptance. The portable environment is computed from the same hashed bytes: its
`runtime` entry names the toolchain modules digest, the observer bytes, the ELF
interpreter and the libraries the loader selected for `lean` and the observer (setup
dynlibs and plugins are bound per record, in the input key, not in this fingerprint). A
compiler replaced since the ratchet started, or a toolchain library shadowed by another
file of the same name, stops the run. Since `write` records that fingerprint in each
baseline row, a fingerprinted baseline compares only with counts from the same compiler
bytes and loader selection; under another environment it is a `MISMATCH`. Rows without a
fingerprint are compared as before and counted as baselines without one.

### Git and source inventory

Elaborators read files outside Lake's import graph. For any module that mentions fixture
reads, the key includes the `.json`, `.txt` and `.sol` files under `tests/` and
`Solidity/`, and every file named by a quoted literal ending in `.json`, `.txt`, `.lean`
or `.sol` (relative to the source or to the checkout; a literal that resolves outside
the checkout is bound by its content only, H11426). A module that runs an import check
(`#check_controls_imports`, `#check_verifier_package_imports`,
`#verifier_package_snapshot`, `#controls_import_certificate`, `readImportSnapshot`), or
that has a Git reader (`GIT_READERS`) in its import closure, also depends on the Git and
source inventory: the `git ls-files -co --exclude-standard` listing taken in the replay
environment (so an inherited `GIT_INDEX_FILE` or Git variable cannot select another
view), the restricted listing as `python3` starts it for `ImportMetadata`, the Git
metadata files Git reads (index, excludes, configuration and its includes; the key
records their paths, and each file is watched during the run by its own stamp and name
events, not by the shared Git directory's stamp, H11421), the resolved `git`, `python3`
and `sha256sum` paths and bytes, the classifier script, and every Lean source and
directory under the checkout, `vendor/LeanTeX`, `LEAN_SRC_PATH` and the toolchain's
`src/lean` (headers with dotted, quoted components included; directories whose names
start with a dot and the record store are skipped unless Git lists the file). This scan
is deliberately broad: an unrelated header can invalidate a record. The listing is
repeated before the replay, after hashing and twice at acceptance; a change at any point
fails the measurement. These modules run external programs whose own inputs reach beyond
the inventory, so their counts are never read from or published to the store: every
consuming command (`check`, `write`) replays them, and they report `compiled now`.

`Solidity.Controls.VerifierPackageImports` also stores that listing in its `.olean`, while
Lake keys the artifact by the module's source and imports only: after a change of example
modules alone, Lake's cache returns the tables of another tree (H12531). When a target's
import closure contains the module, an instrumented `build` (before the first target),
`check` and `write` therefore run its own `#check_verifier_package_imports` on the artifact Lake selects. A
stale one is elaborated again and its importers are built against the new artifact, through
an input map private to the checkout (`.lake/heartbeats-lake-cache`, which holds no
artifacts). Nothing else is rebuilt; a successful `build` adds its other results to the shared
map, which keeps its entry for the module. The log names
the replacement and the time it added. The check runs again on the artifact selected for the
replay once the inventory is bound. If the tables still differ from the tree, or cannot be
compared, `build` stops before the first target and `check` fails.

### Private Lake cache

Lake 4.24 rewrites an artifact of its cache in place, even with identical bytes, and a Lean
process that has the file mapped then dies of SIGBUS (exit 135, H12608). So `build`, `check`
and `write`, and every Lake step of `gate.sh`, run with a private `LAKE_CACHE_DIR`
(`scripts/coord-tools/lake-cache-isolate.py`): `<shared cache>/isolated/run-*`, which holds
independent copies (reflinks where the file system has them) of the artifacts the targets
need. One directory serves a whole `gate.sh` run, or a ratchet command run by hand. After a
successful step, new artifacts and then their input mappings are renamed into the shared
cache; an artifact already there is not touched. A failed step publishes nothing. The
directory is removed on success, failure and interruption (after SIGKILL, by the next run).
If it cannot be made, for example on a full disk, the step fails; it never uses the shared
cache instead. Record keys and saved setups name the shared paths, so records are reused.
`LAKE_CACHE_ISOLATE_STATS=1` prints the number and size of the copies and the time they took.

Without reflinks the copies cost time and disk space for the length of the run: about 1.5 GB
for the imports of `Solidity.Goals.Pins`, up to the size of the library's artifacts for a
whole-library build. Lake builds outside these two scripts still write the shared cache in
place. They cannot disturb a gate's readers, but they can still kill each other's. One that
saves its mappings while a gate publishes can lose its new entries (a later rebuild, nothing
worse). A copy is taken only of an artifact that has not changed for a second.

### Fail-closed fallback

A module that fails with the plugin (a pinned `maxHeartbeats` proof can, since kernel
checking counts) is built as the plain gate builds it, and a target whose build still
fails is retried plainly. A missing plugin or toolchain file also falls back to a plain
build; a compiler, loader or snapshot change aborts `build`. None of these is a
measurement. `check` requires a complete canonical record for every listed target and
replays a target that has none (it reports `compiled now`). A failed replay, or an
input, setup, inventory, loader or environment change during collection, prints
`heartbeats: cannot record (...)`; a target still without a record prints `FAIL M: no
canonical measurement`. Each fails the check. Nothing is sealed or published before the
last acceptance check has passed. A run directory whose records come from an earlier
route, have unreadable or unsealed inputs, or lack a run environment must be rebuilt
before `check`. A missing or empty run directory passes with `heartbeats: no targets`;
that is not a measurement (an existing run with a missing or empty `targets` fails).

### Baseline refresh (`write`)

`write DIR` selects the modules named by `DIR/records/*.tsv`, `*.inputs.json` and
`DIR/targets` that the current library roots register; a module deleted by the merge has
no baseline to write. It reuses the run's records only when every one validates against
the current inputs and the run environment and none needs a fresh import-check replay. A
record measured under another environment than `DIR/environment.json` makes `write`
fail. Otherwise (only the filtered `records/*.tsv` that landing copies, without
manifests; unreadable or damaged manifests; an earlier route; no run environment;
changed inputs; an import-check module; or a missing record), the file names alone
select the modules: they are all measured again in a temporary directory outside the
checkout under the current keys, and `DIR` is left unchanged. The supplied rows are
never used without their manifests. A refresh writes nothing unless every selected
module was measured; then each changed area file is rewritten, rows of modules outside
the selection are kept, and the old row of a module moved to another library root is
removed. Area files are rewritten one at a time: the refresh is all-or-nothing in what
it measures, not an atomic file replacement. A full `write` (no `DIR`) measures every
registered module the same way and only then replaces the baseline files.

Self-test: `python3 -B scripts/heartbeats/library/ratchet.test.py` (fixtures only;
the import-table cases also build a three-module Lake project when `lake` is installed). It covers incomplete records, store publication races, compiler, loader and
Git inventory changes under the replay environment, `python3` replacement, dotted
external source headers, plain fallbacks and all-or-nothing TSV-only refresh.

## Factory comparison (H10977)

A successful `GATE_HEARTBEATS=1 ... gate.sh touched` is not by itself a
measurement of these targets. Inspect the `build-touched` log: `targets: none`
means no Lean targets were selected, and the heartbeat check can report `0 of 0`
with success. Even a nonempty gate can print `no record` and succeed. Require a
readable, nonempty complete record and input identity for **each** of
`Solidity.Goals.Pins.Stable`, `Solidity.Tools.CreationTryReplay`, and
`Solidity.Tools.LibraryTryReplay`; do not infer them from the exit status.
Pins.Stable is reported as `grows-with-goals`, not ratcheted. H10977 keeps
all seven lanes held until the runtime repair lands; this comparison alone does
not release those holds. Preserve all ordinary ratchet criteria; a mismatch,
missing record, fallback or unequal record is an investigation, not a pass.

Run the following from the repository root under the writer lock and resource
policy. Use a clean, isolated checkout at the exact head, with its own Lake build
and no existing `.lake/build` products. The commands below disable the Lake
artifact cache and build only the direct imports first. Verify the cold check
reports `3 from this build`; a compiled or kept target is not a cold-build
measurement. If an import builds one of the targets, start over and investigate.
Do not change source, toolchain, imports, options or environment between runs.
Set `RUN` to a new absolute directory outside the checkout on disk. The
separate empty stores isolate heartbeat records; the baseline route deliberately
uses the same built imports and target artifacts, not a different closure. Run
serially with the pinned toolchain and retain stdout and stderr. This uses the
same `build` and `check` entry points as the opt-in gate, but explicitly names
all three targets. The comparison pins the chosen gate base (default
`origin/master`) to a commit and uses the ordinary 2% tolerance. Record both
settings because the measurement environment fingerprint excludes them.

```bash
set -euo pipefail
: "${RUN:?set RUN to a new absolute evidence directory}"
[[ "$RUN" = /* ]]
test -z "$(git status --porcelain)"
test ! -e .lake/build
mkdir "$RUN"
export LEAN_NUM_THREADS=1 HEARTBEATS_JOBS=1 LAKE_CACHE_DIR=
GATE_BASE=$(git rev-parse --verify "${GATE_BASE:-origin/master}^{commit}")
export GATE_BASE GATE_HEARTBEATS_TOLERANCE=2
ratchet=scripts/heartbeats/library/ratchet.py
targets=(Solidity.Goals.Pins.Stable Solidity.Tools.CreationTryReplay Solidity.Tools.LibraryTryReplay)
printf '%s\n' "${targets[@]}" > "$RUN/expected-targets"
{
  git rev-parse HEAD
  git status --short --branch
  printf 'GATE_BASE=%s\n' "$GATE_BASE"
  printf 'merge_base=%s\n' "$(git merge-base "$GATE_BASE" HEAD)"
  printf 'GATE_HEARTBEATS_TOLERANCE=%s\n' "$GATE_HEARTBEATS_TOLERANCE"
  lean --version
  lake --version
  sha256sum lean-toolchain lakefile.toml
  for module in "${targets[@]}"; do
    sha256sum "${module//./\/}.lean"
  done
} > "$RUN/checkout-inputs.log"
# Derive the direct imports from this checkout using the ratchet's parser.
python3 -B - > "$RUN/imports" <<'PYIMPORTS'
import importlib.util
spec = importlib.util.spec_from_file_location("ratchet", "scripts/heartbeats/library/ratchet.py")
r = importlib.util.module_from_spec(spec)
spec.loader.exec_module(r)
targets = ("Solidity.Goals.Pins.Stable", "Solidity.Tools.CreationTryReplay", "Solidity.Tools.LibraryTryReplay")
print("\n".join(sorted({i for m in targets for i in r.header_imports((r.ROOT / r.source(m)).read_text())})))
PYIMPORTS
mapfile -t imports < "$RUN/imports"
test "${#imports[@]}" -gt 0
lake build "${imports[@]}" 2>&1 | tee "$RUN/import-build.log"
for module in "${targets[@]}"; do
  artifact=".lake/build/lib/lean/${module//./\/}.olean"
  test ! -e "$artifact"
done
# The ratchet uses `lake -f ... build` for the instrumented build and
# `lake build` for every plain fallback, including one it may leave unlisted.
HB_REAL_LAKE=$(type -P lake)
[[ "$HB_REAL_LAKE" = /* ]]
export HB_REAL_LAKE HB_PLAIN_ATTEMPTS="$RUN/plain-build-attempts.log"
: > "$HB_PLAIN_ATTEMPTS"
mkdir "$RUN/bin"
cat > "$RUN/bin/lake" <<'LAKE_GUARD'
#!/usr/bin/env bash
set -euo pipefail
if [[ "${1:-}" == build ]]; then
  printf 'Rejected plain Lake invocation: %s\n' "$*" | tee -a "$HB_PLAIN_ATTEMPTS" >&2
  exit 1
fi
exec "$HB_REAL_LAKE" "$@"
LAKE_GUARD
chmod +x "$RUN/bin/lake"
export PATH="$RUN/bin:$PATH"

check_status=0
check_run() {
  local run=$1 status
  if python3 -B "$ratchet" check "$RUN/$run" 2>&1 | tee "$RUN/$run-check.log"; then
    status=0
  else
    status=$?
    check_status=1
  fi
  printf '%s\n' "$status" > "$RUN/$run-check.status"
}
export HEARTBEATS_STORE="$RUN/cold-store"
python3 -B "$ratchet" build "$RUN/cold" "${targets[@]}" 2>&1 | tee "$RUN/cold-build.log"
check_run cold

# Fresh baseline route: no kept records, then check recompiles missing targets.
export HEARTBEATS_STORE="$RUN/baseline-store"
python3 -B "$ratchet" build "$RUN/baseline" "${targets[@]}" 2>&1 | tee "$RUN/baseline-build.log"
check_run baseline

# A warm repeat uses the cold store and the unchanged build artifacts.
export HEARTBEATS_STORE="$RUN/cold-store"
python3 -B "$ratchet" build "$RUN/warm" "${targets[@]}" 2>&1 | tee "$RUN/warm-build.log"
check_run warm

for run in cold baseline warm; do
  cmp "$RUN/expected-targets" "$RUN/$run/targets"
  test -f "$RUN/$run/plain"
  test ! -s "$RUN/$run/plain"
done
test ! -s "$HB_PLAIN_ATTEMPTS"
for module in "${targets[@]}"; do
  for run in cold baseline warm; do
    test -s "$RUN/$run/records/$module.tsv"
    test -s "$RUN/$run/records/$module.inputs.json"
  done
  cmp "$RUN/cold/records/$module.inputs.json" "$RUN/baseline/records/$module.inputs.json"
  cmp "$RUN/cold/records/$module.inputs.json" "$RUN/warm/records/$module.inputs.json"
  cmp "$RUN/cold/records/$module.tsv" "$RUN/baseline/records/$module.tsv"
  cmp "$RUN/cold/records/$module.tsv" "$RUN/warm/records/$module.tsv"
done
cmp "$RUN/cold/environment.json" "$RUN/baseline/environment.json"
cmp "$RUN/cold/environment.json" "$RUN/warm/environment.json"
grep -F 'records: 3 from this build, 0 kept for the same inputs, 0 compiled now;' "$RUN/cold-check.log"
grep -F 'records: 0 from this build, 0 kept for the same inputs, 3 compiled now;' "$RUN/baseline-check.log"
grep -F 'records: 0 from this build, 3 kept for the same inputs, 0 compiled now;' "$RUN/warm-check.log"
printf '%s\n' "all record, input, environment and provenance comparisons passed" | tee "$RUN/comparisons.log"
exit "$check_status"
```

Check failures are recorded in `*-check.status` and do not prevent the remaining
comparison runs; the script exits nonzero after comparisons if any check failed.
A build or comparison failure stops the script. Retain partial logs and status as
a hold; missing later comparisons are not successful comparisons.

Check the logs as well as the comparisons: the baseline must say the three
records were `compiled now` (not fresh or kept), and the warm run must say they
were `kept for the same inputs`. The assertions pair each aggregate provenance
line with the exact target list and each target's record. A target rebuilt in
either run or a plain-build fallback requires investigation and a repeat with
stable artifacts. The Lake guard is enabled after import setup. It rejects
plain target build attempts at invocation time, including those absent from
the ratchet's `plain` manifest. Keep the guard and its attempt log as evidence.
Retain the check's count of baselines without a recorded
environment. A legacy baseline compared without one is not evidence that its
environment matched.
Compare the full TSV bytes, not just totals; equal totals can hide different
command rows. Keep `targets`, `plain`, all records and input JSON, environments,
the executed script, its checkout input manifest, logs, check statuses and the
`cmp` outcomes. Record the exact commands, head, clean-tree status, gate base
and merge base, tolerance, source and imported `.olean` identities, toolchain version and binary
hashes, options, environment fingerprints, cache/store setup, per-target raw and
summed counts, and fresh/compiled/kept provenance. Archive this evidence under
H145, outside the code branch, in the private `SolidiKeY/solidity-lean-coord`
repository under `evidence/<batch>/<slug>/`. For example, after the run, archive
the evidence directory and retain the printed `evidence: <commit> <dir>` line
in the result (see [coord-evidence](../coord-tools/README.md)):

```bash
set -euo pipefail
scripts/coord-tools/coord-evidence -m "H10977 validation" "$RUN" | tee "${RUN}-evidence-receipt.txt"
```

The archive rejects files over 50 MB: keep any such file on the VM and record
its absolute path and SHA-256 in the result. A failed gate, environment
mismatch, zero-target run or missing record remains evidence of a hold, not
validation of a repair.

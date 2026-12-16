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

A count also depends on the files read during elaboration, the module's source, the `.olean` files of every module it
imports (directly or not), the toolchain and the options above. The same source and the
same `.olean` of the module itself can still cost more or less to elaborate under other
imports. `collect.sh` always elaborates, so its line is measured on the imports in place.
The library ratchet (`library/ratchet.py`) runs Lean without output arguments.
It takes the module setup from `lake query --json +MODULE:setup` and supplies
every project import from the same Lake queries used for the fingerprint.
This matters because `lake lean` supplies only direct import paths. Searching
the local build directory for indirect imports can pick up an older file
even when Lake has fetched a new one. The pinned setup is saved alongside
each fresh measurement as `records/<Module>.setup.json`. Replay follows Lake's
source directories, including the vendored LeanTeX root. The key covers
external fixtures read during elaboration (including source-relative
`solc_import` JSON), dynamic fixture inventories and import-check sources.

A gate build still loads the plugin for the existing serial
build and fallback logic. Every listed target still needs a canonical
measurement after a plain retry. Its `build-records/` files identify rebuilt modules
and can be inspected for diagnosis. Failed attempts are retained under
`build-records/failed/` with their attempt numbers. Each new build clears
previous diagnostics before loading the observer. Only `records/` feeds comparisons, the
shared store and baseline updates. A rebuilt module without a matching
measurement costs one extra elaboration. To compare the raw build and the
gate measurement, sum column three in each directory's `<Module>.tsv`.
On a difference, the build log shows the first differing command, both rows,
raw totals and the canonical input and environment fingerprints. Use an
empty `HEARTBEATS_STORE` with a real target rebuild to see `pinned lean (compiled)`.
A cache hit reports `kept`. A fetched target has no raw build measurement.

The store key includes the route, source SHA-256 (command line numbers can
move without changing the compiled module), module and transitive import
hashes, ordered native libraries, compiler and observer bytes, toolchain
modules, full setup, effective arguments and child environment. The replay
uses placeholders for the run's setup and output locations in the key.
Probes run with the actual output path. The collector rechecks toolchain
membership, loader selections and external fixtures before accepting results.
It retains compiler directory mappings even when two aliases share files.
Cache decisions, compilation, comparison and baseline updates use the
same verified input snapshot and environment held in memory.
A changed input receipt or setup aborts collection. Local seals and shared
records are published from validated bytes after the final input check.
The Linux factory uses `ldd` and checks the ordered resolutions for Lean,
the observer and each module library again at final verification. The
library ratchet derives its portable compiler identity from the same
snapshot of compiler, toolchain, observer and loader-selected bytes as
the local key. It removes installation paths from that identity. Lean receives
only its `LEAN_*` settings, locale, home, executable and loader paths,
`LD_PRELOAD` and the observer output directory. The store key uses a
digest of this environment. Telemetry hooks are excluded. The reader
checks the same TSV bytes it consumes against a checksum bound to this key. The portable baseline
environment below remains separate. A missing, damaged or changing store record triggers a
fresh measurement, and the check fails if no complete record is available.
See `records/<Module>.inputs.json`. Earlier store
entries mixed build and recompile measurements under a single key. They
will miss automatically. Rerun `build` before using `check` on
an old run directory that lacks the current route.

For import checks, Git lists files from the checkout in the replay child
environment, including the live `HEARTBEATS_DIR`. The replay drops an
inherited `GIT_INDEX_FILE`. The collector also checks the effective index
and source directory stamps for changes during replay, then rechecks Git
membership after the stamp walk.
The key includes membership, file bytes, the classifier, the resolved
`python3` and Git paths and bytes, and Lean headers across the checkout,
vendor, `LEAN_SRC_PATH` and toolchain source trees. Directory links and
quoted components containing dots are included. This conservative scan can
invalidate a record for an unrelated header. The collector repeats it
before returning measurements. Import checks also run external programs
whose dependencies can extend beyond this inventory. Each consuming phase
recompiles these modules and neither reads nor publishes cached counts for
them.

A post-merge `write DIR` may run in another checkout. Only modules
in the current library roots have baselines. When inputs differ or records
are legacy, incomplete or unsealed, the writer measures selected modules
in a temporary directory using current keys. It leaves the original run intact.
When landing supplies only filtered records/*.tsv, their filenames alone
select modules. The refresh obtains canonical records for those names in
scratch and preserves omitted baselines. Both full and incremental refreshes
require complete coverage before writing any baseline.

The environment is part of those inputs: the toolchain by `lean --githash` and by the
sha256 of `bin/lean` and `lib/lean/lib*.so` (one name can stand for another build), for
`collect.sh` also the source of its driver, the machine, the counting options and the `LEAN_*`
variables (and `LD_PRELOAD`) other than paths and `LEAN_NUM_THREADS`. Each run writes it
to `DIR/environment.json`; `write` puts its fingerprint in a third column of each row it
writes and the environment on a `# environment FP JSON` line of that file; rows written
earlier have two columns and are compared as before. `check` compares a count only with
a baseline measured under the same environment and otherwise reports `MISMATCH`, names
the entries that differ and fails: no delta and no pass across environments (H10202).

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

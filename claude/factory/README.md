# Factory scheduler: cone conflict prediction

Two plan steps run at the same time only if

1. their **write sets** are disjoint: the files their scope globs name (globs that
   can name the same new file count as shared), plus the **generated registries**
   they will rewrite; and
2. the **reverse-import cones** of the Lean modules they edit are disjoint (each
   edited module and every module that imports one of them, transitively, in the
   import graph of `origin/master`; a generated root counts as an importer only
   when a hand-written module imports it, as the goal examples import `Solidity.Goals`).

`cone_conflict.py` implements the rule; `measure_land_conflicts.py` scores it
against the land conflicts of recent master history; `test_cone_conflict.py` tests
the rule on a throwaway repository.

## Registries

| family | files | rewritten when | grain |
|---|---|---|---|
| `roots` | `Solidity.lean`, `SolidityExamples.lean`, `SolidityControls.lean`, `SoliditySlowExamples.lean`, `Solidity/Goals.lean`, `Bridge/SolidityBridge.lean`, the Verifier/Compiler split roots | a module is added, moved or deleted | file |
| `fingerprint` | `Solidity/Controls/ImportFingerprint.lean` (one hash) | an import line changes, or a module comes or goes | file |
| `pins` | `scripts/g07-axiom-pins.json` and its fragments | a `Solidity.*` module is edited | entry |
| `modulemap` | `docs/module-map.md` and its fragments | a `Solidity.*` module is added or deleted | entry |
| `heartbeats` | `scripts/heartbeats/library/<Lib>/<Area>.tsv` (area as `ratchet.py` names it; a Controls module counts in both libraries) | a module of that area is edited | entry |

A step that edits a generator (`register.sh`, `controls-classify.py`, `fragments.sh`,
`check-axiom-pins.mjs`, the heartbeat `ratchet.py`, ...: `GENERATORS`) rewrites its
whole family and collides with every writer of it.

Grain `file` means any two writers collide (a single value, or one sorted block);
`entry` means they collide only on the same module (one fragment or row per
module, regenerated at merge). `--grain file` treats every registry as a whole
file; `--grain pins=file,...` changes one family.

## Use

```
python3 claude/factory/cone_conflict.py pair A.json B.json        # verdict and reasons
python3 claude/factory/cone_conflict.py schedule STEPS.json       # rounds of compatible steps
python3 claude/factory/cone_conflict.py write-set A.json          # what the rule sees
```

A step is `{"name", "scope": [globs], "edits"?, "adds_modules"?, "changes_imports"?}`;
see the module docstring. Options: `--rev` (graph revision, default `origin/master`),
`--registries` (families counted), `--grain`, `--no-cones`.

## Switching it on

The rule is **off by default**: the CLI always exits 0 and only reports. The factory
opts in with `--enforce` or `FACTORY_CONE_PREDICT=1`, after which a conflicting
pair (or a step list needing more than one round) exits 1. Before switching it on,
measure:

```
git fetch --shallow-since=$(date -d '-40 days' +%F) origin master   # history for 30 days + lane lives
python3 claude/factory/measure_land_conflicts.py --days 30 --json "$TMPDIR/cone-measure.json"
```

The report lists, per rule component and per variant, the share of observed
conflict pairs it would have kept apart (recall), the share of all concurrent pairs
it would have serialized, and the conflicts it misses. Keep the JSON out of the
checkout; cite the numbers in the lane result.

Limits of the measurement: past steps' leases are not in git, so a land's scope is
the set of files it changed (real globs are wider: serialization is a lower bound,
recall an upper bound for the scope part). The variants named "goal rule" are given
the land's real facts (modules added, removed, imports changed); the variant "as
deployed" gives `Step` only that scope and lets it guess, as the CLI does. A
conflict counts when `git merge-tree` reports one replaying the land merge or a
lane-side merge of master, and is pinned on every land in that merge's window that
touched the conflicted path; for generated files edited by many lands this
over-counts pairs, so read "source recall" (conflicts on paths no generator
rewrites, which someone resolves by hand) first. Build or proof breakage after a
clean merge is not counted.

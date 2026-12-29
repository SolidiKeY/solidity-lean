# Working in this repository

A dependency-free Lean 4 model of [SolKey](https://github.com/SolidiKeY/solkey).
Find code with `rg` and local imports; open the [guidance](docs/README.md) only
when a task needs it.

## Constraints

- This repository is public: no personal data, credentials, private project names or
  home paths. Local notes stay in the git-ignored `AGENTS.local.md`.
- The core stays dependency-free; optional integrations go in `Bridge/`.
- Statements, formulas, terms, states and values stay intrinsic
  ([Gate G0](docs/intrinsic.md)).
- Rules mirror SolKey taclets (names, shapes, schema variables, side conditions,
  branches) in `dl{ … }` / `tm{ … }` with printers; keep the
  [rule map](docs/lean-key-rule-map.md) and [solc deviations](docs/solc-alignment.md) current.
- Imports stay local and acyclic; the core never imports elaborators, printers or
  tactic front ends.
- Never change semantics, Source assumptions or premises to make a proof pass
  ([why](docs/audits/semantic-fidelity.md)).
- Prose never claims more than the theorem proves, and a new theorem never restates
  an existing one (`rg` first): reviews block these most.
- Never raise `maxHeartbeats`; warn before a change that may slow checking
  ([design and speed](docs/contributing.md#design-and-speed)).
- Before growing Backend, Yul or Lowering, read [size reduction](docs/audits/size-reduction.md)
  and the [direction](docs/audits/direction.md) verdict.

## Workflow

- Start: `python3 scripts/coord-tools/context-pack.py --goal GOAL SCOPE...`. Put
  independent searches and reads in one call; brief fresh agents shortly.
- Check each Lean edit with the [lean-verify skill](.agents/skills/lean-verify/SKILL.md);
  without MCP use `scripts/coord-tools/lean-mcp diag|goal|try`.
- After adding, moving or deleting a module run `scripts/coord-tools/register.sh`; never
  hand-edit generated roots or indexes ([new modules](docs/contributing.md#new-modules)).
- Before pushing, merge `origin/master` and run `bash scripts/coord-tools/gate.sh touched`
  ([checks](docs/contributing.md#checks)).
- Parallel work uses its own worktree; in a shared checkout take the
  [writer lock](docs/refactoring-progress.md#resource-bounds-and-resuming-work).
- End each milestone with read-only finder and skeptic [reviews](docs/contributing.md#reviews).

## Read when touching (paths under `Solidity/`)

| Area | Read |
|---|---|
| Calculus rules, `SortCheck/` | [rule table](.claude/rules/rule-table.md) |
| `Examples/`, `Theory/`, updates, notation | [derivations](.claude/rules/derivations.md) |
| Soundness, `Counterexamples/` | [soundness](.claude/rules/soundness.md) |
| `Typing/`, `Semantics/` | [typing](.claude/rules/typing.md) |
| Rule or closer repairs | [rule repair](docs/rule-repair.md) |
| Tactics | [tactics](docs/contributing.md#tactics) |

## Tools (`--help` or the header has usage)

| Need | Tool |
|---|---|
| Goal status | `#roadmap` in `Solidity/Examples/Goals.lean` |
| Is a goal statement false? | `scripts/refute-first/run.py GOAL` |
| Model against real solc and an EVM | `scripts/oracle-ratchet/run.mjs` |
| Duplicate theorems; near-copies in a diff | `scripts/decl-index/decl_index.py`; `scripts/coord-tools/au.py --diff BASE HEAD` |
| Verify a `.sol` file; in an agent loop | [CLI](docs/cli.md); [verify server](.agents/skills/solidity-verify-agent/SKILL.md) |

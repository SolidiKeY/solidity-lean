<!-- Generated from docs/README.d/ by scripts/coord-tools/fragments.sh; edit the fragments there, not this file. -->
# Guidance

Read the definitions, proofs, tests and script `--help` first. Keep prose only
for commands, constraints, external assumptions and decisions the code cannot supply.
Historical timings, integration reports and completed plans are in Git.

| Need | Read |
|---|---|
| Build, checks, resources and tactics | [contributing.md](contributing.md) |
| Representation constraints | [intrinsic.md](intrinsic.md) |
| Rule correspondence and semantic differences | [lean-key-rule-map.md](lean-key-rule-map.md), [solc-alignment.md](solc-alignment.md) |
| Proof notation | [calculus.md](calculus.md) |
| External assumptions and remaining scope | [options.md](options.md), [semantic-gaps.md](semantic-gaps.md) |
| Outstanding design and acceptance decisions | [coverage-plan.md](coverage-plan.md) |
| Interface design | [audits](document-index.md#guides-audits-and-performance) |
| Direction and size | [direction audit](audits/direction.md), [size reduction](audits/size-reduction.md), [deterministic tools](audits/deterministic-tools.md), [token economy](audits/token-economy.md), [kernel benchmark](audits/kernel-bench.md) |
| Find another retained document | [document-index.md](document-index.md) |

[Generated module maps](module-map.md) and some reference documents are retained
as checker inputs. They do not replace reading the source.
| [feature-work/cr-canonical-reader-contract.md](feature-work/cr-canonical-reader-contract.md) | CR canonical-reader migration contract for moving `solc_import` onto `Shared.executableReader`: pinned uint8 support witness, fixture migration dry run and existing-route row comparison, owner tickets. |

Editor lifecycle probe commands and evidence boundaries: [editor lifecycle probes](dafny-editor-lifecycle.md).

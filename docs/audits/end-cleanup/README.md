# End cleanup: the headline cone (ec1)

Measured at master `8bacf623` for `Solidity.Goals.masterIsHeadlineCone`
(`Solidity/Goals/EndCleanup.lean`). Nothing is deleted in this step.

Files:

- `cone.json` holds the roots, pinned proofs, broken imports and per-area figures of both variants.
- `outside-A.tsv` and `outside-B.tsv` list the modules outside the cone, with area and lines. A directory whose modules are all outside is one `Dir.*` row.

To regenerate, run
`python3 -B docs/audits/direction-tools/reachability/reach.py --cone --base REV`.
To check the committed copy at its pinned base, run `… --cone --check`. The cone mode
of `reach.py` reuses that tool's source snapshot, parser, lexical declaration graph and
closure, so no new tool was written. The native declgraph export needs a full
elaborated build, so it was not used.

## Method

- **Modules.** Every `.lean` file under `Solidity/`: 8,783 modules and 1,493,730 lines.
  Lines are newline counts, as in `preCutLines`, and the area is `EndCleanup.area`.
- **Roots.** These follow `Tree.Root`, assuming that every registered goal with a found
  proof is pinned (`cleanupPins` is still `none`):
  - every goal module (`isGoalModule`);
  - the home module of every proof named by a registered `@[goal]` of
    `Solidity/Goals/**` and found in the source. The lexical, namespace-aware lookup
    finds a proof for 51 of the 73 goals (50 distinct proofs, 3 of them declared in two
    modules). The other 22 goals have no declaration and are unproved.
  - Kept examples: none beyond `Solidity/Examples/Goals/**` (assumed, see below).
- **Module cone.** The import closure of the roots. This is exact over source imports
  and is the relation the goal states.
- **Declaration cone.** The lexical candidate graph of `reach.build`, seeded by every
  declaration of a kept goal module and each pinned proof. It overconnects, so it gives
  an estimate only and does not prove that a deletion is safe.
- **Variant A (compiler parked).** Areas `Backend`, `Yul` and `Lowering` are removed.
  The goals in `scripts/lean-budget/allow.json` `closure.parked_goals` (parked by the user)
  are not kept, so the 12 goal modules whose goals are all parked are dropped, together with
  their `Examples/Goals` checks. Imports from kept modules into removed modules are cut and
  listed as `broken_imports`.
- **Variant B (compiler kept).** Nothing is removed and every registered goal is kept.

## Figures

| | A: compiler parked | B: compiler kept |
|---|--:|--:|
| Modules in the cone | 1,243 | 1,779 |
| Modules outside the cone | 7,540 | 7,004 |
| **Lines removed (modules outside the cone)** | **1,146,720** | **1,066,610** |
| Lines kept | 347,010 | 427,120 |
| Declaration span lines outside the lexical cone (of 1,339,490) | 1,136,191 | 1,089,128 |
| Kept modules importing a removed module | 61 (149 imports) | 0 |
| Lines removed if the 61 modules are not reworked | 1,069,449 | 1,066,610 |

Notes on A:

- **A needs rework.** 61 kept modules still import `Backend`, `Yul` or `Lowering`, which
  keeps 69,163 compiler lines in the cone. They include `Solidity.Theorems`, which
  imports `Backend.CompilerEndpoint` and `Backend.Payments.Versioned`; the goal modules
  `Shrink`, `TotalWide`, `StructuralTotalWide`, `LoweringDiagram`, `Optimized`,
  `OpcodeEvalUniversal` and `DedupStatementsPreserved`; 63 `Examples` imports of `Backend`;
  and `Frontend` and `SolcValidation` imports of `Yul`. Without that rework, A removes only
  2,839 more lines than B.
- **Five goals are not parked but are proved inside the compiler.** These are
  `opcodeEvalUniversal`, `compilerOptimizedEndpoint`, `yulLayoutPilot`,
  `compilerStructuralTotalWide` and `compilerTotalWide` (`blockers` in `cone.json`).
  A has to park them or drop them.
- **A conflicts with `endCleanupPreserves` as stated.** That goal's `finishProofs` pin
  the seven `projectFinished` proofs, and two of them live in `Backend`:
  `compiler_endpoint_correct` and `compiler_total`. A therefore needs a goal change that
  re-points `finishProofs` to the verifier finish line (`verifierFinished` and its parts,
  proved in `Solidity.Finish`). Without that change, `endCleanupPreserves` cannot hold
  after the cut.

Both variants:

- About 156k lines of `Examples` and all of `TestSuite` lie outside the cone, because no
  kept examples are pinned.
- `endCleanupPreserves` cannot hold in B either until
  `Solidity.Correctness.Lowering.lowerLoops_correct`, also named in `finishProofs`, is
  declared. Today `lowerLoopsCorrect` is still unstated.
- `regeneration_check_sound` and `inventory_sound` are each declared twice: once under
  `Solidity/` and once in `docs/audits/AuditDataRegeneration` or
  `scripts/lean-inventory/InventorySound`. Only the copies under `Solidity/` are roots.
- The scope parser pops a whole `namespace A.B.C` at `end C`. Three lowering files do
  this; none holds a goal proof, and the figures do not depend on it.

## Lines removed per area

The table lists areas with any line outside the cone. The remaining 24 areas lose
nothing in either variant: AST, AuditData, Controls, Counterexamples, Dedup, DocLint,
Docs, ERC7201, Eqns, Hashes, Interfaces, Keccak, KeySort, LeanInventory, RevertBytes,
Scope, Secp256k1, Signature, Soundness, SpecSyntax, Theorems, Typing, Update and
WordLevel.

| Area | Lines | A: removed | B: removed | A: decls outside (lexical) | B: decls outside (lexical) |
|---|--:|--:|--:|--:|--:|
| Backend | 299,239 | 299,239 | 274,947 | 273,395 | 260,407 |
| Yul | 201,106 | 201,106 | 161,045 | 181,015 | 165,571 |
| Examples | 179,944 | 156,285 | 155,755 | 139,714 | 139,315 |
| Correctness | 147,627 | 119,935 | 119,876 | 117,639 | 117,625 |
| Lowering | 109,042 | 109,042 | 104,232 | 100,319 | 98,816 |
| Frontend | 106,417 | 87,784 | 87,784 | 85,685 | 85,678 |
| Source | 60,791 | 44,899 | 43,297 | 45,603 | 45,550 |
| Calculus | 172,962 | 42,888 | 42,888 | 75,792 | 75,792 |
| Evm | 46,377 | 19,105 | 18,478 | 26,560 | 19,271 |
| Syntax | 44,442 | 14,914 | 14,914 | 26,839 | 26,831 |
| Semantics | 30,553 | 8,645 | 8,645 | 9,624 | 9,609 |
| Tools | 16,807 | 8,119 | 8,119 | 10,197 | 10,197 |
| Optimizer | 6,035 | 6,035 | 156 | 5,432 | 259 |
| TestSuite | 4,440 | 4,440 | 4,440 | 2,197 | 2,197 |
| Corpus | 4,204 | 4,204 | 4,204 | 3,877 | 3,877 |
| Language | 5,269 | 3,997 | 3,997 | 3,893 | 3,893 |
| Roadmap | 5,323 | 3,398 | 3,398 | 3,613 | 3,607 |
| Theory | 7,558 | 2,462 | 2,462 | 3,319 | 3,315 |
| Site | 2,503 | 2,141 | 2,141 | 1,897 | 1,897 |
| Storage | 3,679 | 1,747 | 1,682 | 3,118 | 2,904 |
| Precompiles | 1,654 | 1,654 | 1,654 | 1,522 | 1,522 |
| Hash | 4,582 | 1,263 | 302 | 4,327 | 1,109 |
| Goals | 7,355 | 906 | 0 | 618 | 0 |
| Automation | 842 | 530 | 212 | 346 | 249 |
| SolcValidation | 7,691 | 502 | 502 | 4,973 | 4,973 |
| TrustSurface | 676 | 377 | 377 | 441 | 441 |
| SortCheck | 973 | 353 | 353 | 752 | 752 |
| Solkey | 244 | 244 | 244 | 170 | 170 |
| Stipend | 197 | 197 | 197 | 183 | 183 |
| TypeGraph | 147 | 147 | 147 | 130 | 130 |
| FreshNames | 144 | 144 | 144 | 102 | 102 |
| Finish | 67 | 18 | 18 | 9 | 9 |

## Decision and cut list

**`Q-EC1-COMPILER`: B now (the user's decision).** The compiler stays on master. Variant A is
revisited after the unparked compiler goals finish.

**The cut list that the removal steps take as input is `outside-B.tsv`**, measured at
`8bacf623`: 7,004 modules and 1,066,610 lines. It keeps every registered goal and the
compiler modules those goals import. Re-run
`reach.py --cone --base <the commit the removal cuts>` at each lane's base, because master
moves. The removal lane creates the archive tag `archive/full-before-end-cleanup` from the
commit it cuts, as the user decided.

**`Q-EC1-FINISH`: B (the user's decision).** `finishProofs` keeps `projectFinished`'s list,
with the undeclared `Solidity.Correctness.Lowering.lowerLoops_correct` replaced by its
declared name. That edit belongs to a goal step scoped to `Solidity/Goals/EndCleanup.lean`,
not to this measurement. The nearest declared theorem is
`Solidity.Correctness.Lowering.lowerLoopsFamily_correct : Loops.LoopFamilyCorrect`
(`Correctness/Lowering/Loops/Correct.lean:63`). It does not prove `lowerLoopsCorrect`, which
is still `Unstated` in `Goals/Loops.lean`, so that step has to confirm the name.
`endCleanupPreserves` stays blocked until the compiler proofs land.

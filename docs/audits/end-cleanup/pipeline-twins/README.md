# Pipeline and dirty-bit twins (ab8)

A worklist for ec3b: every pair of declarations that differs only by pipeline
(`Roadmap.Pipeline.legacy` / `.viaIR`) or by dirty-bit cleaning, with its size and
the record that would merge it. Measured at master `5b5b68ea`; modules that land
later are not in the list. No Lean file is changed.

## Result

| Axis | Where | Pairs | Lines, both sides | Lines, smaller side |
|---|---|--:|--:|--:|
| Pipeline | headline cone | 21 | 64 | 32 |
| Pipeline | cut-listed, not yet deleted | 354 | 2,329 | 1,152 |
| Pipeline | neither (added after the cut list) | 20 | 69 | 34 |
| Dirty bits | headline cone | 0 | 0 | 0 |
| Dirty bits | cut-listed, not yet deleted | 7 | 30 | 15 |

- **There is little to merge.** The smaller side is an upper bound on the saving, before
  the cost of the record and its two instances. In the cone that bound is 32 lines.
- **Delete the cut-listed rows; do not abstract them.** They only matter if their module
  is kept after all. The state column of [twins.tsv](twins.tsv) separates them;
  `outside` marks the third group, all in `Examples.RedTeam.Hunt` and `Examples.MutationKills`.
- **No pair of whole modules is a twin.** The scan compares all modules by content, whatever
  their names: 350 pairs share at least 60% of their renamed 10-token shingles. Only nine of
  them differ in their axis words, and those nine split by operator, value type, fixture or pin
  list (`summary.json` names them). `EntryReturnFlowIR`, `LibraryTrySourceIR` and
  `CreationTrySourceIR` already import their legacy sibling and repeat only a few controls.
- **No near-file cluster of [size-duplicates](../../size-duplicates.md) splits along
  either axis**, by the same measure.
- **The scan found no copied counterpart of `cleanDirty`.** Outside `Solidity/Yul/Layout`
  no proof was found once with and once without cleaning. The seven dirty rows are
  one `bytes1` payload with clean and with dirty padding, in `CalldataPackets.RawBytesN.Controls`.

## Files

- [twins.tsv](twins.tsv): the worklist. `kind` is `exact` when the token streams agree once
  axis words are removed, and `near` otherwise. A near pair is at least 80% similar, and
  `other_changes` lists every other change in full: an expected value, a premise, or an
  artifact name. `record` names a section below.
- [rejected.tsv](rejected.tsv): 459 pairs that look like twins and are not, with the reason.
- [skipped.tsv](skipped.tsv): twins that the cut has already removed.
- [summary.json](summary.json): totals, pinned to the measured commit.
- [twins.py](twins.py): the scanner, about a minute.

`@35` in a declaration column is an unnamed command at that line.

## Cone rows, for ec3b

| Pair | Lines | Suggested merge |
|---|--:|---|
| `Evm.TryPanicProducer`: `legacyBundle` / `viaIRBundle` | 9 / 9 | One `bundle : Pipeline → BundleKey` sharing `source` and `compilerHash`; `link` then loses its `if`. The names occur in no other module. |
| `Frontend.SolcJson.CallMetadataData`: five fixture pairs | 5 / 5 | Generated file: change `scripts/o1-call-metadata-data.py`, not the Lean text. |
| `Frontend.SolcJson.CallMetadataControls`: `legacy_pure` / `ir_pure` | 2 / 2 | Follows the fixtures. |
| `Examples.RedTeam.Source`: `AnonymousEvent` @35, `GetterIndexRevert` @37 and @39, `BaseArgOrder` @51 and @54, `ConstructorBalance` @38, `ConstructorSelfPayment` @40 and @42, `IndexedEventOrder` @41, `StructSignature` @37 | 10 / 10 | Ten one-line checks. Check both constants in one command. |
| `Source.WellFormed`: `Settings.coder_legacy` / `coder_viaIR` | 3 / 3 | Leave. They are the two equations of one match, so a merged lemma restates `Settings.coder`. |
| `Source.SemanticsExamples`: `order_*`, `modifier_twice_*`, `ctor_order_*` | 3 / 3 | Leave as they are. Each is one line and states a different observed value. |

The first and fourth rows hold most of the hand-written text that can be saved. None of
these declarations is the proof of a registered goal.

## Records

Each interface is passed as an explicit argument, as `Shrink.Geometry` and
`Generic.OwnershipInterface` are. There is no typeclass.

| Record | Pairs | Smaller side | Used by |
|---|--:|--:|---|
| `Pipeline` | 98 | 138 | Only the constant changes, so the argument `p : Roadmap.Pipeline` is enough |
| `Observed` | 73 | 325 | `Yul.Checks`, `Lowering.V07` and `ModelWidthV2` controls whose result or proof differs |
| `Operands` | 3 | 40 | `Yul.LocalU8Source`, `LocalU8Compare`, `LocalU8Expr`: the two equations of an evaluator that already takes the pipeline |
| `Placeholder` | 4 | 46 | `RecursiveRefusal.Statement` and `StatementPrimitive`, with their examples |
| `Ordered` | 44 | 160 | `Evm.Memory*` examples, `EntryReturn*`, `FunctionTypes`, `KnotStableHoist`, `AuditRepairs` |
| `Imported` | 163 | 487 | `Examples.Tactics` modules that import a legacy and a viaIR solc AST |
| `Artifact` | 10 | 22 | solc output bundles and call metadata; use the existing `BundleKey` or fixture type |
| `Payload` | 7 | 15 | `Backend.CalldataPackets.RawBytesN.Controls` |

`Imported` is a family of records: its fields are the functions that the module runs
(here those of `QuantifiedDiamond`) and any literal that differs, as in
`SelfPowerData.priorityP`.
`Operands.run` shows how a mirrored body becomes one.

```lean
/-- Same program and proof, different observed value. -/
structure Observed (α : Type) where
  pipeline : Pipeline
  expected : α

/-- Evaluation order of two operands; `order` is its own inverse. -/
structure Operands where
  pipeline : Pipeline
  order : {α : Type} → α × α → α × α

def Operands.legacy : Operands := ⟨.legacy, fun p => (p.2, p.1)⟩
def Operands.viaIR : Operands := ⟨.viaIR, fun p => p⟩

/-- One body for `compare_legacy` and `compare_viaIR`. -/
def Operands.run (o : Operands) {S ε β γ : Type} (left right : S → Except ε β × S)
    (combine : β × β → Except ε γ) (s : S) : Except ε γ × S :=
  let (first, second) := o.order (left, right)
  match first s with
  | (.error e, s) => (.error e, s)
  | (.ok x, s) =>
    let (r, s) := second s
    (r.bind fun y => combine (o.order (x, y)), s)

/-- A contract written once and run in either order. -/
structure Ordered where
  order : EvalOrder
  contract : Contract → Contract := fun C => { C with evalOrder := order }

/-- Legacy resumes a modifier body with the retained locals `L`; viaIR zeroes its return locals first. -/
structure Placeholder (S ε L : Type) where
  pipeline : Pipeline
  enter : L → S → Except ε L × S

/-- One field per imported function that the controls run. -/
structure Imported where
  contract : Contract
  count : Prog contract
  fill : Prog contract

/-- Calldata words, and the bytes of a frame holding them. -/
structure Payload where
  words : List Nat
  args : List UInt8
  frame : List UInt8 → List UInt8
```

This block was elaborated with Lean 4.24.0 against small stand-ins for `Pipeline`,
`EvalOrder`, `Contract` and `Prog`. The legacy and viaIR instances of `Operands.run`
unfold by `rfl` to the two written-out orders. No twin in the repository was
rewritten with these records, so the real savings are not measured.

## What the cut removed

The cut list is `../outside-B.tsv`, measured at `8bacf623`. Since then 385 modules
(44,748 lines) have gone, 379 of them cut-listed. Master still has 6,674 modules
under the cut list, so the cut has only partly landed. Eight twins went with it, in
`Evm.MemoryStructReferenceDefaultLiterals`, `Backend.FailurePaths.BooleanReturnControls`
and `TransientControls`; they are skipped here.

## Limits

- The comparison is lexical, and strings are compared too. A pair needs an axis word in the name or body of at least one side, and at
  least 80% similarity. Twins under unrelated names with larger changes are missed.
- Axiom pins are left out: a pin only follows its theorem. The expected output of a
  `#guard_msgs` is a comment, so it is not compared; the two outputs may differ. Commands of
  fewer than four tokens are left out too. Unnamed commands with extra tokens on one
  side are compared only within 80 lines of each other.
- The module comparison covers modules of at least 300 tokens and similar length.
- Copies inside one declaration, such as the two match arms of `LocalU8Compare.compare`,
  are not counted.
- Matching is one to one, so a member of a larger family is listed with its closest partner only.
- Two equations of one match on the pipeline count as a pair, although the function they
  describe is already shared. Pairs whose program, fixture or payload value also changes are
  rejected, even when their names match.
- `record` and the reasons in `rejected.tsv` come from hand-written tables in the script,
  by module family, after reading samples of each family. Check them again when measuring another commit.
- `cone` and `cut-listed` are import closures recomputed by `reach.py`, not proofs that
  a deletion is safe.

Some named pairs are absent because their bodies or proofs really differ:
`ScalarInitializerChildInference.Modular.args_eval_*`, `LocalOperations.uncheckedU8Add_*`,
`CallModifierExecution.placeholder_*` and the `LocalCompareHorizon` observations.

Another duplicate, not a pipeline twin: `Roadmap.Pipeline`, `Frontend.Source.Pipeline`
and `Evm.TryByteImage.Pipeline` are the same two-constructor enumeration declared three times.

## Reproduce

```sh
git fetch --depth=1 origin 8bacf6237703a2fdb2f7e9ee673498c8cb70f91d
python3 -B docs/audits/end-cleanup/pipeline-twins/twins.py --check      # the pinned commit
python3 -B docs/audits/end-cleanup/pipeline-twins/twins.py --rev HEAD   # measure again
```

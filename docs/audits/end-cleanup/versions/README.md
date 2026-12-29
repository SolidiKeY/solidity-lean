# Machine versions: which earlier theorems follow from later ones

Measured at master `74fa8043` for step `ab7-machine-versions`. No Lean file changes in
this step (see the decision at the end).

The versions are `Evm/Machine.lean` (V1, frozen by H57), `MachineV2.lean` (revert data,
returndata, call journal) and `MachineV3.lean` (byte memory, calldata). A V1 theorem can
follow from a later one through `execV2_lift` / `run_lift` / `forget_run_lift` for V2, or
`InstrV3.base_step_preserved` / `execV3_base_preserved` for V3.

`pairs.tsv` lists every pair, with files and line counts (declaration spans, without
docstrings). Pairs were found by matching names with `V2`/`V3` removed, then by reading
every theorem outside `Evm/` whose statement names a V2 or V3 machine declaration.

## Figures

| Area | Class in `pairs.tsv` | Pairs | Later lines | Earlier lines |
|---|---|--:|--:|--:|
| Evm | `follows`: `exec_append`, `run_append_ok`, `run_append_revert` | 3 | 16 | 16 |
| Evm | `follows-rfl`: `exec_nil`, `exec_cons_succ` | 2 | 3 | 3 |
| Evm | `circular`: `exec_cons_zero`, used to prove `execV2_lift` | 1 | 2 | 2 |
| Evm | `no`: four `Out.bind` laws and three loop laws | 7 | 35 | 34 |
| Backend | `transport`: the later proof already uses the earlier one | 18 | 177 | 265 |

- **V3 restates no V1 theorem.** Its laws are the two preservation lemmas and
  `OutV3.forget_ofBase`.
- **`no`.** The preservation lemmas speak about code. These laws quantify over arbitrary
  continuations or turn functions, so they would need new simulation lemmas.
- **`transport`.** All 18 are in `Backend/InternalFlow/RuntimeFrameP1V2*`. The V1 form
  does follow from the V2 form, since `run_lift` is an equation. But each V2 proof
  already goes through a V1 theorem: five general laws lift their V1 counterpart, and the
  13 controls lift a V1 control or apply one of those five. There is no second copy of the argument to delete, and reversing the direction would
  only move the V1 proof.

## What deriving the earlier forms costs

Only the 3 `follows` pairs have a proof to replace. Deriving all three from V2 was checked
in Lean, with unchanged `#print axioms`. Only `exec_append` gets shorter, from 8 proof
lines to 5. The other two are already one-line proofs.

`MachineV2` imports `Machine`, so the corollaries must sit after V2:

| Option | Lean lines | Notes |
|---|--:|---|
| Split `Machine.lean` into a core and the corollaries, inside this step's scope | **+6** | Built with `MachineV3` and `MachineV2Controls`; +643 −637, before generated files |
| Move the laws into `MachineV2.lean` | about −3 | Not built; consumers of the laws would need import changes outside this scope (18 other `Solidity` modules import `Machine` directly) |
| Keep the copies | 0 | |

Both derivations also put `MachineV2` (501 lines) under V1's consumers. Under
`Solidity`, 2,649 modules import V1 directly or indirectly, and 59 import V2. V1 is in the kept cone. V2 and
V3 are not: no goal module imports them, and no module above V2 declares a registered goal
proof (lexical lookup). `outside-B.tsv` lists all three later-version files. After a
derivation, the cut could no longer remove V2.

## Cut status

The cut has not reached these files: all of them, and the 18 Backend pairs, are still on
master. Nothing measured here was skipped as removed. If the cut removes
`outside-B.tsv`'s entries, V2, V3 and every pair above disappear with them, except where
the later `Backend/Passes/Cert/*` modules, which are not in that list, still import V2.

## Worklist for ec3b

No module found outside `Evm/Machine*.lean` has an independently proved machine-version copy to
delete. The 18 `transport` rows are for information only. `Hash/MachineV2Bridge.lean`
reproves `loopRun_of_iterN` for a second loop definition over the V1 `Machine`. That is not
a machine version, and the preservation lemmas do not apply to it.

## Decision

`Q-AB7-DERIVE`: the V1 copies stay. The coordinator answered with standing rule R11 (H314,
narrowed by H1392): additive versions beside the frozen V1 are allowed and keep every V1
body and statement; changing V1 needs its own decision. V2 and V3 already have that form,
so no Lean file changes.

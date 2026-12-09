# Ternary hoist counter floor

| Module | Purpose |
| --- | --- |
| `Correctness/Lowering/Total/Pipeline/Allocation/ElabIntervals/HoistTernary` | Counter floor for the actual ternary arm of `hoistWith`. |
| `Examples/Lowering/Total/Pipeline/Allocation/ElabIntervals/HoistTernary` | Successful allocation and speculative restoration controls, with separating callback controls. |

The export is
`Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals.hoistWith_ternary_above`.
For arbitrary `C`, `n`, `rc`, and expressions `e c a b`, it takes
`hr : HoistFloors C n rc` and `he : e.foldConst = .ok (.ternary c a b)`
and proves `Above n (hoistWith C rc e)`. `Above` quantifies over arbitrary
initial scope, context, counter and memo, and complete successful outputs.

Only `hr.hoist` and `hr.elabStmtsP` are used. They are local callback-floor
induction obligations for the allocation lane, not additional restrictions
on a request or premises of its desired whole-run theorem. The other fields
are retained to match the public arm interface. Snapshot restoration uses
`above_get` to retain the entry floor and `above_set` to restore it; it does
not require intermediate counters to increase.

The joint input is the unchanged public framework at
`63de95c529d816c2382fd896b265d562fc6da510` or its applicable landed successor.
The parent imports this leaf downstream: this leaf imports `ElabIntervals`,
so `ElabIntervals` must not import it. Whole-run induction, allocation
obligations (a)–(d), all other arms and final acceptance remain with the
original allocation lane. The leaf does not prove `lowerLoopsCorrect` or
external EVM behavior.

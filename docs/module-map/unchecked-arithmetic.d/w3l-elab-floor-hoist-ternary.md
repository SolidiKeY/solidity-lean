# Ternary hoist counter-floor controls

| Module | Purpose |
| --- | --- |
| `Examples/Lowering/Total/Pipeline/Allocation/ElabIntervals/HoistTernary` | Successful allocation and speculative restoration controls, with separating callback controls. |

The proof is supplied by the public `ElabIntervals` module through
`Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals.hoistWith_ternary_above`.
Under the existing `[FreshNames]` instance, for arbitrary `C`, `n`, `rc`,
and expressions `e c a b`, it takes
`hr : HoistFloors C n rc` and `he : e.foldConst = .ok (.ternary c a b)`
and proves `Above n (hoistWith C rc e)`. `Above` quantifies over arbitrary
initial scope, context, counter and memo, and complete successful outputs.

The actual ternary arm invokes `rc.hoist` and `rc.elabStmtsP`. Their floors
are local callback induction obligations for the allocation lane, not new
request restrictions or premises of its desired whole-run theorem. The full
`HoistFloors` record remains the public interface: in particular, its
`hoist` field supplies `∀ e, Above n (rc.hoist e)` and its `elabStmtsP`
field supplies `∀ ss, Above n (rc.elabStmtsP ss)`. Both use the same fixed
floor `n` as the leaf, including calls made after a snapshot is restored.
The controls use the producer's existing declaration directly; no second
ternary theorem or change to the `HoistFloors` interface is introduced.

Snapshot restoration uses
`above_get` to retain the entry floor and `above_set` to restore it; it does
not require intermediate counters to increase.

The controls cover successful string allocations, an application of the
public theorem with allocating callbacks, scalar-probe counter and full-memo
restoration, and a successful bad callback separating an unconditional floor
claim. The controls import the proof producer directly.

Whole-run induction, recursive callback discharge, allocation obligations
(a)–(d), all other arms, original controls and final acceptance remain with
the allocation lane. These controls do not establish `lowerLoopsCorrect` or
external EVM behavior.

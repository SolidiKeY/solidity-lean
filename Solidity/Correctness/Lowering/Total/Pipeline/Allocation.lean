import Solidity.Syntax.Elab.Values

/-! Exact allocation and memo transitions, independent of the semantic boundary.
These equations retain both state layers. They do not assert spelling safety:
that requires the protected names of each simultaneously live scope.

## Gap at the concrete contract boundary

The required conclusion is `CoverageObligations.allocation` in
`Solidity/Correctness/Lowering/Total/Contract.lean`: for every admitted request
and successful `Request.pipeline`, produce scopes satisfying the fixed
boundary's `allocations` and `SafeSpellings` for every scope. `Request.success`
includes both `SuccessfulProductionRun` and the callee-body case. None of the
three equations below proves this conclusion, constructs its complete trace,
or establishes callee-local rebinding or spelling safety for a pipeline.

The specified concrete instance is not available: in
`Solidity/Goals/Loops.lean`, `lowerLoopsCorrect` is still `Unstated`, rather
than a binding to `LowerLoopsCorrectContract` with reviewed boundary,
interpretation and decoder arguments. The permitted `elabKernelTotal`
hypothesis supplies kernel equations, not those missing specification choices.
Selecting new arguments here would change the requested target.

The existing candidate in `Solidity/Correctness/Lowering/Total/Boundary.lean`
is not a complete trace to substitute: `Allocation.trace` ignores intrinsic
parts/program and fixes one scope; `Allocation.scope` filters output names and
final locals by a counter interval. Its documented omissions include unread
raw/specification binders, transient/intrinsic allocations and memo-reused
identifiers below that interval. Separate callee/memo scopes are absent.
`FreshNames.roundTrip` does exist; a missing round-trip law is not this gap.

The gap is now witnessed under exactly `hk : Solidity.Goals.elabKernelTotal`
in `Solidity/Examples/Lowering/Total/BoundaryV2.lean`: `pipeline_run` succeeds,
while `candidate_scope_unsafe` refutes safety of this exact concrete scope.
The caller spelling `first00` and generated `first0` parse to the same identity.
`candidate_coverage_impossible` refutes coverage for every decoder. Thus this
is not merely a missing proof. The additive `Syntax/Elab/ValuesV2.lean` allocator
does not change production consumers or repair the frozen trace.

Required upstream paths are `Solidity/Goals/Loops.lean` for the reviewed goal
binding and `Solidity/Correctness/Lowering/Total/Boundary.lean` for its complete
allocation interpretation (or the prerequisite owner's replacement module).
The owner must also identify the decoder/version binding; current candidates
are in `Solidity/Correctness/Lowering/Total/Versions.lean`. These concrete choices are not supplied by the transition lemmas below.
No edit to `Contract.lean`, no additional premise, and no input
exclusion is proposed. Once that interface lands, the outstanding proof must
cover every successful pipeline at exactly that interface. -/
namespace Solidity.Correctness.Lowering.Total.Pipeline.Allocation

/-- Allocating one identifier preserves the locals and memo and advances once. -/
theorem freshCapture_run (base : String) (sc : ElabScope) (locals : ECtx)
    (next : Nat) (memo : CallMemo) :
    (((freshCapture base).run sc).run (locals, next)).run memo =
      .ok ((.fresh base next, (locals, next + 1)), memo) := rfl

/-- Memo entry records a first call, or reuses its starting counter while
retaining the caller counter in the returned entry token. -/
theorem enter_run (shared : Bool) (f : String) (selfFrame : Bool)
    (sc : ElabScope) (locals : ECtx) (next : Nat) (memo : CallMemo) :
    (((CallMemo.enter shared f selfFrame).run sc).run (locals, next)).run memo =
      if !shared then .ok (((none, next), (locals, next)), memo)
      else match Semantics.lookupBy (calleeKey f selfFrame sc) memo.starts with
        | some start => .ok (((some start, next), (locals, start)), memo)
        | none => .ok (((none, next), (locals, next)),
            { memo with starts := (calleeKey f selfFrame sc, next) :: memo.starts }) := by
  cases shared with
  | false => rfl
  | true =>
    conv => lhs; whnf
    cases h : Semantics.lookupBy (calleeKey f selfFrame sc) memo.starts <;>
      simp only [h] <;> rfl

/-- Leaving a reused body restores the caller high-water mark; a first call
keeps the body's final counter. Neither branch changes locals or memo. -/
theorem leave_run (entry : Option Nat × Nat) (sc : ElabScope) (locals : ECtx)
    (next : Nat) (memo : CallMemo) :
    (((CallMemo.leave entry).run sc).run (locals, next)).run memo =
      .ok (((), (locals, if entry.1.isSome then max next entry.2 else next)), memo) := by
  rcases entry with ⟨start, caller⟩
  cases start <;> rfl

end Solidity.Correctness.Lowering.Total.Pipeline.Allocation

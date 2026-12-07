import Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlagSites.Receipts

namespace Solidity.Examples.Lowering.Total.Pipeline.Allocation.LoopFlagSiteExamples

open Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlagSites

/-- The actual break body allocates at10 before the reserved first capture at11.
Incoming spellings are arbitrary and the protected strings include parsed aliases. -/
example (b k r : String) (sc : ElabScope) (locals : ECtx) (memo : CallMemo) :
    let flags : LoopFlags := { brk := some (FreshNames.name "brk" 10), ret := some r, inLoop := true }
    FreshNames.parse "first009" = some ("first", 9) ∧
    ((((show LowerM String from do pure (toString (← freshCapture "first"))).run flags).run sc).run
      (locals, 11)).run memo =
        .ok (((FreshNames.name "first" 11, flags), (locals, 12)), memo) ∧
    FreshNames.name "first" 11 ∉ ["first009", "brk008"] ∧
    ∀ spelling ∈ ["first009", "brk008"], FreshNames.parse spelling ≠ some ("first", 11) := by
  let outer : LoopFlags := { brk := some b, cnt := some k, ret := some r, inLoop := true }
  have succeeds : ∃ out ab final after m,
      ((((lowerLoop none (.doWhile {} [.brk] (.bool false))).run outer).run sc).run
        (locals, 10)).run memo = .ok ((((out, ab), final), after), m) := by
    rw [← Solidity.Correctness.Lowering.Total.derive_loop_eq_lowerLoop _ none _ (Nat.lt_succ_self _)]
    exact ⟨_, _, _, _, _, rfl⟩
  obtain ⟨out, ab, final, after, m, run⟩ := succeeds
  have floor : ValuesV2.nextIndex ["first009", "brk008"] 0 ≤ 10 := by decide
  obtain ⟨K, cut, body, kinds, flags, st, cache, child, ctx, sameMemo, grow, bound,
    capture, finish, parse, safe, aliases⟩ :=
    do_first_reserved none {} [.brk] (.bool false) out ab outer final sc (locals, 10)
      after memo m ["first009", "brk008"] 0 floor run
  have actualBody : ((((lowerList none [.brk]).run (entry outer)).run sc).run
      (locals, 10)).run memo =
      .ok (((([.setBool (FreshNames.name "brk" 10) true], [.brk]),
        { brk := some (FreshNames.name "brk" 10), ret := some r, inLoop := true }),
        (locals, 11)), memo) := by
    rw [← Solidity.Correctness.Lowering.Total.derive_list_eq_lowerList _ none _ (Nat.lt_succ_self _)]
    rfl
  rw [actualBody] at child
  cases child
  exact ⟨by decide, capture, safe, aliases⟩

end Solidity.Examples.Lowering.Total.Pipeline.Allocation.LoopFlagSiteExamples

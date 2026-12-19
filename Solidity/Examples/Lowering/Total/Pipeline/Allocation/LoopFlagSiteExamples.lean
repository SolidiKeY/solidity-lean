import Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlagSites.SpineReceipts
import Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlagSites.Receipts
import Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlagSites.Origins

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

/-- All branches lower statically: brk9/cnt10 and the return alias reach guard entry11.
The exit filter keeps brk9 then the held return alias, even for a false source condition. -/
example (b k r : String) (sc : ElabScope) (locals : ECtx) (memo : CallMemo) :
    let flags : LoopFlags := { brk := some (FreshNames.name "brk" 9), cnt := some (FreshNames.name "cnt" 10), ret := some r, inLoop := true }
    ((((notAny [.brk, .ret] (some (.bool false))).run flags).run sc).run (locals, 11)).run memo =
      .ok (((.binop .and (.unop .not (.name (FreshNames.name "brk" 9)))
        (.binop .and (.unop .not (.name r)) (.bool false)),
        flags), (locals, 11)), memo) ∧
    ReservedOrigin flags 11 ["brk008", "cnt007"] (FreshNames.name "brk" 9) ∧
    ReservedOrigin flags 11 ["brk008", "cnt007"] r := by
  let outer : LoopFlags := { brk := some b, cnt := some k, ret := some r, inLoop := true }
  let source := [RawStmt.ite (.bool false) [.brk] [.ite (.bool true) [.cont] [.ret none]]]
  let init := [RawStmt.declBool "init-mark" false]
  have succeeds : ∃ out ab final after m,
      ((((lowerLoop (some []) (.forLoop {} init (some (.bool false)) [] source)).run outer).run sc).run
        (locals, 9)).run memo = .ok ((((out, ab), final), after), m) := by
    dsimp only [init, source]
    rw [← Solidity.Correctness.Lowering.Total.derive_loop_eq_lowerLoop _ (some []) _ (Nat.lt_succ_self _)]
    exact ⟨_, _, _, _, _, rfl⟩
  obtain ⟨out, ab, final, after, m, run⟩ := succeeds
  obtain ⟨body, kinds, flags, st, cache, child, ctx, sameMemo, grow, bound, emptyCase, guardCase⟩ :=
    for_condition_reserved (some []) {} init source (.bool false) out ab outer final sc (locals, 9)
      after memo m ["brk008", "cnt007"] 0 (by change ValuesV2.nextIndex ["brk008", "cnt007"] 0 ≤ 9; decide) run
  have actualBody : ((((lowerList (some []) source).run (entry outer)).run sc).run (locals, 9)).run memo =
      .ok (((([.ite (.bool false) [.setBool (FreshNames.name "brk" 9) true]
        [.ite (.bool true) [.setBool (FreshNames.name "cnt" 10) true]
          [.block [.setBool r true]]]], [.brk, .cnt, .ret]),
        { brk := some (FreshNames.name "brk" 9), cnt := some (FreshNames.name "cnt" 10),
          ret := some r, inLoop := true }), (locals, 11)), memo) := by
    dsimp only [source]
    rw [← Solidity.Correctness.Lowering.Total.derive_list_eq_lowerList _ (some []) _ (Nat.lt_succ_self _)]
    rfl
  rw [actualBody] at child
  cases child
  obtain ⟨K, cut, detail⟩ := guardCase rfl
  dsimp only [orderedNames, selectStep, selected, RawExpr.andAll] at detail
  exact ⟨detail.1, detail.2.2.2.1 _ (by simp [orderedNames, selectStep, selected]), detail.2.2.2.1 _ (by simp [orderedNames, selectStep, selected])⟩

/-- An arbitrary held return spelling may itself be protected; reuse is not freshness. -/
example [FreshNames] (alias : String) (sc : ElabScope) (locals : ECtx) (memo : CallMemo) :
    let n := ValuesV2.nextIndex [alias] 0
    let flags : LoopFlags := { ret := some alias, inLoop := true }
    ((((notAny [.ret] (some (.name "condition"))).run flags).run sc).run (locals, n)).run memo =
      .ok (((.binop .and (.unop .not (.name alias)) (.name "condition"), flags), (locals, n)), memo) ∧
    ReservedOrigin flags n [alias] alias := by
  let n := ValuesV2.nextIndex [alias] 0
  let outer : LoopFlags := { brk := some "caller-break", cnt := some "caller-continue", ret := some alias, inLoop := true }
  have succeeds : ∃ out ab final after m,
      ((((lowerLoop (some []) (.forLoop {} [] (some (.name "condition")) [] [.ret none])).run
        outer).run sc).run (locals, n)).run memo = .ok ((((out, ab), final), after), m) := by
    rw [← Solidity.Correctness.Lowering.Total.derive_loop_eq_lowerLoop _ (some []) _ (Nat.lt_succ_self _)]
    exact ⟨_, _, _, _, _, rfl⟩
  obtain ⟨out, ab, final, after, m, run⟩ := succeeds
  obtain ⟨body, kinds, flags, st, cache, child, ctx, sameMemo, grow, bound, emptyCase, guardCase⟩ :=
    for_condition_reserved (some []) {} [] [.ret none] (.name "condition") out ab outer final sc
      (locals, n) after memo m [alias] 0 (Nat.le_refl _) run
  have actualBody : ((((lowerList (some []) [.ret none]).run (entry outer)).run sc).run
      (locals, n)).run memo =
      .ok (((([.block [.setBool alias true]], [.ret]),
        { ret := some alias, inLoop := true }), (locals, n)), memo) := by
    rw [← Solidity.Correctness.Lowering.Total.derive_list_eq_lowerList _ (some []) _ (Nat.lt_succ_self _)]
    rfl
  rw [actualBody] at child
  cases child
  obtain ⟨K, cut, detail⟩ := guardCase rfl
  dsimp only [orderedNames, selectStep, selected, RawExpr.andAll] at detail
  exact ⟨detail.1, detail.2.2.2.1 _ (by simp [orderedNames, selectStep, selected])⟩

/-- A continue-only body advances its own counter, then the empty-exit branch restores callers. -/
example (b k r : String) (sc : ElabScope) (locals : ECtx) (memo : CallMemo) :
    let outer : LoopFlags := { brk := some b, cnt := some k, ret := some r, inLoop := true }
    ∃ out, ((((lowerLoop none (.forLoop {} [] (some (.bool true)) [] [.cont])).run outer).run
      sc).run (locals, 13)).run memo = .ok ((((out, []), outer), (locals, 14)), memo) := by
  let outer : LoopFlags := { brk := some b, cnt := some k, ret := some r, inLoop := true }
  have succeeds : ∃ out ab final after m,
      ((((lowerLoop none (.forLoop {} [] (some (.bool true)) [] [.cont])).run outer).run sc).run
        (locals, 13)).run memo = .ok ((((out, ab), final), after), m) := by
    rw [← Solidity.Correctness.Lowering.Total.derive_loop_eq_lowerLoop _ none _ (Nat.lt_succ_self _)]
    exact ⟨_, _, _, _, _, rfl⟩
  obtain ⟨out, ab, final, after, m, run⟩ := succeeds
  obtain ⟨body, kinds, flags, st, cache, child, ctx, sameMemo, grow, bound, emptyCase, guardCase⟩ :=
    for_condition_reserved none {} [] [.cont] (.bool true) out ab outer final sc (locals, 13)
      after memo m [] 0 (Nat.zero_le _) run
  have actualBody : ((((lowerList none [.cont]).run (entry outer)).run sc).run (locals, 13)).run memo =
      .ok (((([.setBool (FreshNames.name "cnt" 13) true], [.cnt]),
        { cnt := some (FreshNames.name "cnt" 13), ret := some r, inLoop := true }), (locals, 14)), memo) := by
    rw [← Solidity.Correctness.Lowering.Total.derive_list_eq_lowerList _ none _ (Nat.lt_succ_self _)]
    rfl
  rw [actualBody] at child
  cases child
  obtain ⟨rfl, hf, rfl, rfl⟩ := emptyCase rfl
  refine ⟨out, ?_⟩
  simpa only [hf] using run

/-- The first bare pass allocates twice; duplicate brk and the second pass are reuses. -/
example [FreshNames] (alias : String) (c : RawExpr) (sc : ElabScope) (locals : ECtx) (memo : CallMemo) :
    let nb : RawExpr := .unop .not (.name (FreshNames.name "brk" 5))
    let nk : RawExpr := .unop .not (.name alias)
    let nr : RawExpr := .unop .not (.name (FreshNames.name "ret" 6))
    ((((do let a ← notAny [.brk, .cnt, .brk, .ret]
           let b ← notAny [.brk, .cnt, .brk, .ret] (some c)
           pure (a, b) : LowerM (RawExpr × RawExpr)).run
      { cnt := some alias, inLoop := false }).run sc).run (locals, 5)).run memo =
      .ok (((((.binop .and nb (.binop .and nk (.binop .and nb nr))),
        .binop .and nb (.binop .and nk (.binop .and nb (.binop .and nr c)))),
        { brk := some (FreshNames.name "brk" 5), cnt := some alias,
          ret := some (FreshNames.name "ret" 6), inLoop := false }), (locals, 7)), memo) := by
  exact notAny_twice [.brk, .cnt, .brk, .ret] _ c sc locals 5 memo

/-- Explicit calls to both empty guard forms preserve every incoming state component. -/
example [FreshNames] (flags : LoopFlags) (c : RawExpr) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo) :
    ((((do let a ← notAny []; let b ← notAny [] (some c)
           pure (a, b) : LowerM (RawExpr × RawExpr)).run flags).run sc).run st).run memo =
      .ok ((((RawExpr.bool true, c), flags), st), memo) :=
  notAny_twice [] flags c sc st.1 st.2 memo

/-- The actual nonempty update and condition read the same break/return spellings. -/
example (b k r : String) (sc : ElabScope) (locals : ECtx) (memo : CallMemo) :
    let flags : LoopFlags := { brk := some (FreshNames.name "brk" 5), ret := some r, inLoop := true }
    let nb : RawExpr := .unop .not (.name (FreshNames.name "brk" 5))
    let nr : RawExpr := .unop .not (.name r)
    ((((do let a ← notAny [.brk, .ret]
           let b ← notAny [.brk, .ret] (some (.name "condition"))
           pure (a, b) : LowerM (RawExpr × RawExpr)).run flags).run sc).run (locals, 6)).run memo =
      .ok (((((.binop .and nb nr), .binop .and nb (.binop .and nr (.name "condition"))),
        flags), (locals, 6)), memo) ∧
    ReservedOrigin flags 6 ["brk004", "ret003"] (FreshNames.name "brk" 5) ∧
    ReservedOrigin flags 6 ["brk004", "ret003"] r := by
  let outer : LoopFlags := { brk := some b, cnt := some k, ret := some r, inLoop := true }
  let source := [RawStmt.ite (.bool false) [.brk] [.ret none]]
  let update := RawStmt.setBool "tick" true
  have succeeds : ∃ out ab final after m,
      ((((lowerLoop (some []) (.forLoop {} [] (some (.name "condition")) [update] source)).run
        outer).run sc).run (locals, 5)).run memo = .ok ((((out, ab), final), after), m) := by
    dsimp only [source, update]
    rw [← Solidity.Correctness.Lowering.Total.derive_loop_eq_lowerLoop _ (some []) _ (Nat.lt_succ_self _)]
    exact ⟨_, _, _, _, _, rfl⟩
  obtain ⟨out, ab, final, after, m, run⟩ := succeeds
  obtain ⟨body, kinds, flags, st, cache, child, ctx, sameMemo, grow, bound, guardCase⟩ :=
    for_update_guards_reserved (some []) {} [] source update [] (.name "condition") out ab
      outer final sc (locals, 5) after memo m ["brk004", "ret003"] 0
      (by change ValuesV2.nextIndex ["brk004", "ret003"] 0 ≤ 5; decide) run
  have actualBody : ((((lowerList (some []) source).run (entry outer)).run sc).run (locals, 5)).run memo =
      .ok (((([.ite (.bool false) [.setBool (FreshNames.name "brk" 5) true]
        [.block [.setBool r true]]], [.brk, .ret]),
        { brk := some (FreshNames.name "brk" 5), ret := some r, inLoop := true }), (locals, 6)), memo) := by
    dsimp only [source]
    rw [← Solidity.Correctness.Lowering.Total.derive_list_eq_lowerList _ (some []) _ (Nat.lt_succ_self _)]
    rfl
  rw [actualBody] at child
  cases child
  obtain ⟨K, cut, detail⟩ := guardCase rfl
  dsimp only [orderedNames, selectStep, selected, RawExpr.andAll] at detail
  exact ⟨detail.1, detail.2.2.2.1 _ (by simp [orderedNames, selectStep, selected]),
    detail.2.2.2.1 _ (by simp [orderedNames, selectStep, selected])⟩

/-- A missing for condition still allocates the real continue flag and restores the caller. -/
example [FreshNames] (sc : ElabScope) (locals : ECtx) (n : Nat) (memo : CallMemo) :
    ∃ out, ((((lowerLoop none (.forLoop {} [] none [] [.cont])).run {}).run sc).run
      (locals, n)).run memo = .ok ((((out, []), ({} : LoopFlags)), (locals, n + 1)), memo) := by
  rw [for_default_condition]
  rw [← Solidity.Correctness.Lowering.Total.derive_loop_eq_lowerLoop _ none _ (Nat.lt_succ_self _)]
  exact ⟨_, rfl⟩

/-- Actual static break/continue/return branches reach the do-condition after first7.
The condition reads brk5 then the arbitrary held return alias, retaining cnt6. -/
example (b k r : String) (sc : ElabScope) (locals : ECtx) (memo : CallMemo) :
    let flags : LoopFlags := { brk := some (FreshNames.name "brk" 5), cnt := some (FreshNames.name "cnt" 6), ret := some r, inLoop := true }
    let c := RawExpr.binop .or (.name (FreshNames.name "first" 7)) (.name "condition")
    ((((notAny [.brk, .ret] (some c)).run flags).run sc).run (locals, 8)).run memo =
      .ok (((RawExpr.binop .and (.unop .not (.name (FreshNames.name "brk" 5)))
        (.binop .and (.unop .not (.name r)) c), flags), (locals, 8)), memo) ∧
    FreshNames.name "first" 7 ∉ ["first004", "brk003", "ret002"] ∧
    ReservedOrigin flags 8 ["first004", "brk003", "ret002"] r := by
  let outer : LoopFlags := { brk := some b, cnt := some k, ret := some r, inLoop := true }
  let source := [RawStmt.ite (.bool false) [.brk] [.ite (.bool false) [.cont] [.ret none]]]
  have succeeds : ∃ out ab final after m,
      ((((lowerLoop (some []) (.doWhile {} source (.name "condition"))).run outer).run sc).run
        (locals, 5)).run memo = .ok ((((out, ab), final), after), m) := by
    dsimp only [source]
    rw [← Solidity.Correctness.Lowering.Total.derive_loop_eq_lowerLoop _ (some []) _ (Nat.lt_succ_self _)]
    exact ⟨_, _, _, _, _, rfl⟩
  obtain ⟨out, ab, final, after, m, run⟩ := succeeds
  obtain ⟨body, kinds, flags, st, cache, child, ctx, sameMemo, grow, floor, noExits, guardCase⟩ :=
    do_condition_reserved (some []) {} source (.name "condition") out ab outer final sc
      (locals, 5) after memo m ["first004", "brk003", "ret002"] 0
      (by change ValuesV2.nextIndex ["first004", "brk003", "ret002"] 0 ≤ 5; decide) run
  have actualBody : ((((lowerList (some []) source).run (entry outer)).run sc).run
      (locals, 5)).run memo =
      .ok (((([.ite (.bool false) [.setBool (FreshNames.name "brk" 5) true]
        [.ite (.bool false) [.setBool (FreshNames.name "cnt" 6) true] [.block [.setBool r true]]]],
        [.brk, .cnt, .ret]), { brk := some (FreshNames.name "brk" 5), cnt := some (FreshNames.name "cnt" 6), ret := some r, inLoop := true }),
        (locals, 7)), memo) := by
    dsimp only [source]
    rw [← Solidity.Correctness.Lowering.Total.derive_list_eq_lowerList _ (some []) _ (Nat.lt_succ_self _)]
    rfl
  rw [actualBody] at child
  cases child
  obtain ⟨K, cut, detail⟩ := guardCase rfl
  dsimp only [orderedNames, selectStep, selected, RawExpr.andAll] at detail
  exact ⟨detail.2.1, detail.2.2.2.2.1, Or.inl ⟨.ret, rfl⟩⟩

/-- Continue-only metadata skips the guard but still captures first10 and restores aliases. -/
example (b k r : String) (sc : ElabScope) (locals : ECtx) (memo : CallMemo) :
    let outer : LoopFlags := { brk := some b, cnt := some k, ret := some r, inLoop := true }
    ∃ out, ((((lowerLoop none (.doWhile {} [.cont] (.bool false))).run outer).run sc).run
      (locals, 9)).run memo = .ok ((((out, []), outer), (locals, 11)), memo) := by
  dsimp only
  let outer : LoopFlags := { brk := some b, cnt := some k, ret := some r, inLoop := true }
  have succeeds : ∃ out ab final after m,
      ((((lowerLoop none (.doWhile {} [.cont] (.bool false))).run outer).run sc).run
        (locals, 9)).run memo = .ok ((((out, ab), final), after), m) := by
    rw [← Solidity.Correctness.Lowering.Total.derive_loop_eq_lowerLoop _ none _ (Nat.lt_succ_self _)]
    exact ⟨_, _, _, _, _, rfl⟩
  obtain ⟨out, ab, final, after, m, run⟩ := succeeds
  obtain ⟨body, kinds, flags, st, cache, child, ctx, sameMemo, grow, floor, noExits, guardCase⟩ :=
    do_condition_reserved none {} [.cont] (.bool false) out ab outer final sc (locals, 9)
      after memo m [] 0 (by change 0 ≤ 9; decide) run
  have actualBody : ((((lowerList none [.cont]).run (entry outer)).run sc).run
      (locals, 9)).run memo =
      .ok (((([.setBool (FreshNames.name "cnt" 9) true], [.cnt]),
        { cnt := some (FreshNames.name "cnt" 9), ret := some r, inLoop := true }),
        (locals, 10)), memo) := by
    rw [← Solidity.Correctness.Lowering.Total.derive_list_eq_lowerList _ none _ (Nat.lt_succ_self _)]
    rfl
  rw [actualBody] at child
  cases child
  obtain ⟨rfl, rfl, rfl, rfl⟩ := noExits rfl
  exact ⟨out, run⟩

/-- A fresh post-first guard allocates brk21, reuses it on a duplicate, and preserves a held alias. -/
example (r : String) (sc : ElabScope) (locals : ECtx) (memo : CallMemo) :
    let flags : LoopFlags := { ret := some r, inLoop := true }
    let c := RawExpr.binop .or (.name (FreshNames.name "first" 20)) (.bool false)
    ((((do let first ← (show LowerM Var from freshCapture "first")
           notAny [.brk, .brk, .ret] (some (.binop .or (.name (toString first)) (.bool false)))
           : LowerM RawExpr).run flags).run sc).run (locals, 20)).run memo =
      .ok (((RawExpr.andAll [(.unop .not (.name (FreshNames.name "brk" 21))),
        (.unop .not (.name (FreshNames.name "brk" 21))), (.unop .not (.name r))] c,
        { flags with brk := some (FreshNames.name "brk" 21) }), (locals, 22)), memo) := by
  dsimp only
  rw [run_bind_ok (show LowerM Var from freshCapture "first") _ _ _ sc
    (locals, 20) (locals, 21) memo memo (.fresh "first" 20) rfl]
  exact notAny_ordered_condition [.brk, .brk, .ret] _ _ sc locals 21 memo

/-- The actual tail allocates cnt10 before the head's guard reads brk9 at counter11. -/
example (r : String) (sc : ElabScope) (locals : ECtx) (memo : CallMemo) :
    let next : LoopFlags := { brk := some (FreshNames.name "brk" 9), cnt := some (FreshNames.name "cnt" 10), ret := some r, inLoop := true }
    ((((notAny [.brk]).run next).run sc).run (locals, 11)).run memo =
      .ok (((RawExpr.unop .not (.name (FreshNames.name "brk" 9)), next), (locals, 11)), memo) ∧
    ReservedOrigin next 11 ["brk008", "cnt007"] (FreshNames.name "brk" 9) := by
  let fl : LoopFlags := { ret := some r, inLoop := true }
  let input := [RawStmt.block [.brk], .block [.cont]]
  have succeeds : ∃ out ab final after m,
      ((((lowerList none input).run fl).run sc).run (locals, 9)).run memo =
        .ok ((((out, ab), final), after), m) := by
    rw [← Solidity.Correctness.Lowering.Total.derive_list_eq_lowerList _ none input (Nat.lt_succ_self _)]
    exact ⟨_, _, _, _, _, rfl⟩
  obtain ⟨out, ab, final, after, m, run⟩ := succeeds
  obtain ⟨head, ah, mid, st, cache, headRun, ctx, sameMemo, grow, floor, tailCase⟩ :=
    list_success_guard_reserved none (.block [.brk]) [.block [.cont]] out ab fl final sc
      (locals, 9) after memo m ["brk008", "cnt007"] 0
      (by change ValuesV2.nextIndex ["brk008", "cnt007"] 0 ≤ 9; decide) run
  have actualHead : ((((lowerStmt none (.block [.brk])).run fl).run sc).run (locals, 9)).run memo =
      .ok ((((.block [.setBool (FreshNames.name "brk" 9) true], [.brk]),
        { brk := some (FreshNames.name "brk" 9), ret := some r, inLoop := true }), (locals, 10)), memo) := by
    rw [← Solidity.Correctness.Lowering.Total.derive_stmt_eq_lowerStmt _ none _ (Nat.lt_succ_self _)]
    rfl
  rw [actualHead] at headRun
  cases headRun
  obtain ⟨tail, other, next, st2, m2, tailRun, ctx2, cache2, grow2, floor2, guardCase⟩ :=
    tailCase rfl rfl
  have actualTail : ((((lowerList none [.block [.cont]]).run
      { brk := some (FreshNames.name "brk" 9), ret := some r, inLoop := true }).run sc).run
      (locals, 10)).run memo =
      .ok (((([.block [.setBool (FreshNames.name "cnt" 10) true]], [.cnt]),
        { brk := some (FreshNames.name "brk" 9), cnt := some (FreshNames.name "cnt" 10),
          ret := some r, inLoop := true }), (locals, 11)), memo) := by
    rw [← Solidity.Correctness.Lowering.Total.derive_list_eq_lowerList _ none _ (Nat.lt_succ_self _)]
    rfl
  rw [actualTail] at tailRun
  cases tailRun
  have detail := guardCase rfl
  exact ⟨detail.1, Or.inl ⟨.brk, rfl⟩⟩

/-- An arbitrary held break alias is read after the actual quiet tail, without allocation. -/
example [FreshNames] (b r : String) (sc : ElabScope) (locals : ECtx) (n : Nat) (memo : CallMemo) :
    let fl : LoopFlags := { brk := some b, ret := some r, inLoop := true }
    ∃ out ab, ((((lowerList none [.block [.brk], .setBool "tick" true]).run fl).run sc).run
      (locals, n)).run memo = .ok ((((out, ab), fl), (locals, n)), memo) ∧
      ((((notAny [.brk]).run fl).run sc).run (locals, n)).run memo =
        .ok (((.unop .not (.name b), fl), (locals, n)), memo) := by
  let fl : LoopFlags := { brk := some b, ret := some r, inLoop := true }
  have run : ∃ out ab, ((((lowerList none [.block [.brk], .setBool "tick" true]).run fl).run
      sc).run (locals, n)).run memo = .ok ((((out, ab), fl), (locals, n)), memo) := by
    rw [← Solidity.Correctness.Lowering.Total.derive_list_eq_lowerList _ none _ (Nat.lt_succ_self _)]
    exact ⟨_, _, rfl⟩
  obtain ⟨out, ab, parent⟩ := run
  refine ⟨out, ab, parent, ?_⟩
  obtain ⟨head, ah, mid, st, cache, headRun, ctx, sameMemo, grow, floor, tailCase⟩ :=
    list_success_guard_reserved none (.block [.brk]) [.setBool "tick" true] out ab fl fl sc
      (locals, n) (locals, n) memo memo [] 0 (Nat.zero_le _) parent
  have actualHead : ((((lowerStmt none (.block [.brk])).run fl).run sc).run (locals, n)).run memo =
      .ok ((((.block [.setBool b true], [.brk]), fl), (locals, n)), memo) := by
    rw [← Solidity.Correctness.Lowering.Total.derive_stmt_eq_lowerStmt _ none _ (Nat.lt_succ_self _)]
    rfl
  rw [actualHead] at headRun
  cases headRun
  obtain ⟨tail, other, next, st2, m2, tailRun, ctx2, cache2, grow2, floor2, guardCase⟩ :=
    tailCase rfl rfl
  have actualTail : ((((lowerList none [.setBool "tick" true]).run fl).run sc).run (locals, n)).run memo =
      .ok (((([.setBool "tick" true], []), fl), (locals, n)), memo) := by
    rw [← Solidity.Correctness.Lowering.Total.derive_list_eq_lowerList _ none _ (Nat.lt_succ_self _)]
    rfl
  rw [actualTail] at tailRun
  cases tailRun
  exact (guardCase rfl).1

/-- The actual reserved entry and its extracted empty-flag body share the computed floor. -/
example (sc : ElabScope) (locals : ECtx) (memo : CallMemo) :
    let names := Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags.protectedNames ["brk009", "first004"] sc locals
    let n := ValuesV2.nextIndex names 0
    ∃ out kinds flags,
      (((Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags.lowerWithReservedFlags ["brk009", "first004"] none
        [.loop {} (.bool true) [.brk]]).run sc).run (locals, 0)).run memo =
        .ok ((out, (locals, n + 1)), memo) ∧
      ((((lowerList none [.loop {} (.bool true) [.brk]]).run {}).run sc).run (locals, n)).run memo =
        .ok ((((out, kinds), flags), (locals, n + 1)), memo) ∧ n ≤ n + 1 := by
  let n := ValuesV2.nextIndex (Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags.protectedNames ["brk009", "first004"] sc locals) 0
  have succeeds : ∃ out,
      (((Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags.lowerWithReservedFlags ["brk009", "first004"] none
        [.loop {} (.bool true) [.brk]]).run sc).run (locals, 0)).run memo =
        .ok ((out, (locals, n + 1)), memo) := by
    rw [Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags.lowerWithReservedFlags_run, lowerLoops_empty,
      ← Solidity.Correctness.Lowering.Total.derive_list_eq_lowerList _ none _ (Nat.lt_succ_self _)]
    exact ⟨_, rfl⟩
  obtain ⟨out, run⟩ := succeeds
  obtain ⟨kinds, flags, child, ctx, floor, cache⟩ := reserved_entry_receipt
    ["brk009", "first004"] none [.loop {} (.bool true) [.brk]] out sc locals 0 memo memo
      (locals, n + 1) run
  exact ⟨out, kinds, flags, run, child, floor⟩

open Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlagSites.Origins

/-- Root provenance includes both actual allocating prefixes and a protected arbitrary held alias. -/
example (r : String) (sc : ElabScope) (locals : ECtx) (memo : CallMemo) :
    let names := [r, "brk008", "cnt007"]
    let n := ValuesV2.nextIndex names 9
    let initial : LoopFlags := { ret := some r, inLoop := true }
    ReservedOrigin initial n names (FreshNames.name "brk" n) ∧
      ReservedOrigin initial n names (FreshNames.name "cnt" (n + 1)) ∧
      ReservedOrigin initial n names r := by
  let names := [r, "brk008", "cnt007"]
  let n := ValuesV2.nextIndex names 9
  let initial : LoopFlags := { ret := some r, inLoop := true }
  let final : LoopFlags := { brk := some (FreshNames.name "brk" n), cnt := some (FreshNames.name "cnt" (n + 1)), ret := some r, inLoop := true }
  have succeeds : ∃ out ab, ((((lowerList none [.block [.brk], .block [.cont]]).run initial).run
      sc).run (locals, n)).run memo = .ok ((((out, ab), final), (locals, n + 2)), memo) := by
    rw [← Solidity.Correctness.Lowering.Total.derive_list_eq_lowerList _ none _ (Nat.lt_succ_self _)]
    exact ⟨_, _, rfl⟩
  obtain ⟨out, ab, run⟩ := succeeds
  have provenance := guard_after_list_slot_origins_v2 none _ out ab [.brk, .cnt, .brk, .ret]
    initial final sc (locals, n) (locals, n + 2) memo memo names 9 (Nat.le_refl _) run
  dsimp only [orderedNames, selectStep, selected] at provenance
  have origin := provenance.2
  exact ⟨origin .brk _ rfl, origin .cnt _ rfl, origin .ret _ rfl⟩

/-- The universal statement theorem preserves held noncanonical spellings without a freshness premise. -/
example (b r : String) (sc : ElabScope) (locals : ECtx) (memo : CallMemo) :
    let names := [b, r]
    let n := ValuesV2.nextIndex names 0
    let initial : LoopFlags := { brk := some b, ret := some r, inLoop := true }
    ReservedOrigin initial n names b ∧ ReservedOrigin initial n names r := by
  let names := [b, r]
  let n := ValuesV2.nextIndex names 0
  let initial : LoopFlags := { brk := some b, ret := some r, inLoop := true }
  have run : ((((lowerStmt none (.block [.brk])).run initial).run sc).run (locals, n)).run memo =
      .ok ((((.block [.setBool b true], [.brk]), initial), (locals, n)), memo) := by
    rw [← Solidity.Correctness.Lowering.Total.derive_stmt_eq_lowerStmt _ none _ (Nat.lt_succ_self _)]
    rfl
  have origin := lowerStmt_slot_origins_v2 none _ _ [.brk] initial initial sc (locals, n)
    (locals, n) memo memo names 0 (Nat.le_refl _) run
  exact ⟨origin .brk _ rfl, origin .ret _ rfl⟩

/-- A nested do-return allocates ret at n, captures first at n+1 and restores caller break/continue aliases. -/
example (b k : String) (sc : ElabScope) (locals : ECtx) (memo : CallMemo) :
    let names := [b, k, "ret009", "first008"]
    let n := ValuesV2.nextIndex names 0
    let initial : LoopFlags := { brk := some b, cnt := some k, inLoop := true }
    ReservedOrigin initial n names (FreshNames.name "ret" n) ∧ ReservedOrigin initial n names b := by
  let names := [b, k, "ret009", "first008"]
  let n := ValuesV2.nextIndex names 0
  let initial : LoopFlags := { brk := some b, cnt := some k, inLoop := true }
  let final := { initial with ret := some (FreshNames.name "ret" n) }
  have succeeds : ∃ out ab, ((((lowerLoop (some []) (.doWhile {} [.ret none] (.bool false))).run
      initial).run sc).run (locals, n)).run memo = .ok ((((out, ab), final), (locals, n + 2)), memo) := by
    rw [← Solidity.Correctness.Lowering.Total.derive_loop_eq_lowerLoop _ (some []) _ (Nat.lt_succ_self _)]
    exact ⟨_, _, rfl⟩
  obtain ⟨out, ab, run⟩ := succeeds
  have origin := lowerLoop_slot_origins_v2 (some []) _ out ab initial final sc (locals, n)
    (locals, n + 2) memo memo names 0 (Nat.le_refl _) run
  exact ⟨origin .ret _ rfl, origin .brk _ rfl⟩

/-- Empty production bodies still thread arbitrary scope, locals and memo into
an ordered guard traversal at the computed protected-name floor. -/
theorem empty_body_guard_threading [FreshNames] (rs : Option (List String)) (outer : LoopFlags) (ks : List Abrupt)
    (sc : ElabScope) (locals : ECtx) (memo : CallMemo) (extra : List String) (start : Nat) :
    let n := ValuesV2.nextIndex (Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags.protectedNames extra sc locals) start
    let (xs, final, last) := orderedNames ks (entry outer) n
    ((((do let _ ← lowerList rs []
           ks.mapM fun k => do pure (RawExpr.unop .not (.name (← LoopFlags.flag k))) :
         LowerM (List RawExpr)).run (entry outer)).run sc).run (locals, n)).run memo =
      .ok (((xs.map (fun x => RawExpr.unop .not (.name x)), final), (locals, last)), memo) := by
  let n := ValuesV2.nextIndex (Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags.protectedNames extra sc locals) start
  have run : ((((lowerList rs []).run (entry outer)).run sc).run (locals, n)).run memo =
      .ok (((([], []), entry outer), (locals, n)), memo) := by
    rw [← Solidity.Correctness.Lowering.Total.derive_list_eq_lowerList _ rs [] (Nat.lt_succ_self _)]
    rfl
  have receipt := entry_body_guard_receipt rs [] [] [] ks outer (entry outer) sc locals memo
    (locals, n) memo extra start run
  exact receipt.2.2.2.1

/-- A real break body allocates once, duplicate break visits reuse it, and an
arbitrary held return spelling survives before a fresh continue visit. -/
theorem break_duplicate_guard_threading [FreshNames] (alias : String) (sc : ElabScope) (locals : ECtx) (memo : CallMemo)
    (extra : List String) (start : Nat) :
    let n := ValuesV2.nextIndex (Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags.protectedNames extra sc locals) start
    let outer : LoopFlags := { ret := some alias, inLoop := true }
    let final : LoopFlags :=
      { brk := some (FreshNames.name "brk" n), cnt := some (FreshNames.name "cnt" (n + 1)),
        ret := some alias, inLoop := true }
    ((((do let _ ← lowerList none [.brk]
           let _ ← [.brk, .brk, .ret].mapM fun j =>
             do pure (RawExpr.unop .not (.name (← LoopFlags.flag j)))
           LoopFlags.flag .cnt : LowerM String).run (entry outer)).run sc).run
        (locals, n)).run memo =
      .ok (((FreshNames.name "cnt" (n + 1), final), (locals, n + 1 + 1)), memo) := by
  let n := ValuesV2.nextIndex (Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags.protectedNames extra sc locals) start
  let outer : LoopFlags := { ret := some alias, inLoop := true }
  let bodyfl : LoopFlags :=
    { brk := some (FreshNames.name "brk" n), ret := some alias, inLoop := true }
  have run : ((((lowerList none [.brk]).run (entry outer)).run sc).run (locals, n)).run memo =
      .ok (((([.setBool (FreshNames.name "brk" n) true], [.brk]), bodyfl), (locals, n + 1)), memo) := by
    rw [← Solidity.Correctness.Lowering.Total.derive_list_eq_lowerList _ none _ (Nat.lt_succ_self _)]
    rfl
  have receipt := entry_body_guard_receipt none [.brk] _ [.brk] [.brk] outer bodyfl sc locals memo
    (locals, n + 1) memo extra start run
  have fresh := receipt.2.2.2.2.2.2.2 [.brk, .brk, .ret] .cnt
  exact (fresh rfl).1

/-- After a real break body, the complete ordered guard allocates continue fresh,
reuses the body break, keeps an arbitrary held return spelling and revisits continue. -/
theorem mixed_guard_order_threading [FreshNames] (alias : String) (sc : ElabScope) (locals : ECtx)
    (memo : CallMemo) (extra : List String) (start : Nat) :
    let names := Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags.protectedNames extra sc locals
    let n := ValuesV2.nextIndex names start
    let outer : LoopFlags := { ret := some alias, inLoop := true }
    let b := FreshNames.name "brk" n
    let c := FreshNames.name "cnt" (n + 1)
    let bodyfl : LoopFlags := { brk := some b, ret := some alias, inLoop := true }
    let final : LoopFlags := { brk := some b, cnt := some c, ret := some alias, inLoop := true }
    ((((do let _ ← lowerList none [.brk]
           [.cnt, .brk, .ret, .cnt].mapM fun k =>
             do pure (RawExpr.unop .not (.name (← LoopFlags.flag k))) :
         LowerM (List RawExpr)).run (entry outer)).run sc).run (locals, n)).run memo =
      .ok ((([c, b, alias, c].map (fun x => RawExpr.unop .not (.name x)), final),
        (locals, n + 1 + 1)), memo) ∧
    ∀ x ∈ [c, b, alias, c], ReservedOrigin bodyfl (n + 1) names x := by
  let n := ValuesV2.nextIndex (Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags.protectedNames extra sc locals) start
  let outer : LoopFlags := { ret := some alias, inLoop := true }
  let bodyfl : LoopFlags :=
    { brk := some (FreshNames.name "brk" n), ret := some alias, inLoop := true }
  have run : ((((lowerList none [.brk]).run (entry outer)).run sc).run (locals, n)).run memo =
      .ok (((([.setBool (FreshNames.name "brk" n) true], [.brk]), bodyfl), (locals, n + 1)), memo) := by
    rw [← Solidity.Correctness.Lowering.Total.derive_list_eq_lowerList _ none _ (Nat.lt_succ_self _)]
    rfl
  have receipt := entry_body_guard_receipt none [.brk] _ [.brk] [.cnt, .brk, .ret, .cnt] outer bodyfl
    sc locals memo (locals, n + 1) memo extra start run
  exact ⟨receipt.2.2.2.1, receipt.2.2.2.2.2.1⟩

private theorem clause_loop_head [FreshNames] (guarded : Bool) (outer : LoopFlags) (sc : ElabScope)
    (locals : ECtx) (memo : CallMemo) (names : List String) (start n : Nat)
    (floor : ValuesV2.nextIndex names start ≤ n) :
    let fl := { outer with inLoop := false }
    let body : List RawStmt := if guarded then [.block [.brk], .setBool "tick" true] else [.brk]
    ∃ out, SpineHead none sc names start (.loop {} (.bool true) body) out []
      fl fl (locals, n) (locals, n + 1) memo memo := by
  have actual : ∃ out, ((((lowerStmt none (.loop {} (.bool true)
      (if guarded then [.block [.brk], .setBool "tick" true] else [.brk]))).run
      { outer with inLoop := false }).run sc).run (locals, n)).run memo =
        .ok ((((out, []), { outer with inLoop := false }), (locals, n + 1)), memo) := by
    cases guarded <;> (
      refine ⟨?_, ?_⟩
      rotate_left
      rw [← Solidity.Correctness.Lowering.Total.derive_stmt_eq_lowerStmt _ none _ (Nat.lt_succ_self _)]
      rfl)
  obtain ⟨out, run⟩ := actual
  exact ⟨out, run, rfl, rfl, Nat.le_succ _, floor, Nat.le_trans floor (Nat.le_succ _)⟩

/-- Two actual allocating try clauses precede a reached clause loop whose body
allocates brk at n+2 and whose guard before the body tail reuses it at n+3. -/
theorem try_clause_loop_guard_frontier [FreshNames] (outer : LoopFlags) (sc : ElabScope)
    (locals : ECtx) (memo : CallMemo) (extra : List String) (start : Nat) :
    let names := Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags.protectedNames extra sc locals
    let n := ValuesV2.nextIndex names start
    let fl := { outer with inLoop := false }
    let prefixBody : List RawStmt := [.loop {} (.bool true) [.brk]]
    let body : List RawStmt := [.block [.brk], .setBool "tick" true]
    let target := RawStmt.loop {} (.bool true) body
    let input := RawStmt.tryCall (.name "receiver") "f" [] [] prefixBody prefixBody none [target] []
    let b := FreshNames.name "brk" (n + 2)
    let bodyFlags := { entry fl with brk := some b }
    let lowered : List RawStmt := [.block [.setBool b true], .ite (spineGuard [b]) [.setBool "tick" true] []]
    ∃ out0 out1 out2,
      let output := RawStmt.tryCall (.name "receiver") "f" [] [] [out0] [out1] none [out2] []
      ((((lowerStmt none input).run fl).run sc).run (locals, n)).run memo =
        .ok ((((output, []), fl), (locals, n + 3)), memo) ∧
      ((((lowerList none [input]).run fl).run sc).run (locals, n)).run memo =
        .ok (((([output], []), fl), (locals, n + 3)), memo) ∧
      ∃ clauses : ClauseSpine none sc names start [prefixBody, prefixBody, [target], []] fl (locals, n) memo
          [[out0], [out1], [out2], []] fl (locals, n + 3) memo,
        ∃ visit : SpineHead none sc names start target out2 [] fl fl
            (locals, n + 2) (locals, n + 3) memo memo,
          ClauseHeadVisit clauses visit ∧
          ((((lowerLoop none target).run fl).run sc).run (locals, n + 2)).run memo =
            .ok ((((out2, []), fl), (locals, n + 3)), memo) ∧
          ∃ expanded : ListSpine none sc names start body (entry fl) (locals, n + 2) memo
              lowered [.brk] bodyFlags (locals, n + 3) memo,
            ((((lowerList none body).run (entry fl)).run sc).run (locals, n + 2)).run memo =
              .ok ((((lowered, [.brk]), bodyFlags), (locals, n + 3)), memo) ∧
            GuardVisit expanded [b] ∧
            ((((notAny [.brk]).run bodyFlags).run sc).run (locals, n + 3)).run memo =
              .ok ((((spineGuard [b], bodyFlags), (locals, n + 3)), memo)) ∧
            ReservedOrigin fl n names b ∧
            ∀ xs, GuardVisit expanded xs → ∀ x ∈ xs, ReservedOrigin fl n names x := by
  let names := Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags.protectedNames extra sc locals
  let n := ValuesV2.nextIndex names start
  let fl := { outer with inLoop := false }
  let prefixBody : List RawStmt := [.loop {} (.bool true) [.brk]]
  let body : List RawStmt := [.block [.brk], .setBool "tick" true]
  let target := RawStmt.loop {} (.bool true) body
  let input := RawStmt.tryCall (.name "receiver") "f" [] [] prefixBody prefixBody none [target] []
  let b := FreshNames.name "brk" (n + 2)
  let bodyFlags := { entry fl with brk := some b }
  let lowered : List RawStmt := [.block [.setBool b true], .ite (spineGuard [b]) [.setBool "tick" true] []]
  have floor0 : ValuesV2.nextIndex names start ≤ n := Nat.le_refl _
  have floor1 : ValuesV2.nextIndex names start ≤ n + 1 := Nat.le_succ _
  have floor2 : ValuesV2.nextIndex names start ≤ n + 2 := Nat.le_trans floor1 (Nat.le_succ _)
  have floor3 : ValuesV2.nextIndex names start ≤ n + 3 := Nat.le_trans floor2 (Nat.le_succ _)
  obtain ⟨out0, h0⟩ := clause_loop_head false outer sc locals memo names start n floor0
  obtain ⟨out1, h1⟩ := clause_loop_head false outer sc locals memo names start (n + 1) floor1
  obtain ⟨out2, h2⟩ := clause_loop_head true outer sc locals memo names start (n + 2) floor2
  let c0 : ListSpine none sc names start prefixBody fl (locals, n) memo [out0] [] fl (locals, n + 1) memo := .quiet h0 rfl (.nil floor1)
  let c1 : ListSpine none sc names start prefixBody fl (locals, n + 1) memo [out1] [] fl (locals, n + 2) memo := .quiet h1 rfl (.nil floor2)
  let c2 : ListSpine none sc names start [target] fl (locals, n + 2) memo [out2] [] fl (locals, n + 3) memo := .quiet h2 rfl (.nil floor3)
  let c3 : ListSpine none sc names start [] fl (locals, n + 3) memo [] [] fl (locals, n + 3) memo := .nil floor3
  let output := RawStmt.tryCall (.name "receiver") "f" [] [] [out0] [out1] none [out2] []
  have parentRun : ((((lowerStmt none input).run fl).run sc).run (locals, n)).run memo =
      .ok ((((output, []), fl), (locals, n + 3)), memo) := by
    apply (try_success_action_iff none (.name "receiver") "f" [] [] prefixBody prefixBody none [target] []
      output [] fl fl sc (locals, n) (locals, n + 3) memo memo).mpr
    refine ⟨(by intro impossible; cases impossible), fl, ?_, rfl⟩
    simp only [show fl.inLoop = false from rfl, Bool.false_eq_true, ↓reduceIte]
    rw [run_bind_ok _ _ fl fl sc (locals, n) (locals, n + 1) memo memo _ c0.run]
    rw [run_bind_ok _ _ fl fl sc (locals, n + 1) (locals, n + 2) memo memo _ c1.run]
    rw [run_bind_ok _ _ fl fl sc (locals, n + 2) (locals, n + 3) memo memo _ c2.run]
    rw [run_bind_ok _ _ fl fl sc (locals, n + 3) (locals, n + 3) memo memo _ c3.run]
    rfl
  have headR : SpineHead none sc names start input output [] fl fl (locals, n) (locals, n + 3) memo memo :=
    ⟨parentRun, rfl, rfl, Nat.le_add_right n 3, floor0, floor3⟩
  let parent : ListSpine none sc names start [input] fl (locals, n) memo [output] [] fl (locals, n + 3) memo :=
    .quiet headR rfl (.nil floor3)
  have seen : HeadVisit parent headR := .hereQuiet (quiet := rfl) headR (.nil floor3)
  obtain ⟨actual, ok', err', pnc', other', flags, shape, _metadata, restored, _allowed, clauses, follow⟩ :=
    seen.try_clause_loop_body
  simp [output, RawStmt.tryCall.injEq] at shape
  rcases shape with ⟨hOk, hErr, hPnc, hOther⟩
  subst ok' err' pnc' other'
  have flagsEq : flags = fl := restored.symm
  subst flags
  have nested : ClauseHeadVisit clauses h2 :=
    .next c0 (.next c1 (.here c2 (.next c3 .nil) (.hereQuiet (quiet := rfl) h2 (.nil floor3))))
  have frontier := follow rfl nested
  simp only [↓reduceIte] at frontier
  obtain ⟨loopRun, bodyOut, kinds, flags, st, bodyMemo, _ctx, _memo, _grow, expanded, origins⟩ := frontier
  have bodyRun : ((((lowerList none body).run (entry fl)).run sc).run (locals, n + 2)).run memo =
      .ok ((((lowered, [.brk]), bodyFlags), (locals, n + 3)), memo) := by
    rw [← Solidity.Correctness.Lowering.Total.derive_list_eq_lowerList _ none _ (Nat.lt_succ_self _)]
    rfl
  have same := expanded.run
  change ((((lowerList none body).run (entry fl)).run sc).run (locals, n + 2)).run memo =
    .ok ((((bodyOut, kinds), flags), st), bodyMemo) at same
  rw [bodyRun] at same
  cases same
  have first : SpineHead none sc names start (.block [.brk]) (.block [.setBool b true]) [.brk]
      (entry fl) bodyFlags (locals, n + 2) (locals, n + 3) memo memo := by
    refine ⟨?_, rfl, rfl, Nat.le_succ _, floor2, floor3⟩
    rw [← Solidity.Correctness.Lowering.Total.derive_stmt_eq_lowerStmt _ none _ (Nat.lt_succ_self _)]
    rfl
  have tick : SpineHead none sc names start (.setBool "tick" true) (.setBool "tick" true) []
      bodyFlags bodyFlags (locals, n + 3) (locals, n + 3) memo memo :=
    ⟨by rw [← Solidity.Correctness.Lowering.Total.derive_stmt_eq_lowerStmt _ none _ (Nat.lt_succ_self _)]; rfl,
      rfl, rfl, Nat.le_refl _, floor3, floor3⟩
  let tail : ListSpine none sc names start [.setBool "tick" true] bodyFlags (locals, n + 3) memo
      [.setBool "tick" true] [] bodyFlags (locals, n + 3) memo := .quiet tick rfl (.nil floor3)
  have guardR : SpineGuard [.brk] bodyFlags sc (locals, n + 3) memo names start [b] bodyFlags (n + 3) := by
    refine ⟨rfl, rfl, floor3, floor3, Nat.le_refl _, ?_, ?_⟩
    · intro x member
      simp only [List.mem_singleton] at member
      subst x
      exact Or.inl ⟨.brk, rfl⟩
    · exact fun k x held => Or.inl ⟨k, held⟩
  have reached : GuardVisit expanded [b] := .here (abrupt := rfl) (notJump := rfl) (nonempty := rfl) first tail guardR
  exact ⟨out0, out1, out2, actual, parent.run, clauses, h2, nested, loopRun, expanded,
    bodyRun, reached, guardR.run, origins [b] reached b (by simp), origins⟩

end Solidity.Examples.Lowering.Total.Pipeline.Allocation.LoopFlagSiteExamples

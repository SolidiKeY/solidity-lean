import Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlagSites.Receipts

/-! Native consumers of the actual local loop-flag transition laws.
These checks retain arbitrary caller state and exercise noncanonical reuse. -/
namespace Solidity.Examples.Lowering.Total.Pipeline.Allocation.LoopFlagSites

open Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlagSites

/-- Every abrupt kind reuses any supplied spelling, without advancing the caller. -/
example [FreshNames] (k : Abrupt) (fl : LoopFlags) (alias : String)
    (sc : ElabScope) (locals : ECtx) (counter : Nat) (memo : CallMemo) :
    ((((LoopFlags.flag k).run (install k fl alias)).run sc).run
      (locals, counter)).run memo =
      .ok (((alias, install k fl alias), (locals, counter)), memo) :=
  flag_reuse k _ alias sc locals counter memo (by cases k <;> rfl)

/-- The total equation selects the continue slot even beside two other flags. -/
example (sc : ElabScope) (locals : ECtx) (counter : Nat) (memo : CallMemo) :
    ((((LoopFlags.flag .cnt).run
      { brk := some "brk007", cnt := some "caller-alias", ret := some "ret009",
        inLoop := true }).run sc).run (locals, counter)).run memo =
      .ok ((("caller-alias",
        { brk := some "brk007", cnt := some "caller-alias", ret := some "ret009",
          inLoop := true }), (locals, counter)), memo) :=
  flag_run .cnt _ sc locals counter memo

/-- A new return flag changes neither the break/continue spellings nor caller data. -/
example (sc : ElabScope) (locals : ECtx) (memo : CallMemo) :
    ((((LoopFlags.flag .ret).run
      { brk := some "brk007", cnt := some "cnt006", inLoop := true }).run sc).run
      (locals, 7)).run memo =
      .ok ((("ret7", { brk := some "brk007", cnt := some "cnt006", ret := some "ret7", inLoop := true }), (locals, 8)), memo) :=
  flag_fresh .ret _ sc locals 7 memo rfl

/-- The real bare guard reads the selected alias, for all three abrupt kinds. -/
example [FreshNames] (k : Abrupt) (fl : LoopFlags) (alias : String)
    (sc : ElabScope) (locals : ECtx) (counter : Nat) (memo : CallMemo) :
    ((((notAny [k]).run (install k fl alias)).run sc).run
      (locals, counter)).run memo =
      .ok ((((RawExpr.unop .not (.name alias)), install k fl alias),
        (locals, counter)), memo) := by
  rw [notAny_singleton,
    flag_reuse k _ alias sc locals counter memo (by cases k <;> rfl)]
  rfl

/-- The conditioned guard allocates exactly its missing continue flag. -/
example (c : RawExpr) (sc : ElabScope) (locals : ECtx) (memo : CallMemo) :
    ((((notAny [.cnt] (some c)).run
      { brk := some "keep-break", ret := some "keep-return" }).run sc).run
      (locals, 7)).run memo =
      .ok ((((RawExpr.binop .and (.unop .not (.name "cnt7")) c),
        { brk := some "keep-break", cnt := some "cnt7", ret := some "keep-return" }),
        (locals, 8)), memo) := by
  rw [notAny_singleton_condition, flag_fresh .cnt _ sc locals 7 memo rfl]
  rfl

/-- Parsed aliases reserve index seven for every abrupt base, not only one spelling. -/
example (k : Abrupt) :
    FreshNames.name (base k) 8 ∉ ["brk007", "cnt007", "ret007"] ∧
      ∀ spelling ∈ ["brk007", "cnt007", "ret007"],
        FreshNames.parse spelling ≠ some (base k, 8) :=
  (fresh_disjoint k ["brk007", "cnt007", "ret007"] 0 8 (by decide +kernel)).2

/-- First capture preserves arbitrary loop flags and every caller component. -/
example (fl : LoopFlags) (sc : ElabScope) (locals : ECtx) (memo : CallMemo) :
    ((((show LowerM String from do
      pure (toString (← freshCapture "first"))).run fl).run sc).run (locals, 1)).run memo =
      .ok ((("first1", fl), (locals, 2)), memo) :=
  first_capture fl sc locals 1 memo

/-- The incoming first00 alias is protected at the reserved index. -/
example : FreshNames.parse "first00" ≠ some ("first", 1) ∧
    FreshNames.name "first" 1 ∉ ["first00"] := by
  obtain ⟨_, spelling, parsed⟩ := first_disjoint ["first00"] 0 1 (by decide +kernel)
  exact ⟨parsed "first00" (by simp), spelling⟩

/-- `while (…) { break; }`: the first `break` of a loop body allocates `brk7`
    through the actual `lowerStmt` site, keeping the shared return flag. -/
example (rs : Option (List String)) (sc : ElabScope) (locals : ECtx) (memo : CallMemo) :
    ((((lowerStmt rs .brk).run { ret := some "ret003", inLoop := true }).run sc).run
      (locals, 7)).run memo =
      .ok (((((RawStmt.setBool "brk7" true), [Abrupt.brk]),
        { brk := some "brk7", ret := some "ret003", inLoop := true }), (locals, 8)), memo) := by
  rw [brk_site rs _ rfl, flag_fresh .brk _ sc locals 7 memo rfl]
  rfl

/-- A second `continue;` in the same body reuses the caller's alias at the actual site. -/
example (rs : Option (List String)) (sc : ElabScope) (locals : ECtx) (counter : Nat)
    (memo : CallMemo) :
    ((((lowerStmt rs .cont).run { cnt := some "cnt-alias", inLoop := true }).run sc).run
      (locals, counter)).run memo =
      .ok (((((RawStmt.setBool "cnt-alias" true), [Abrupt.cnt]),
        { cnt := some "cnt-alias", inLoop := true }), (locals, counter)), memo) := by
  rw [cnt_site rs _ rfl, flag_reuse .cnt _ "cnt-alias" sc locals counter memo rfl]
  rfl

/-- `return;` inside a nested loop reuses the nest's shared return flag. -/
example (slots : List String) (sc : ElabScope) (locals : ECtx) (counter : Nat)
    (memo : CallMemo) :
    ((((lowerStmt (some slots) (.ret none)).run
      (entry { ret := some "ret002", inLoop := true })).run sc).run (locals, counter)).run memo =
      .ok (((((RawStmt.block [RawStmt.setBool "ret002" true]), [Abrupt.ret]),
        entry { ret := some "ret002", inLoop := true }), (locals, counter)), memo) := by
  rw [ret_site slots _ rfl, flag_reuse .ret _ "ret002" sc locals counter memo rfl]
  rfl

/-- An outermost loop drops a stale return flag; its body allocates afresh. -/
example (stale : String) :
    entry { ret := some stale, brk := some "b", cnt := some "c" } = { inLoop := true } := rfl

/-- A `break` outside every loop is refused, whatever flags the caller holds. -/
example (rs : Option (List String)) (b : Option String) (sc : ElabScope) (locals : ECtx)
    (counter : Nat) (memo : CallMemo) :
    ((((lowerStmt rs .brk).run { brk := b }).run sc).run (locals, counter)).run memo =
      .error "`break` outside a loop" :=
  brk_outside rs _ rfl sc locals counter memo

/-- A callee (`try` clause) sees no caller flag, and the caller's flags come back. -/
example (fl : LoopFlags) (sc : ElabScope) (locals : ECtx) (memo : CallMemo) :
    ((((LowerM.outside (LoopFlags.flag .brk)).run fl).run sc).run (locals, 4)).run memo =
      .ok ((("brk4", fl), (locals, 5)), memo) := by
  rw [outside_run, flag_fresh .brk _ sc locals 4 memo rfl]
  rfl

/-- `return true;` in a loop with one return slot: assign the slot, then set `ret5`. -/
example (n : String) (sc : ElabScope) (locals : ECtx) (memo : CallMemo) :
    ((((lowerStmt (some [n]) (.ret (some (.bool true)))).run { inLoop := true }).run sc).run
      (locals, 5)).run memo =
      .ok (((((RawStmt.block [.assign (.name n) (.bool true), RawStmt.setBool "ret5" true]), [Abrupt.ret]),
        { ret := some "ret5", inLoop := true }), (locals, 6)), memo) := by
  rw [ret_value_site [n] (.bool true) [.assign (.name n) (.bool true)] rfl _ rfl, flag_fresh .ret _ sc locals 5 memo rfl]
  rfl

/-- A `continue` outside every loop is refused. -/
example (rs : Option (List String)) (sc : ElabScope) (locals : ECtx) (counter : Nat)
    (memo : CallMemo) :
    ((((lowerStmt rs .cont).run {}).run sc).run (locals, counter)).run memo =
      .error "`continue` outside a loop" :=
  cnt_outside rs _ rfl sc locals counter memo

/-- A nested loop whose body refuses from its entry flags refuses with the same error. -/
example (spec : RawLoopSpec) (c : RawExpr) (sc : ElabScope) (locals : ECtx) (counter : Nat)
    (memo : CallMemo) :
    ((((LowerKernel.loopFinish spec c [] [] false (throw "body")).run
      { ret := some "ret1", inLoop := true }).run sc).run (locals, counter)).run memo =
      .error "body" :=
  loop_entry spec c [] [] false _ _ sc locals counter memo "body" rfl

/-- Inside a nest, the inner loop keeps the shared return flag and nothing else. -/
example (b c : Option String) :
    (entry { brk := b, cnt := c, ret := some "ret1", inLoop := true }).ret = some "ret1" :=
  (entry_flags _).2.2.2

/-- A `try` with empty clauses in a loop goes through `LowerM.outside`
    (`hasJump` is a `partial def`, so its result stays a premise). -/
example (rs : Option (List String)) (e : RawExpr) (g : String)
    (noJump : (RawStmt.tryCall e g [] [] [] [] none [] []).hasJump = false) :
    (lowerStmt rs (.tryCall e g [] [] [] [] none [] [])).run { inLoop := true } =
      (LowerM.outside (do
        pure (RawStmt.tryCall e g [] [] (← lowerList rs []).1 (← lowerList rs []).1 none
          (← lowerList rs []).1 (← lowerList rs []).1, ([] : List Abrupt)))).run
        { inLoop := true } :=
  try_site rs _ rfl e g [] [] [] [] none [] [] noJump

/-- `lowerLoops` begins from empty flags. -/
example (ss : List RawStmt) :
    lowerLoops none ss = (lowerList none ss).run' {} >>= fun r => pure r.1 :=
  lowerLoops_empty none ss

/-- `while (c) {}` nested in a loop that holds `brk0` and `ret1`: the inner loop
    is emitted bare and the outer loop's flags come back unchanged. -/
example (spec : RawLoopSpec) (c : RawExpr) (sc : ElabScope) (locals : ECtx) (counter : Nat)
    (memo : CallMemo) :
    ((((LowerKernel.loopFinish spec c [] [] false (pure ([], []))).run
      { brk := some "brk0", ret := some "ret1", inLoop := true }).run sc).run
      (locals, counter)).run memo =
      .ok ((((RawStmt.loop spec c [], []),
        { brk := some "brk0", ret := some "ret1", inLoop := true }), (locals, counter)), memo) :=
  loop_exit_quiet spec c [] _ _ sc locals counter memo [] (some "ret1") true _ _ rfl

/-- An outermost `for (init; c;) {}` keeps the caller's flags and wraps `init`. -/
example (spec : RawLoopSpec) (c : RawExpr) (s : RawStmt) (fl : LoopFlags)
    (outside : fl.inLoop = false) (sc : ElabScope) (locals : ECtx) (counter : Nat)
    (memo : CallMemo) :
    ((((LowerKernel.loopFinish spec c [s] [] false (pure ([], []))).run fl).run sc).run
      (locals, counter)).run memo =
      .ok ((((RawStmt.block [s, RawStmt.loop spec c []], []), fl), (locals, counter)), memo) := by
  rw [loop_exit_quiet spec c [s] _ fl sc locals counter memo [] none true _ _
    (by simp [entry, outside]; rfl)]
  rcases fl with ⟨b, cn, r, i⟩
  cases outside
  rfl

/-- `while (c) { break; }` at the outermost level, from caller counter 3: the body's
    break allocates `brk3`, which is declared before the loop and guards its condition;
    the caller's flags come back. -/
example (spec : RawLoopSpec) (c : RawExpr) (sc : ElabScope) (locals : ECtx) (memo : CallMemo) :
    ((((LowerKernel.loopFinish spec c [] [] false (lowerStmt none .brk >>= fun (s, ab) =>
      pure ([s], ab))).run {}).run sc).run (locals, 3)).run memo =
      .ok ((((RawStmt.block [RawStmt.declBool "brk3" false,
          RawStmt.loop (exitSpec spec ["brk3"] true)
            (.binop .and (.unop .not (.name "brk3")) c) [RawStmt.setBool "brk3" true]], []),
        ({} : LoopFlags)), (locals, 4)), memo) := by
  rw [loop_exit_break spec c [] _ {} sc locals 3 memo [RawStmt.setBool "brk3" true] "brk3" none true
    (locals, 4) memo]
  · rfl
  · rw [run_bind_ok _ _ _ _ sc _ _ memo memo (RawStmt.setBool "brk3" true, [Abrupt.brk])]
    · rfl
    · rw [brk_site none _ rfl, flag_fresh .brk _ sc locals 3 memo rfl]
      rfl

/-- `while (c) { continue; }` at the outermost level, from caller counter 2: the body's
    continue allocates `cnt2`, reset at the start of each iteration; the condition is
    unguarded and the caller's flags come back. -/
example (spec : RawLoopSpec) (c : RawExpr) (sc : ElabScope) (locals : ECtx) (memo : CallMemo) :
    ((((LowerKernel.loopFinish spec c [] [] false (lowerStmt none .cont >>= fun (s, ab) =>
      pure ([s], ab))).run {}).run sc).run (locals, 2)).run memo =
      .ok ((((RawStmt.loop (exitSpec spec [] false) c
          [RawStmt.declBool "cnt2" false, RawStmt.setBool "cnt2" true], []),
        ({} : LoopFlags)), (locals, 3)), memo) := by
  rw [loop_exit_continue spec c [] _ {} sc locals 2 memo [RawStmt.setBool "cnt2" true] "cnt2" none
    true (locals, 3) memo]
  · rfl
  · rw [run_bind_ok _ _ _ _ sc _ _ memo memo (RawStmt.setBool "cnt2" true, [Abrupt.cnt])]
    · rfl
    · rw [cnt_site none _ rfl, flag_fresh .cnt _ sc locals 2 memo rfl]
      rfl

/-- `while (c) { return; }` as a function's outermost loop, from caller counter 5: the
    body's return allocates `ret5`, declared before the loop, guarding its condition and
    checked after it; the caller's flags come back. -/
example (spec : RawLoopSpec) (c : RawExpr) (sc : ElabScope) (locals : ECtx) (memo : CallMemo) :
    ((((LowerKernel.loopFinish spec c [] [] false (lowerStmt (some []) (.ret none) >>=
      fun (s, ab) => pure ([s], ab))).run {}).run sc).run (locals, 5)).run memo =
      .ok ((((RawStmt.block [RawStmt.declBool "ret5" false,
          RawStmt.loop (exitSpec spec ["ret5"] false)
            (.binop .and (.unop .not (.name "ret5")) c)
            [RawStmt.block [RawStmt.setBool "ret5" true]],
          RawStmt.ite (.name "ret5") [.ret none] []], []),
        ({} : LoopFlags)), (locals, 6)), memo) := by
  rw [loop_exit_return_outermost spec c [] _ {} rfl sc locals 5 memo
    [RawStmt.block [RawStmt.setBool "ret5" true]] "ret5" true (locals, 6) memo]
  · rfl
  · rw [run_bind_ok _ _ _ _ sc _ _ memo memo
      (RawStmt.block [RawStmt.setBool "ret5" true], [Abrupt.ret])]
    · rfl
    · rw [ret_site [] _ rfl, flag_fresh .ret _ sc locals 5 memo rfl]
      rfl

/-- `while (c) { return; }` nested in a loop of the same function that already holds
    `ret1` and `brk0`: the inner return reuses `ret1` (no counter advance), guards the
    inner condition, propagates `[ret]`, and the outer flags come back unchanged. -/
example (spec : RawLoopSpec) (c : RawExpr) (sc : ElabScope) (locals : ECtx) (counter : Nat)
    (memo : CallMemo) :
    ((((LowerKernel.loopFinish spec c [] [] false (lowerStmt (some []) (.ret none) >>=
      fun (s, ab) => pure ([s], ab))).run
        { brk := some "brk0", ret := some "ret1", inLoop := true }).run sc).run
        (locals, counter)).run memo =
      .ok ((((RawStmt.loop (exitSpec spec ["ret1"] false)
            (.binop .and (.unop .not (.name "ret1")) c)
            [RawStmt.block [RawStmt.setBool "ret1" true]], [Abrupt.ret]),
        { brk := some "brk0", ret := some "ret1", inLoop := true }), (locals, counter)), memo) := by
  rw [loop_exit_return_nested spec c [] _ _ rfl sc locals counter memo
    [RawStmt.block [RawStmt.setBool "ret1" true]] "ret1" true (locals, counter) memo]
  · rfl
  · rw [run_bind_ok _ _ _ _ sc _ _ memo memo
      (RawStmt.block [RawStmt.setBool "ret1" true], [Abrupt.ret])]
    · rfl
    · rw [ret_site [] _ rfl, flag_reuse .ret _ "ret1" sc locals counter memo rfl]
      rfl

/-- `for (; c; i++) {}` nested in a loop holding `ret1`: the update runs unguarded
    after the (empty) body and the outer flags come back. -/
example (spec : RawLoopSpec) (c : RawExpr) (step : RawStmt) (sc : ElabScope) (locals : ECtx)
    (counter : Nat) (memo : CallMemo) :
    ((((LowerKernel.loopFinish spec c [] [step] false (pure ([], []))).run
      { ret := some "ret1", inLoop := true }).run sc).run (locals, counter)).run memo =
      .ok ((((RawStmt.loop spec c [step], []), { ret := some "ret1", inLoop := true }),
        (locals, counter)), memo) :=
  loop_exit_quiet_update spec c [] [step] _ _ sc locals counter memo [] (some "ret1") true _ _ rfl

/-- `do {} while (c);` at the outermost level from counter 9: `first9` is declared
    true, cleared each iteration and or-ed into the condition. -/
example (spec : RawLoopSpec) (c : RawExpr) (sc : ElabScope) (locals : ECtx) (memo : CallMemo) :
    ((((LowerKernel.loopFinish spec c [] [] true (pure ([], []))).run {}).run sc).run
      (locals, 9)).run memo =
      .ok ((((RawStmt.block [RawStmt.declBool "first9" true,
          RawStmt.loop (exitSpec spec ["first9"] false) (.binop .or (.name "first9") c)
            [RawStmt.setBool "first9" false]], []), ({} : LoopFlags)), (locals, 10)), memo) :=
  loop_exit_do_quiet spec c [] _ {} sc locals 9 memo [] none true locals 9 memo rfl

/-- The actual three-kind guard over held aliases reads them in solkey's order. -/
example (c : RawExpr) (sc : ElabScope) (locals : ECtx) (counter : Nat) (memo : CallMemo) :
    ((((notAny [.brk, .cnt, .ret] (some c)).run
      { brk := some "b", cnt := some "k", ret := some "r", inLoop := true }).run sc).run
      (locals, counter)).run memo =
      .ok (((.binop .and (.unop .not (.name "b")) (.binop .and (.unop .not (.name "k"))
          (.binop .and (.unop .not (.name "r")) c)),
        { brk := some "b", cnt := some "k", ret := some "r", inLoop := true }),
        (locals, counter)), memo) :=
  notAny_reuse [.brk, .cnt, .ret] _ (fun k => match k with | .brk => "b" | .cnt => "k" | .ret => "r")
    (by intro k _; cases k <;> rfl) c sc locals counter memo

/-- An outermost loop whose body (a stub here) ends able to break and return, holding
    `brk4` and `ret5`: both are declared, both guard the condition, the return is
    re-raised after the loop, and the caller's flags come back. -/
example (spec : RawLoopSpec) (c : RawExpr) (b : List RawStmt) (sc : ElabScope) (locals : ECtx)
    (counter : Nat) (memo : CallMemo) :
    ((((LowerKernel.loopFinish spec c [] [] false (do
      set ({ brk := some "brk4", ret := some "ret5", inLoop := true } : LoopFlags)
      pure (b, [Abrupt.brk, Abrupt.ret]))).run {}).run sc).run (locals, counter)).run memo =
      .ok ((((RawStmt.block [RawStmt.declBool "brk4" false, RawStmt.declBool "ret5" false,
          RawStmt.loop (exitSpec spec ["brk4", "ret5"] true)
            (.binop .and (.unop .not (.name "brk4")) (.binop .and (.unop .not (.name "ret5")) c)) b,
          RawStmt.ite (.name "ret5") [.ret none] []], []), ({} : LoopFlags)),
        (locals, counter)), memo) :=
  loop_exit_break_return_outermost spec c [] _ {} rfl sc locals counter memo b "brk4" "ret5" true
    _ _ rfl

/-- The actual bare two-kind guard over held `brk`/`ret` aliases: `!b && !r`. -/
example (sc : ElabScope) (locals : ECtx) (counter : Nat) (memo : CallMemo) :
    ((((notAny [.brk, .ret]).run { brk := some "b", ret := some "r", inLoop := true }).run
      sc).run (locals, counter)).run memo =
      .ok (((.binop .and (.unop .not (.name "b")) (.unop .not (.name "r")),
        { brk := some "b", ret := some "r", inLoop := true }), (locals, counter)), memo) :=
  notAny_reuse_bare [.brk, .ret] _ (fun k => match k with | .brk => "b" | .cnt => "k" | .ret => "r")
    (by intro k mem; simp at mem; rcases mem with rfl | rfl <;> rfl) sc locals counter memo

/-- `for (; c; step) { break; }` at the outermost level from counter 6: `brk6` is
    declared, guards the condition, and guards the update. -/
example (spec : RawLoopSpec) (c : RawExpr) (step : RawStmt) (sc : ElabScope) (locals : ECtx)
    (memo : CallMemo) :
    ((((LowerKernel.loopFinish spec c [] [step] false (lowerStmt none .brk >>= fun (s, ab) =>
      pure ([s], ab))).run {}).run sc).run (locals, 6)).run memo =
      .ok ((((RawStmt.block [RawStmt.declBool "brk6" false,
          RawStmt.loop (exitSpec spec ["brk6"] true) (.binop .and (.unop .not (.name "brk6")) c)
            [RawStmt.setBool "brk6" true, RawStmt.ite (.unop .not (.name "brk6")) [step] []]], []),
        ({} : LoopFlags)), (locals, 7)), memo) := by
  rw [loop_exit_break_update spec c [] [step] rfl _ {} sc locals 6 memo
    [RawStmt.setBool "brk6" true] "brk6" none true (locals, 7) memo]
  · rfl
  · rw [run_bind_ok _ _ _ _ sc _ _ memo memo (RawStmt.setBool "brk6" true, [Abrupt.brk])]
    · rfl
    · rw [brk_site none _ rfl, flag_fresh .brk _ sc locals 6 memo rfl]
      rfl

/-- `for (; c; step) { continue; }` at the outermost level from counter 2: `cnt2` is
    reset each iteration and the update still runs after the continue. -/
example (spec : RawLoopSpec) (c : RawExpr) (step : RawStmt) (sc : ElabScope) (locals : ECtx)
    (memo : CallMemo) :
    ((((LowerKernel.loopFinish spec c [] [step] false (lowerStmt none .cont >>= fun (s, ab) =>
      pure ([s], ab))).run {}).run sc).run (locals, 2)).run memo =
      .ok ((((RawStmt.loop (exitSpec spec [] false) c
          [RawStmt.declBool "cnt2" false, RawStmt.setBool "cnt2" true, step], []),
        ({} : LoopFlags)), (locals, 3)), memo) := by
  rw [loop_exit_continue_update spec c [] [step] _ {} sc locals 2 memo
    [RawStmt.setBool "cnt2" true] "cnt2" none true (locals, 3) memo]
  · rfl
  · rw [run_bind_ok _ _ _ _ sc _ _ memo memo (RawStmt.setBool "cnt2" true, [Abrupt.cnt])]
    · rfl
    · rw [cnt_site none _ rfl, flag_fresh .cnt _ sc locals 2 memo rfl]
      rfl

/-- An outermost loop whose body runs the actual `continue` and `break` sites in turn
    (not through `lowerList`), from counter 4: they allocate `cnt4` and `brk5`; `cnt4` is reset each
    iteration, `brk5` declared and guarding the condition. -/
example (spec : RawLoopSpec) (c : RawExpr) (sc : ElabScope) (locals : ECtx) (memo : CallMemo) :
    ((((LowerKernel.loopFinish spec c [] [] false (do
      let (s₁, _) ← lowerStmt none .cont
      let (s₂, _) ← lowerStmt none .brk
      pure ([s₁, s₂], [Abrupt.brk, Abrupt.cnt]))).run {}).run sc).run (locals, 4)).run memo =
      .ok ((((RawStmt.block [RawStmt.declBool "brk5" false,
          RawStmt.loop (exitSpec spec ["brk5"] true) (.binop .and (.unop .not (.name "brk5")) c)
            [RawStmt.declBool "cnt4" false, RawStmt.setBool "cnt4" true,
              RawStmt.setBool "brk5" true]], []),
        ({} : LoopFlags)), (locals, 6)), memo) := by
  rw [loop_exit_break_continue spec c [] _ {} sc locals 4 memo
    [RawStmt.setBool "cnt4" true, RawStmt.setBool "brk5" true] "brk5" "cnt4" none true
    (locals, 6) memo]
  · rfl
  · rw [run_bind_ok _ _ _ { cnt := some "cnt4", inLoop := true } sc _ (locals, 5) memo memo
      (RawStmt.setBool "cnt4" true, [Abrupt.cnt])]
    · rw [run_bind_ok _ _ _ { brk := some "brk5", cnt := some "cnt4", inLoop := true } sc _
        (locals, 6) memo memo (RawStmt.setBool "brk5" true, [Abrupt.brk])]
      · rfl
      · rw [brk_site none _ rfl, flag_fresh .brk _ sc locals 5 memo rfl]
        rfl
    · rw [cnt_site none _ rfl, flag_fresh .cnt _ sc locals 4 memo rfl]
      rfl

/-- A miss, a held arbitrary spelling, a duplicate, and another miss, in that order. -/
example (alias : String) (sc : ElabScope) (locals : ECtx) (memo : CallMemo) :
    ((((notAny [.brk, .cnt, .brk, .ret]).run
      { cnt := some alias, inLoop := true }).run sc).run (locals, 7)).run memo =
      .ok (((RawExpr.andAll
        [.unop .not (.name "brk7"), .unop .not (.name alias), .unop .not (.name "brk7")]
        (.unop .not (.name "ret8")),
        { brk := some "brk7", cnt := some alias, ret := some "ret8", inLoop := true }),
        (locals, 9)), memo) := by
  rw [notAny_ordered_bare]
  simp only [orderedNames, selectStep, selected, base, install]
  rfl

/-- The conditioned guard keeps the same ordered names and fresh-counter change. -/
example (alias : String) (c : RawExpr) (sc : ElabScope) (locals : ECtx) (memo : CallMemo) :
    ((((notAny [.brk, .cnt, .brk, .ret] (some c)).run
      { cnt := some alias, inLoop := true }).run sc).run (locals, 7)).run memo =
      .ok (((RawExpr.andAll
        [.unop .not (.name "brk7"), .unop .not (.name alias),
         .unop .not (.name "brk7"), .unop .not (.name "ret8")] c,
        { brk := some "brk7", cnt := some alias, ret := some "ret8", inLoop := true }),
        (locals, 9)), memo) := by
  rw [notAny_ordered_condition]
  simp only [orderedNames, selectStep, selected, base, install]
  rfl

/-- Neither empty guard allocates or changes any caller state. -/
example [FreshNames] (fl : LoopFlags) (c : RawExpr) (sc : ElabScope)
    (locals : ECtx) (counter : Nat) (memo : CallMemo) :
    ((((notAny []).run fl).run sc).run (locals, counter)).run memo =
      .ok (((RawExpr.bool true, fl), (locals, counter)), memo) ∧
    ((((notAny [] (some c)).run fl).run sc).run (locals, counter)).run memo =
      .ok (((c, fl), (locals, counter)), memo) :=
  ⟨notAny_ordered_bare [] fl sc locals counter memo,
   notAny_ordered_condition [] fl c sc locals counter memo⟩

/-- A protected held alias remains held; both fresh spellings and the duplicate
have provenance above reservation, for emitted names and every final flag slot. -/
example :
    (∀ x ∈ ["brk9", "legacy-held", "brk9", "ret10"],
      ReservedOrigin { cnt := some "legacy-held", inLoop := true } 9
        ["brk007", "ret008", "legacy-held"] x) ∧
    ∀ k x, selected k
      { brk := some "brk9", cnt := some "legacy-held", ret := some "ret10", inLoop := true } = some x →
      ReservedOrigin { cnt := some "legacy-held", inLoop := true } 9
        ["brk007", "ret008", "legacy-held"] x := by
  have invariant := orderedNames_reserved [.brk, .cnt, .brk, .ret]
    { cnt := some "legacy-held", inLoop := true }
    ["brk007", "ret008", "legacy-held"] 0 9 (by decide +kernel)
  simp only [orderedNames, selectStep, selected, base, install] at invariant
  exact invariant.2

/-- The actual next return-flag visit follows a fresh break, a protected held
continue alias, and a duplicate break: ret10 is fresh, counter 11, caller data intact. -/
example (sc : ElabScope) (locals : ECtx) (memo : CallMemo) :
    ((((do let _ ← [Abrupt.brk, .cnt, .brk].mapM fun j =>
                     do pure (RawExpr.unop .not (.name (← LoopFlags.flag j)))
           LoopFlags.flag .ret : LowerM String).run
      { cnt := some "legacy-held", inLoop := true }).run sc).run (locals, 9)).run memo =
      .ok ((("ret10",
        { brk := some "brk9", cnt := some "legacy-held", ret := some "ret10", inLoop := true }),
        (locals, 11)), memo) ∧ "ret10" ∉ ["brk007", "ret008", "legacy-held"] := by
  have law := guard_prefix_fresh [.brk, .cnt, .brk] .ret
    { cnt := some "legacy-held", inLoop := true } sc locals 9 memo
    ["brk007", "ret008", "legacy-held"] 0 (by decide +kernel)
  simp only [orderedNames, selectStep, selected, base, install] at law
  exact ⟨(law True.intro).1, (law True.intro).2.2.1⟩

/-- Direct actual continue and break calls (not through `lowerList`) followed by
a for-update: its emitted guard omits the continue flag. Both fresh allocations
retain caller data; this is a computation law, not dynamic reachability. -/
example (spec : RawLoopSpec) (c : RawExpr) (sc : ElabScope) (locals : ECtx) (memo : CallMemo) (step : RawStmt) :
    ((((LowerKernel.loopFinish spec c [] [step] false (do
      let (s₁, _) ← lowerStmt none .cont
      let (s₂, _) ← lowerStmt none .brk
      pure ([s₁, s₂], [Abrupt.brk, Abrupt.cnt]))).run {}).run sc).run (locals, 4)).run memo =
      .ok ((((RawStmt.block [RawStmt.declBool "brk5" false,
          RawStmt.loop (exitSpec spec ["brk5"] true) (.binop .and (.unop .not (.name "brk5")) c)
            [RawStmt.declBool "cnt4" false, RawStmt.setBool "cnt4" true,
              RawStmt.setBool "brk5" true,
              RawStmt.ite (.unop .not (.name "brk5")) [step] []]], []),
        ({} : LoopFlags)), (locals, 6)), memo) := by
  rw [loop_exit_break_continue_update spec c [] [step] rfl _ {} sc locals 4 memo
    [RawStmt.setBool "cnt4" true, RawStmt.setBool "brk5" true] "brk5" "cnt4" none true
    (locals, 6) memo]
  · rfl
  · rw [run_bind_ok _ _ _ { cnt := some "cnt4", inLoop := true } sc _ (locals, 5) memo memo
      (RawStmt.setBool "cnt4" true, [Abrupt.cnt])]
    · rw [run_bind_ok _ _ _ { brk := some "brk5", cnt := some "cnt4", inLoop := true } sc _
        (locals, 6) memo memo (RawStmt.setBool "brk5" true, [Abrupt.brk])]
      · rfl
      · rw [brk_site none _ rfl, flag_fresh .brk _ sc locals 5 memo rfl]
        rfl
    · rw [cnt_site none _ rfl, flag_fresh .cnt _ sc locals 4 memo rfl]
      rfl

/-- An outermost return-only for-loop allocates ret5, guards its update and
condition, discharges the return after the loop, and restores caller flags. -/
example (spec : RawLoopSpec) (c : RawExpr) (sc : ElabScope) (locals : ECtx) (memo : CallMemo) (step : RawStmt) :
    ((((LowerKernel.loopFinish spec c [] [step] false (lowerStmt (some []) (.ret none) >>=
      fun (s, ab) => pure ([s], ab))).run {}).run sc).run (locals, 5)).run memo =
      .ok ((((RawStmt.block [RawStmt.declBool "ret5" false,
          RawStmt.loop (exitSpec spec ["ret5"] false)
            (.binop .and (.unop .not (.name "ret5")) c)
            [RawStmt.block [RawStmt.setBool "ret5" true],
              RawStmt.ite (.unop .not (.name "ret5")) [step] []],
          RawStmt.ite (.name "ret5") [.ret none] []], []),
        ({} : LoopFlags)), (locals, 6)), memo) := by
  rw [loop_exit_return_update spec c [] [step] rfl _ {} sc locals 5 memo
    [RawStmt.block [RawStmt.setBool "ret5" true]] "ret5" true (locals, 6) memo]
  · rfl
  · rw [run_bind_ok _ _ _ _ sc _ _ memo memo
      (RawStmt.block [RawStmt.setBool "ret5" true], [Abrupt.ret])]
    · rfl
    · rw [ret_site [] _ rfl, flag_fresh .ret _ sc locals 5 memo rfl]
      rfl

/-- A nested return-only for-loop reuses an arbitrary return spelling, wraps its
nonempty initializer, guards the update, and preserves caller counter and memo. -/
example (spec : RawLoopSpec) (c : RawExpr) (pre step : RawStmt) (alias : String)
    (sc : ElabScope) (locals : ECtx) (counter : Nat) (memo : CallMemo) :
    ((((LowerKernel.loopFinish spec c [pre] [step] false (lowerStmt (some []) (.ret none) >>=
      fun (s, ab) => pure ([s], ab))).run
        { brk := some "brk0", ret := some alias, inLoop := true }).run sc).run
        (locals, counter)).run memo =
      .ok ((((RawStmt.block [pre, RawStmt.loop (exitSpec spec [alias] false)
            (.binop .and (.unop .not (.name alias)) c)
            [RawStmt.block [RawStmt.setBool alias true],
              RawStmt.ite (.unop .not (.name alias)) [step] []]], [Abrupt.ret]),
        { brk := some "brk0", ret := some alias, inLoop := true }), (locals, counter)), memo) := by
  rw [loop_exit_return_update spec c [pre] [step] rfl _ _ sc locals counter memo
    [RawStmt.block [RawStmt.setBool alias true]] alias true (locals, counter) memo]
  · rfl
  · rw [run_bind_ok _ _ _ _ sc _ _ memo memo
      (RawStmt.block [RawStmt.setBool alias true], [Abrupt.ret])]
    · rfl
    · rw [ret_site [] _ rfl, flag_reuse .ret _ alias sc locals counter memo rfl]
      rfl

/-- A synthetic post-body contract tests the actual no-update finishing kernel:
return/break/return guards allocate ret7 then brk8, reuse the duplicate return,
reset the arbitrary held continue alias, and restore every outer flag. This is
not a claim that a production lowerList body has this metadata. -/
example (spec : RawLoopSpec) (c : RawExpr) (body : List RawStmt) (alias : String)
    (oldB oldC oldR : Option String) (sc : ElabScope) (locals : ECtx) (memo : CallMemo) :
    ((((LowerKernel.loopFinish spec c [] [] false (do
      set ({ cnt := some alias, inLoop := true } : LoopFlags)
      pure (body, [Abrupt.ret, .cnt, .brk, .ret]))).run
      { brk := oldB, cnt := oldC, ret := oldR }).run sc).run (locals, 7)).run memo =
      .ok ((((RawStmt.block [RawStmt.declBool "brk8" false, RawStmt.declBool "ret7" false,
          RawStmt.loop (exitSpec spec ["brk8", "ret7"] true)
            (RawExpr.andAll [.unop .not (.name "ret7"), .unop .not (.name "brk8"),
              .unop .not (.name "ret7")] c) (RawStmt.declBool alias false :: body),
          RawStmt.ite (.name "ret7") [.ret none] []], []),
        { brk := oldB, cnt := oldC, ret := oldR }), (locals, 9)), memo) := by
  have law := loop_exit_return_no_update spec c [] (do
      set ({ cnt := some alias, inLoop := true } : LoopFlags)
      pure (body, [Abrupt.ret, .cnt, .brk, .ret]))
    { brk := oldB, cnt := oldC, ret := oldR } sc locals 7 memo
    body [.ret, .cnt, .brk, .ret] (by simp)
    { cnt := some alias, inLoop := true } (locals, 7) memo rfl
  simpa [orderedNames, selectStep, selected, base, install] using law

/-- The nested synthetic body contract keeps an arbitrary return spelling,
allocates only brk7, retains the initializer, and propagates return. The continue
reset reads body flags; restored break/continue flags come from the caller. -/
example (spec : RawLoopSpec) (c : RawExpr) (pre : RawStmt) (body : List RawStmt)
    (retAlias cntAlias : String) (oldB oldC oldR : Option String)
    (sc : ElabScope) (locals : ECtx) (memo : CallMemo) :
    ((((LowerKernel.loopFinish spec c [pre] [] false (do
      set ({ cnt := some cntAlias, ret := some retAlias, inLoop := true } : LoopFlags)
      pure (body, [Abrupt.ret, .cnt, .brk, .ret]))).run
      { brk := oldB, cnt := oldC, ret := oldR, inLoop := true }).run sc).run (locals, 7)).run memo =
      .ok ((((RawStmt.block [pre, RawStmt.declBool "brk7" false,
          RawStmt.loop (exitSpec spec ["brk7", retAlias] true)
            (RawExpr.andAll [.unop .not (.name retAlias), .unop .not (.name "brk7"),
              .unop .not (.name retAlias)] c) (RawStmt.declBool cntAlias false :: body)], [Abrupt.ret]),
        { brk := oldB, cnt := oldC, ret := some retAlias, inLoop := true }), (locals, 8)), memo) := by
  have law := loop_exit_return_no_update spec c [pre] (do
      set ({ cnt := some cntAlias, ret := some retAlias, inLoop := true } : LoopFlags)
      pure (body, [Abrupt.ret, .cnt, .brk, .ret]))
    { brk := oldB, cnt := oldC, ret := oldR, inLoop := true } sc locals 7 memo
    body [.ret, .cnt, .brk, .ret] (by simp)
    { cnt := some cntAlias, ret := some retAlias, inLoop := true } (locals, 7) memo rfl
  simpa [orderedNames, selectStep, selected, base, install] using law

/-- An actual continue body allocates cnt9 before the guard traversal allocates
brk10, reuses it on a duplicate, and retains an arbitrary held return spelling. -/
example (alias : String) (sc : ElabScope) (locals : ECtx) (memo : CallMemo) :
    ((((do let _ ← lowerList none [.cont]
           [Abrupt.brk, .cnt, .brk, .ret].mapM fun k => do
             pure (RawExpr.unop .not (.name (← LoopFlags.flag k))) :
         LowerM (List RawExpr)).run { ret := some alias, inLoop := true }).run sc).run
      (locals, 9)).run memo =
      .ok ((([.unop .not (.name "brk10"), .unop .not (.name "cnt9"),
        .unop .not (.name "brk10"), .unop .not (.name alias)],
        { brk := some "brk10", cnt := some "cnt9", ret := some alias, inLoop := true }),
        (locals, 11)), memo) := by
  have stmtRun :
      ((((lowerStmt none .cont).run { ret := some alias, inLoop := true }).run sc).run
        (locals, 9)).run memo =
        .ok ((((RawStmt.setBool "cnt9" true, [Abrupt.cnt]),
          { cnt := some "cnt9", ret := some alias, inLoop := true }), (locals, 10)), memo) := by
    rw [cnt_site none _ rfl, flag_fresh .cnt _ sc locals 9 memo rfl]
    rfl
  have bodyRun :
      ((((lowerList none [.cont]).run { ret := some alias, inLoop := true }).run sc).run
        (locals, 9)).run memo =
        .ok ((((([RawStmt.setBool "cnt9" true], [Abrupt.cnt]),
          { cnt := some "cnt9", ret := some alias, inLoop := true }), (locals, 10)), memo)) := by
    rw [LowerKernel.fixed.1]
    simp only [LowerKernel.listStep]
    rw [run_bind_ok _ _ _ _ sc _ _ memo memo _ stmtRun]
    rfl
  have law := production_guards_reserved none [.cont] [RawStmt.setBool "cnt9" true]
    [.cnt] [.brk, .cnt, .brk, .ret] { ret := some alias, inLoop := true }
    { cnt := some "cnt9", ret := some alias, inLoop := true }
    sc locals 9 memo (locals, 10) memo ["brk008"] 0 (by decide) bodyRun
  simpa [orderedNames, selectStep, selected, base, install] using law.1

/-- The public statement contract accepts an actual fresh continue site beside
an arbitrary held return alias, retaining the caller state on every success. -/
example [FreshNames] (alias : String) (sc : ElabScope) (locals : ECtx) (memo : CallMemo)
    (output : RawStmt) (ab : List Abrupt) (final : LoopFlags)
    (after : ECtx × Nat) (memo' : CallMemo)
    (runs : ((((lowerStmt none .cont).run { ret := some alias, inLoop := true }).run sc).run
      (locals, 9)).run memo = .ok ((((output, ab), final), after), memo')) :
    after.1 = locals ∧ 9 ≤ after.2 ∧ memo' = memo :=
  Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopCounter.lowerStmt_preserves_flags
    none .cont output ab _ final sc (locals, 9) after memo memo' runs

/-- The public loop contract retains the reservation floor across a production
nested loop with a continue body and arbitrary noncanonical incoming aliases. -/
example [FreshNames] (brkAlias cntAlias retAlias : String)
    (sc : ElabScope) (locals : ECtx) (memo : CallMemo)
    (output : RawStmt) (ab : List Abrupt) (final : LoopFlags)
    (after : ECtx × Nat) (memo' : CallMemo)
    (runs : ((((lowerLoop none (.loop {} (.bool true) [.cont])).run
      { brk := some brkAlias, cnt := some cntAlias, ret := some retAlias,
        inLoop := true }).run sc).run (locals, 9)).run memo =
      .ok ((((output, ab), final), after), memo')) :
    after.1 = locals ∧ 9 ≤ after.2 ∧ memo' = memo :=
  Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopCounter.lowerLoop_preserves_flags
    none (.loop {} (.bool true) [.cont]) output ab _ final sc (locals, 9) after memo memo' runs

/-- Synthetic body contract: continue visits are filtered, repeated missing
break visits allocate brk7 once, and held aliases are not canonicalized. -/
example (spec : RawLoopSpec) (c : RawExpr) (pre : RawStmt) (body : List RawStmt)
    (cntAlias retAlias : String) (oldB oldC oldR : Option String)
    (sc : ElabScope) (locals : ECtx) (memo : CallMemo) :
    ((((LowerKernel.loopFinish spec c [pre] [] false (do
      set ({ cnt := some cntAlias, ret := some retAlias, inLoop := true } : LoopFlags)
      pure (body, [Abrupt.cnt, .brk, .cnt, .brk]))).run
      { brk := oldB, cnt := oldC, ret := oldR }).run sc).run (locals, 7)).run memo =
      .ok ((((RawStmt.block [pre, RawStmt.declBool "brk7" false,
          RawStmt.loop (exitSpec spec ["brk7"] true)
            (RawExpr.andAll [.unop .not (.name "brk7"), .unop .not (.name "brk7")] c)
            (RawStmt.declBool cntAlias false :: body)], []),
        { brk := oldB, cnt := oldC, ret := oldR }), (locals, 8)), memo) := by
  have law := loop_exit_no_return_no_update spec c [pre] (do
      set ({ cnt := some cntAlias, ret := some retAlias, inLoop := true } : LoopFlags)
      pure (body, [Abrupt.cnt, .brk, .cnt, .brk]))
    { brk := oldB, cnt := oldC, ret := oldR } sc locals 7 memo
    body [.cnt, .brk, .cnt, .brk] (by simp)
    { cnt := some cntAlias, ret := some retAlias, inLoop := true } (locals, 7) memo rfl
  simpa [orderedNames, selectStep, selected, base, install] using law

/-- Synthetic body contract with empty exits: production still declares a held
break slot and resets a held continue slot, then propagates the nested return
alias without a return guard, declaration or epilogue. -/
example [FreshNames] (spec : RawLoopSpec) (c : RawExpr) (body : List RawStmt)
    (brkAlias cntAlias retAlias : String) (oldB oldC oldR : Option String)
    (sc : ElabScope) (locals : ECtx) (counter : Nat) (memo : CallMemo) :
    ((((LowerKernel.loopFinish spec c [] [] false (do
      set ({ brk := some brkAlias, cnt := some cntAlias, ret := some retAlias, inLoop := true } : LoopFlags)
      pure (body, [Abrupt.cnt, .cnt]))).run
      { brk := oldB, cnt := oldC, ret := oldR, inLoop := true }).run sc).run
      (locals, counter)).run memo =
      .ok ((((RawStmt.block [RawStmt.declBool brkAlias false,
          RawStmt.loop (exitSpec spec [] false) c (RawStmt.declBool cntAlias false :: body)], []),
        { brk := oldB, cnt := oldC, ret := some retAlias, inLoop := true }),
        (locals, counter)), memo) := by
  have law := loop_exit_no_return_no_update spec c [] (do
      set ({ brk := some brkAlias, cnt := some cntAlias, ret := some retAlias, inLoop := true } : LoopFlags)
      pure (body, [Abrupt.cnt, .cnt]))
    { brk := oldB, cnt := oldC, ret := oldR, inLoop := true } sc locals counter memo
    body [.cnt, .cnt] (by simp)
    { brk := some brkAlias, cnt := some cntAlias, ret := some retAlias, inLoop := true }
    (locals, counter) memo rfl
  simpa [orderedNames, selectStep, selected, base, install] using law

/-- Synthetic body contract: repeated break visits appear in both update and
condition guards; the first traversal allocates once and the second reuses it. -/
example (spec : RawLoopSpec) (c : RawExpr) (pre u : RawStmt) (body : List RawStmt)
    (cntAlias retAlias : String) (oldB oldC oldR : Option String)
    (sc : ElabScope) (locals : ECtx) (memo : CallMemo) :
    ((((LowerKernel.loopFinish spec c [pre] [u] false (do
      set ({ cnt := some cntAlias, ret := some retAlias, inLoop := true } : LoopFlags)
      pure (body, [Abrupt.cnt, .brk, .brk, .cnt]))).run
      { brk := oldB, cnt := oldC, ret := oldR }).run sc).run (locals, 7)).run memo =
      .ok ((((RawStmt.block [pre, RawStmt.declBool "brk7" false,
          RawStmt.loop (exitSpec spec ["brk7"] true)
            (RawExpr.andAll [.unop .not (.name "brk7"), .unop .not (.name "brk7")] c)
            ((RawStmt.declBool cntAlias false :: body) ++
              [RawStmt.ite (.binop .and (.unop .not (.name "brk7"))
                (.unop .not (.name "brk7"))) [u] []])], []),
        { brk := oldB, cnt := oldC, ret := oldR }), (locals, 8)), memo) := by
  have law := loop_exit_no_return_update spec c [pre] [u] rfl (do
      set ({ cnt := some cntAlias, ret := some retAlias, inLoop := true } : LoopFlags)
      pure (body, [Abrupt.cnt, .brk, .brk, .cnt]))
    { brk := oldB, cnt := oldC, ret := oldR } sc locals 7 memo
    body [.cnt, .brk, .brk, .cnt] (by simp)
    { cnt := some cntAlias, ret := some retAlias, inLoop := true } (locals, 7) memo rfl
  simpa [orderedNames, selectStep, selected, base, install, RawExpr.andAll] using law

/-- Synthetic body contract with empty exits: updates are appended as raw
statements, without an ite true wrapper, and arbitrary held aliases survive. -/
example [FreshNames] (spec : RawLoopSpec) (c : RawExpr) (u : RawStmt) (body : List RawStmt)
    (brkAlias cntAlias retAlias : String) (oldB oldC oldR : Option String)
    (sc : ElabScope) (locals : ECtx) (counter : Nat) (memo : CallMemo) :
    ((((LowerKernel.loopFinish spec c [] [u] false (do
      set ({ brk := some brkAlias, cnt := some cntAlias, ret := some retAlias, inLoop := true } : LoopFlags)
      pure (body, [Abrupt.cnt, .cnt]))).run
      { brk := oldB, cnt := oldC, ret := oldR, inLoop := true }).run sc).run
      (locals, counter)).run memo =
      .ok ((((RawStmt.block [RawStmt.declBool brkAlias false,
          RawStmt.loop (exitSpec spec [] false) c
            (RawStmt.declBool cntAlias false :: (body ++ [u]))], []),
        { brk := oldB, cnt := oldC, ret := some retAlias, inLoop := true }),
        (locals, counter)), memo) := by
  have law := loop_exit_no_return_update spec c [] [u] rfl (do
      set ({ brk := some brkAlias, cnt := some cntAlias, ret := some retAlias, inLoop := true } : LoopFlags)
      pure (body, [Abrupt.cnt, .cnt]))
    { brk := oldB, cnt := oldC, ret := oldR, inLoop := true } sc locals counter memo
    body [.cnt, .cnt] (by simp)
    { brk := some brkAlias, cnt := some cntAlias, ret := some retAlias, inLoop := true }
    (locals, counter) memo rfl
  simpa [orderedNames, selectStep, selected, base, install] using law

/-- Actual recursive production prefixes: a block allocates cnt9; the following
list guard reuses it after lowering the tail, without another counter advance. -/
example (alias : String) (sc : ElabScope) (locals : ECtx) (memo : CallMemo) :
    ((((lowerList none [.block [.cont], RawStmt.setBool "z" true]).run
      { ret := some alias, inLoop := true }).run sc).run (locals, 9)).run memo =
      .ok (((([.block [RawStmt.setBool "cnt9" true],
          .ite (.unop .not (.name "cnt9")) [RawStmt.setBool "z" true] []], [Abrupt.cnt]),
        { cnt := some "cnt9", ret := some alias, inLoop := true }), (locals, 10)), memo) := by
  have law := list_guard_reserved none (.block [.cont]) (.block [RawStmt.setBool "cnt9" true])
    [RawStmt.setBool "z" true] [RawStmt.setBool "z" true] [.cnt] []
    { ret := some alias, inLoop := true }
    { cnt := some "cnt9", ret := some alias, inLoop := true }
    { cnt := some "cnt9", ret := some alias, inLoop := true } sc
    (locals, 9) (locals, 10) (locals, 10) memo memo memo ["cnt008"] 0
    (by change ValuesV2.nextIndex ["cnt008"] 0 ≤ 9; decide)
    (by
      rw [← Solidity.Correctness.Lowering.Total.derive_stmt_eq_lowerStmt _ none _ (Nat.lt_succ_self _)]
      rfl)
    (by
      rw [← Solidity.Correctness.Lowering.Total.derive_list_eq_lowerList _ none _ (Nat.lt_succ_self _)]
      rfl) rfl rfl rfl
  simpa [orderedNames, selectStep, selected, base, install, Abrupt.union] using law.1

/-- The compiler lowers both branches: first allocates brk9, second reuses it. -/
example (c : RawExpr) (alias : String) (sc : ElabScope) (locals : ECtx) (memo : CallMemo) :
    ((((lowerStmt none (.ite c [.brk] [.brk])).run
      { ret := some alias, inLoop := true }).run sc).run (locals, 9)).run memo =
      .ok ((((RawStmt.ite c [RawStmt.setBool "brk9" true] [RawStmt.setBool "brk9" true],
        [Abrupt.brk]), { brk := some "brk9", ret := some alias, inLoop := true }),
        (locals, 10)), memo) := by
  have law := ite_reserved none c [.brk] [.brk]
    [RawStmt.setBool "brk9" true] [RawStmt.setBool "brk9" true] [.brk] [.brk]
    { ret := some alias, inLoop := true }
    { brk := some "brk9", ret := some alias, inLoop := true }
    { brk := some "brk9", ret := some alias, inLoop := true } sc
    (locals, 9) (locals, 10) (locals, 10) memo memo memo ["brk008"] 0
    (by change ValuesV2.nextIndex ["brk008"] 0 ≤ 9; decide)
    (by
      rw [← Solidity.Correctness.Lowering.Total.derive_list_eq_lowerList _ none _ (Nat.lt_succ_self _)]
      rfl)
    (by
      rw [← Solidity.Correctness.Lowering.Total.derive_list_eq_lowerList _ none _ (Nat.lt_succ_self _)]
      rfl)
  simpa [Abrupt.union] using law.1

/-- Both branches preserve an arbitrary pre-held spelling without allocation. -/
example (c : RawExpr) (held alias : String) (sc : ElabScope) (locals : ECtx) (memo : CallMemo) :
    ((((lowerStmt none (.ite c [.brk] [.brk])).run
      { brk := some held, ret := some alias, inLoop := true }).run sc).run (locals, 9)).run memo =
      .ok ((((RawStmt.ite c [RawStmt.setBool held true] [RawStmt.setBool held true],
        [Abrupt.brk]), { brk := some held, ret := some alias, inLoop := true }),
        (locals, 9)), memo) := by
  have law := ite_reserved none c [.brk] [.brk]
    [RawStmt.setBool held true] [RawStmt.setBool held true] [.brk] [.brk]
    { brk := some held, ret := some alias, inLoop := true }
    { brk := some held, ret := some alias, inLoop := true }
    { brk := some held, ret := some alias, inLoop := true } sc
    (locals, 9) (locals, 9) (locals, 9) memo memo memo ["brk008"] 0
    (by change ValuesV2.nextIndex ["brk008"] 0 ≤ 9; decide)
    (by
      rw [← Solidity.Correctness.Lowering.Total.derive_list_eq_lowerList _ none _ (Nat.lt_succ_self _)]
      rfl)
    (by
      rw [← Solidity.Correctness.Lowering.Total.derive_list_eq_lowerList _ none _ (Nat.lt_succ_self _)]
      rfl)
  simpa [Abrupt.union] using law.1

/-- A real successful conditional supplies both actual child receipts and counter bounds. -/
example (c : RawExpr) (alias : String) (sc : ElabScope) (locals : ECtx) (memo : CallMemo) :
    ∃ t' e' a b mid st m,
      ((((lowerList none [.brk]).run { ret := some alias, inLoop := true }).run sc).run
        (locals, 9)).run memo = .ok ((((t', a), mid), st), m) ∧
      ((((lowerList none [.brk]).run mid).run sc).run st).run m =
        .ok ((((e', b), { brk := some "brk9", ret := some alias, inLoop := true }),
          (locals, 10)), memo) ∧
      st.1 = locals ∧ m = memo ∧ 9 ≤ st.2 ∧ st.2 ≤ 10 := by
  obtain ⟨t', e', a, b, mid, st, m, ht, he, ho, ha, ctx1, ctx2, cache1, cache2,
      grow1, grow2, floor1, floor2⟩ :=
    ite_success_reserved none c [.brk] [.brk]
      (.ite c [RawStmt.setBool "brk9" true] [RawStmt.setBool "brk9" true]) [.brk]
      { ret := some alias, inLoop := true }
      { brk := some "brk9", ret := some alias, inLoop := true } sc
      (locals, 9) (locals, 10) memo memo ["brk008"] 0
      (by change ValuesV2.nextIndex ["brk008"] 0 ≤ 9; decide)
      (by
        rw [← Solidity.Correctness.Lowering.Total.derive_stmt_eq_lowerStmt _ none _ (Nat.lt_succ_self _)]
        rfl)
  exact ⟨t', e', a, b, mid, st, m, ht, he, ctx1, cache1, grow1, grow2⟩

/-- Outside-loop extraction preserves aliases and forces an unchanged branch counter. -/
example (c : RawExpr) (held alias : String) (sc : ElabScope) (locals : ECtx) (memo : CallMemo) :
    ∃ t' e' a b mid st m,
      ((((lowerList none [RawStmt.setBool "z" true]).run
        { brk := some held, ret := some alias }).run sc).run (locals, 9)).run memo =
        .ok ((((t', a), mid), st), m) ∧
      ((((lowerList none []).run mid).run sc).run st).run m =
        .ok ((((e', b), { brk := some held, ret := some alias }), (locals, 9)), memo) ∧
      st.2 = 9 ∧ st.1 = locals ∧ m = memo := by
  obtain ⟨t', e', a, b, mid, st, m, ht, he, ho, ha, ctx1, ctx2, cache1, cache2,
      grow1, grow2, floor1, floor2⟩ :=
    ite_success_reserved none c [RawStmt.setBool "z" true] []
      (.ite c [RawStmt.setBool "z" true] []) []
      { brk := some held, ret := some alias } { brk := some held, ret := some alias } sc
      (locals, 9) (locals, 9) memo memo ["brk008"] 0
      (by change ValuesV2.nextIndex ["brk008"] 0 ≤ 9; decide)
      (by
        rw [← Solidity.Correctness.Lowering.Total.derive_stmt_eq_lowerStmt _ none _ (Nat.lt_succ_self _)]
        rfl)
  exact ⟨t', e', a, b, mid, st, m, ht, he, Nat.le_antisymm grow2 grow1, ctx1, cache1⟩

/-- A guarded list exposes actual head/tail receipts with both reservation floors. -/
example (alias : String) (sc : ElabScope) (locals : ECtx) (memo : CallMemo) :
    ∃ head ah mid st m tail tailKinds next st2 m2,
      ((((lowerStmt none (.block [.cont])).run { ret := some alias, inLoop := true }).run
        sc).run (locals, 9)).run memo = .ok ((((head, ah), mid), st), m) ∧
      ((((lowerList none [RawStmt.setBool "z" true]).run mid).run sc).run st).run m =
        .ok ((((tail, tailKinds), next), st2), m2) ∧ 9 ≤ st.2 ∧ 9 ≤ st2.2 := by
  obtain ⟨head, ah, mid, st, m, headRun, ctx1, cache1, grow1, floor1,
      ctxRoot, cacheRoot, tailCalled⟩ :=
    list_success_prefixes_reserved none (.block [.cont]) [RawStmt.setBool "z" true]
      [.block [RawStmt.setBool "cnt9" true],
        .ite (.unop .not (.name "cnt9")) [RawStmt.setBool "z" true] []] [.cnt]
      { ret := some alias, inLoop := true }
      { cnt := some "cnt9", ret := some alias, inLoop := true } sc
      (locals, 9) (locals, 10) memo memo ["cnt008"] 0
      (by change ValuesV2.nextIndex ["cnt008"] 0 ≤ 9; decide)
      (by
        rw [← Solidity.Correctness.Lowering.Total.derive_list_eq_lowerList _ none _ (Nat.lt_succ_self _)]
        rfl)
  obtain ⟨tail, tailKinds, next, st2, m2, tailRun, ctx2, cache2, grow2, floor2⟩ :=
    tailCalled (Or.inr rfl)
  change 9 ≤ st.2 at floor1
  change 9 ≤ st2.2 at floor2
  exact ⟨head, ah, mid, st, m, tail, tailKinds, next, st2, m2, headRun, tailRun, floor1, floor2⟩

/-- Quiet metadata still calls the tail after a syntactic return outside a loop. -/
example (held alias : String) (sc : ElabScope) (locals : ECtx) (memo : CallMemo) :
    ∃ head ah mid st m tail tailKinds next st2 m2,
      ((((lowerStmt (some []) (.ret none)).run { brk := some held, ret := some alias }).run
        sc).run (locals, 9)).run memo = .ok ((((head, ah), mid), st), m) ∧
      ah.isEmpty = true ∧
      ((((lowerList (some []) [RawStmt.setBool "z" true]).run mid).run sc).run st).run m =
        .ok ((((tail, tailKinds), next), st2), m2) ∧ st.2 = 9 ∧ 9 ≤ st2.2 := by
  obtain ⟨head, ah, mid, st, m, headRun, ctx1, cache1, grow1, floor1,
      ctxRoot, cacheRoot, tailCalled⟩ :=
    list_success_prefixes_reserved (some []) (.ret none) [RawStmt.setBool "z" true]
      [.ret none, RawStmt.setBool "z" true] []
      { brk := some held, ret := some alias } { brk := some held, ret := some alias } sc
      (locals, 9) (locals, 9) memo memo ["brk008"] 0
      (by change ValuesV2.nextIndex ["brk008"] 0 ≤ 9; decide)
      (by
        rw [← Solidity.Correctness.Lowering.Total.derive_list_eq_lowerList _ (some []) _ (Nat.lt_succ_self _)]
        rfl)
  have headKnown : ((((lowerStmt (some []) (.ret none)).run
      { brk := some held, ret := some alias }).run sc).run (locals, 9)).run memo =
      .ok ((((RawStmt.ret none, []), { brk := some held, ret := some alias }), (locals, 9)), memo) := by
    rw [← Solidity.Correctness.Lowering.Total.derive_stmt_eq_lowerStmt _ (some []) _ (Nat.lt_succ_self _)]
    rfl
  have pairs := headKnown.symm.trans headRun
  simp only [Except.ok.injEq, Prod.mk.injEq] at pairs
  have hAH : ([] : List Abrupt) = ah := pairs.1.1.1.2
  have hState : (locals, 9) = st := pairs.1.2
  have quiet : ah.isEmpty = true := by rw [← hAH]; rfl
  obtain ⟨tail, tailKinds, next, st2, m2, tailRun, ctx2, cache2, grow2, floor2⟩ :=
    tailCalled (Or.inl quiet)
  change 9 ≤ st2.2 at floor2
  exact ⟨head, ah, mid, st, m, tail, tailKinds, next, st2, m2, headRun, quiet, tailRun,
    (congrArg Prod.snd hState).symm, floor2⟩

/-- An abrupt jump succeeds without calling a tail that would otherwise refuse. -/
example (alias : String) (sc : ElabScope) (locals : ECtx) (memo : CallMemo) :
    ((((lowerList none [.brk, .ret none]).run { ret := some alias, inLoop := true }).run sc).run
      (locals, 9)).run memo = .ok (((([RawStmt.setBool "brk9" true], [Abrupt.brk]),
        { brk := some "brk9", ret := some alias, inLoop := true }), (locals, 10)), memo) ∧
    ((((lowerList none [.ret none]).run
      { brk := some "brk9", ret := some alias, inLoop := true }).run sc).run
      (locals, 10)).run memo = .error "`return` outside a function's body" := by
  constructor
  all_goals
    rw [← Solidity.Correctness.Lowering.Total.derive_list_eq_lowerList _ none _ (Nat.lt_succ_self _)]
    rfl

/-- A nested direct loop exposes its actual body under reset break/continue flags. -/
example (b c r : String) (sc : ElabScope) (locals : ECtx) (memo : CallMemo) :
    ∃ body kinds flags st m,
      ((((lowerList none [.brk]).run (entry
        { brk := some b, cnt := some c, ret := some r, inLoop := true })).run sc).run
        (locals, 9)).run memo =
        .ok ((((body, kinds), flags), st), m) ∧ st.1 = locals ∧ m = memo ∧ 9 ≤ st.2 := by
  let outer : LoopFlags := { brk := some b, cnt := some c, ret := some r, inLoop := true }
  have parent : ∃ out ab final,
      ((((lowerLoop none (.loop {} (.bool true) [.brk])).run outer).run sc).run
        (locals, 9)).run memo = .ok ((((out, ab), final), (locals, 10)), memo) := by
    exact ⟨_, _, _, by
      rw [← Solidity.Correctness.Lowering.Total.derive_loop_eq_lowerLoop _ none _ (Nat.lt_succ_self _)]
      rfl⟩
  obtain ⟨out, ab, final, run⟩ := parent
  have receipt := loop_success_prefixes_reserved none (.loop {} (.bool true) [.brk]) out ab
    outer final sc (locals, 9) (locals, 10) memo memo ["brk008"] 0
    (by change ValuesV2.nextIndex ["brk008"] 0 ≤ 9; decide) run
  obtain ⟨body, kinds, flags, st, m, bodyRun, ctx, cache, grow, floor⟩ := receipt
  change 9 ≤ st.2 at floor
  exact ⟨body, kinds, flags, st, m, bodyRun, ctx, cache, floor⟩

/-- An effectful while guard exposes its actual rewrite call with unchanged input state. -/
example (alias : String) (sc : ElabScope) (locals : ECtx) (memo : CallMemo) :
    ∃ out ab final,
      ((((lowerLoop none (LowerKernel.loopRewrite (.whileLoop {}
        (.binop .lt (.incDec .postInc (.name "i")) (.num 1)) []))).run
        { ret := some alias, inLoop := true }).run sc).run (locals, 9)).run memo =
        .ok ((((out, ab), final), (locals, 10)), memo) := by
  let input := RawStmt.whileLoop {} (.binop .lt (.incDec .postInc (.name "i")) (.num 1)) []
  have parent : ∃ out ab final,
      ((((lowerLoop none input).run { ret := some alias, inLoop := true }).run sc).run
        (locals, 9)).run memo = .ok ((((out, ab), final), (locals, 10)), memo) := by
    exact ⟨_, _, _, by
      rw [LowerKernel.fixed.2.2, Solidity.Correctness.Lowering.Total.Coverage.loopStep_rewrite _ _ none input
        (by simp [input, LowerKernel.loopGuard, LowerKernel.loopParts, RawExpr.hasIncDec, RawExpr.any])]
      rw [LowerKernel.fixed.2.2, Solidity.Correctness.Lowering.Total.Coverage.loopStep_finish _ _ none _
        (by simp [input, LowerKernel.loopGuard, LowerKernel.loopRewrite,
          LowerKernel.loopParts, RawExpr.hasIncDec, RawExpr.any])]
      rw [← Solidity.Correctness.Lowering.Total.derive_list_eq_lowerList _ none _ (Nat.lt_succ_self _)]
      rfl⟩
  obtain ⟨out, ab, final, run⟩ := parent
  have receipt := loop_success_prefixes_reserved none input out ab
    { ret := some alias, inLoop := true } final sc (locals, 9) (locals, 10) memo memo ["brk008"] 0
    (by change ValuesV2.nextIndex ["brk008"] 0 ≤ 9; decide) run
  refine ⟨out, ab, final, ?_⟩
  simpa [input, LowerKernel.loopGuard, LowerKernel.loopParts, RawExpr.hasIncDec, RawExpr.any] using receipt

/-- Actual fresh inside-loop block parent exposes its body. -/
example (alias : String) (sc : ElabScope) (locals : ECtx) (memo : CallMemo) :
    ∃ lowered kinds final,
      ((((lowerList none [.brk]).run { cnt := some alias, inLoop := true }).run sc).run (locals, 9)).run memo =
        .ok ((((lowered, kinds), final), (locals, 10)), memo) ∧ 9 ≤ 10 := by
  have parent : ∃ out ab final,
      ((((lowerStmt none (.block [.brk])).run { cnt := some alias, inLoop := true }).run sc).run (locals, 9)).run memo =
        .ok ((((out, ab), final), (locals, 10)), memo) := by
    exact ⟨_, _, _, by
      rw [← Solidity.Correctness.Lowering.Total.derive_stmt_eq_lowerStmt _ none _ (Nat.lt_succ_self _)]
      rfl⟩
  obtain ⟨out, ab, final, run⟩ := parent
  obtain ⟨lowered, kinds, child, _, _, _, _, _, floor⟩ :=
    ( block_success_reserved none [.brk] out ab
      { cnt := some alias, inLoop := true } final sc (locals, 9) (locals, 10) memo memo ["brk008"] 0
      (by change ValuesV2.nextIndex ["brk008"] 0 ≤ 9; decide) run)
  exact ⟨lowered, kinds, final, child, floor⟩

/-- Actual held outside-loop block parent exposes its body. -/
example (alias : String) (sc : ElabScope) (locals : ECtx) (memo : CallMemo) :
    ∃ lowered kinds final,
      ((((lowerList (some []) [.ret none]).run { brk := some alias }).run sc).run (locals, 9)).run memo =
        .ok ((((lowered, kinds), final), (locals, 9)), memo) ∧ 9 ≤ 9 := by
  have parent : ∃ out ab final,
      ((((lowerStmt (some []) (.block [.ret none])).run { brk := some alias }).run sc).run (locals, 9)).run memo =
        .ok ((((out, ab), final), (locals, 9)), memo) := by
    exact ⟨_, _, _, by
      rw [← Solidity.Correctness.Lowering.Total.derive_stmt_eq_lowerStmt _ (some []) _ (Nat.lt_succ_self _)]
      rfl⟩
  obtain ⟨out, ab, final, run⟩ := parent
  obtain ⟨lowered, kinds, child, _, _, _, _, _, floor⟩ :=
    ( block_success_reserved (some []) [.ret none] out ab
      { brk := some alias } final sc (locals, 9) (locals, 9) memo memo ["brk008"] 0
      (by change ValuesV2.nextIndex ["brk008"] 0 ≤ 9; decide) run)
  exact ⟨lowered, kinds, final, child, floor⟩

/-- Actual fresh inside-loop unchecked parent exposes its body. -/
example (alias : String) (sc : ElabScope) (locals : ECtx) (memo : CallMemo) :
    ∃ lowered kinds final,
      ((((lowerList none [.brk]).run { cnt := some alias, inLoop := true }).run sc).run (locals, 9)).run memo =
        .ok ((((lowered, kinds), final), (locals, 10)), memo) ∧ 9 ≤ 10 := by
  have parent : ∃ out ab final,
      ((((lowerStmt none (.unchecked [.brk])).run { cnt := some alias, inLoop := true }).run sc).run (locals, 9)).run memo =
        .ok ((((out, ab), final), (locals, 10)), memo) := by
    exact ⟨_, _, _, by
      rw [← Solidity.Correctness.Lowering.Total.derive_stmt_eq_lowerStmt _ none _ (Nat.lt_succ_self _)]
      rfl⟩
  obtain ⟨out, ab, final, run⟩ := parent
  obtain ⟨lowered, kinds, child, _, _, _, _, _, floor⟩ :=
    ( unchecked_success_reserved none [.brk] out ab
      { cnt := some alias, inLoop := true } final sc (locals, 9) (locals, 10) memo memo ["brk008"] 0
      (by change ValuesV2.nextIndex ["brk008"] 0 ≤ 9; decide) run)
  exact ⟨lowered, kinds, final, child, floor⟩

/-- Actual held outside-loop unchecked parent exposes its body. -/
example (alias : String) (sc : ElabScope) (locals : ECtx) (memo : CallMemo) :
    ∃ lowered kinds final,
      ((((lowerList (some []) [.ret none]).run { brk := some alias }).run sc).run (locals, 9)).run memo =
        .ok ((((lowered, kinds), final), (locals, 9)), memo) ∧ 9 ≤ 9 := by
  have parent : ∃ out ab final,
      ((((lowerStmt (some []) (.unchecked [.ret none])).run { brk := some alias }).run sc).run (locals, 9)).run memo =
        .ok ((((out, ab), final), (locals, 9)), memo) := by
    exact ⟨_, _, _, by
      rw [← Solidity.Correctness.Lowering.Total.derive_stmt_eq_lowerStmt _ (some []) _ (Nat.lt_succ_self _)]
      rfl⟩
  obtain ⟨out, ab, final, run⟩ := parent
  obtain ⟨lowered, kinds, child, _, _, _, _, _, floor⟩ :=
    ( unchecked_success_reserved (some []) [.ret none] out ab
      { brk := some alias } final sc (locals, 9) (locals, 9) memo memo ["brk008"] 0
      (by change ValuesV2.nextIndex ["brk008"] 0 ≤ 9; decide) run)
  exact ⟨lowered, kinds, final, child, floor⟩

/-- Actual fresh inside-loop checked parent exposes its body. -/
example (alias : String) (sc : ElabScope) (locals : ECtx) (memo : CallMemo) :
    ∃ lowered kinds final,
      ((((lowerList none [.brk]).run { cnt := some alias, inLoop := true }).run sc).run (locals, 9)).run memo =
        .ok ((((lowered, kinds), final), (locals, 10)), memo) ∧ 9 ≤ 10 := by
  have parent : ∃ out ab final,
      ((((lowerStmt none (.checked .checking [.brk])).run { cnt := some alias, inLoop := true }).run sc).run (locals, 9)).run memo =
        .ok ((((out, ab), final), (locals, 10)), memo) := by
    exact ⟨_, _, _, by
      rw [← Solidity.Correctness.Lowering.Total.derive_stmt_eq_lowerStmt _ none _ (Nat.lt_succ_self _)]
      rfl⟩
  obtain ⟨out, ab, final, run⟩ := parent
  obtain ⟨lowered, kinds, child, _, _, _, _, _, floor⟩ :=
    ( checked_success_reserved .checking none [.brk] out ab
      { cnt := some alias, inLoop := true } final sc (locals, 9) (locals, 10) memo memo ["brk008"] 0
      (by change ValuesV2.nextIndex ["brk008"] 0 ≤ 9; decide) run)
  exact ⟨lowered, kinds, final, child, floor⟩

/-- Actual held outside-loop checked parent exposes its body. -/
example (alias : String) (sc : ElabScope) (locals : ECtx) (memo : CallMemo) :
    ∃ lowered kinds final,
      ((((lowerList (some []) [.ret none]).run { brk := some alias }).run sc).run (locals, 9)).run memo =
        .ok ((((lowered, kinds), final), (locals, 9)), memo) ∧ 9 ≤ 9 := by
  have parent : ∃ out ab final,
      ((((lowerStmt (some []) (.checked .checking [.ret none])).run { brk := some alias }).run sc).run (locals, 9)).run memo =
        .ok ((((out, ab), final), (locals, 9)), memo) := by
    exact ⟨_, _, _, by
      rw [← Solidity.Correctness.Lowering.Total.derive_stmt_eq_lowerStmt _ (some []) _ (Nat.lt_succ_self _)]
      rfl⟩
  obtain ⟨out, ab, final, run⟩ := parent
  obtain ⟨lowered, kinds, child, _, _, _, _, _, floor⟩ :=
    ( checked_success_reserved .checking (some []) [.ret none] out ab
      { brk := some alias } final sc (locals, 9) (locals, 9) memo memo ["brk008"] 0
      (by change ValuesV2.nextIndex ["brk008"] 0 ≤ 9; decide) run)
  exact ⟨lowered, kinds, final, child, floor⟩
/-- Actual outside try accepts a nested-loop jump and retains held aliases. -/
example (b c r : String) (sc : ElabScope) (locals : ECtx) (memo : CallMemo) :
    ∃ lowered kinds f1 s1 m1 lowered4 kinds4 f3 s3 m3 f4,
      ((((lowerList none [.loop {} (.bool true) [.brk]]).run { brk := some b, cnt := some c, ret := some r }).run sc).run (locals, 9)).run memo =
        .ok ((((lowered, kinds), f1), s1), m1) ∧
      ((((lowerList none []).run f3).run sc).run s3).run m3 =
        .ok ((((lowered4, kinds4), f4), (locals, 10)), memo) ∧ 9 ≤ s1.2 ∧ 9 ≤ s3.2 := by
  let source := RawStmt.tryCall (.name "receiver") "f" [] [] [.loop {} (.bool true) [.brk]] [] none [] []
  let outer : LoopFlags := { brk := some b, cnt := some c, ret := some r }
  have parent : ∃ out ab final,
      ((((lowerStmt none source).run outer).run sc).run (locals, 9)).run memo =
        .ok ((((out, ab), final), (locals, 10)), memo) := by
    exact ⟨_, _, _, by
      rw [← Solidity.Correctness.Lowering.Total.derive_stmt_eq_lowerStmt _ none _ (Nat.lt_succ_self _)]
      rfl⟩
  obtain ⟨out, ab, final, run⟩ := parent
  obtain ⟨ok', err', pnc', other', a, ax, ay, az, f1, f2, f3, f4, s1, s2, s3, m1, m2, m3,
    h1, h2, h3, h4, rest⟩ := try_success_clauses_reserved none (.name "receiver") "f" [] []
      [.loop {} (.bool true) [.brk]] [] none [] [] out ab outer final sc
      (locals, 9) (locals, 10) memo memo ["brk008"] 0
      (by change ValuesV2.nextIndex ["brk008"] 0 ≤ 9; decide) run
  rcases rest with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, floor1, _, floor3, _⟩
  exact ⟨ok', a, f1, s1, m1, other', az, f3, s3, m3, f4, h1, h4, floor1, floor3⟩

/-- Exact inside try equation for four allocating do clauses, retaining the opaque classifier. -/
example (b c r : String) (sc : ElabScope) (locals : ECtx) (memo : CallMemo) :
    ∃ out ab final,
      ((((lowerStmt none (.tryCall (.name "receiver") "f" [] [] [.doWhile {} [] (.bool true)] [.doWhile {} [] (.bool true)] none [.doWhile {} [] (.bool true)] [.doWhile {} [] (.bool true)])).run
        { brk := some b, cnt := some c, ret := some r, inLoop := true }).run sc).run (locals, 9)).run memo =
      if (RawStmt.tryCall (.name "receiver") "f" [] [] [.doWhile {} [] (.bool true)] [.doWhile {} [] (.bool true)] none [.doWhile {} [] (.bool true)] [.doWhile {} [] (.bool true)]).hasJump then
        .error "`break`, `continue` or `return` inside `try` inside a loop"
      else .ok ((((out, ab), final), (locals, 13)), memo) := by
  exact ⟨_, _, _, by
    cases jump : (RawStmt.tryCall (.name "receiver") "f" [] [] [.doWhile {} [] (.bool true)] [.doWhile {} [] (.bool true)] none [.doWhile {} [] (.bool true)] [.doWhile {} [] (.bool true)]).hasJump with
    | false =>
      rw [try_site none _ rfl (.name "receiver") "f" [] [] [.doWhile {} [] (.bool true)] [.doWhile {} [] (.bool true)] none [.doWhile {} [] (.bool true)] [.doWhile {} [] (.bool true)] jump]
      rw [outside_run]
      simp only [Bool.false_eq_true, ↓reduceIte]
      simp only [← Solidity.Correctness.Lowering.Total.derive_list_eq_lowerList
        (LowerKernel.listMeasure [.doWhile {} [] (.bool true)] + 1) none [.doWhile {} [] (.bool true)] (Nat.lt_succ_self _)]
      rfl
    | true =>
      rw [LowerKernel.fixed.2.1]
      simp [LowerKernel.stmtStep, LowerKernel.stmtInside, jump] <;> rfl⟩

/-- Exact inside try equation for nested-loop jump clause, retaining the opaque classifier. -/
example (b c r : String) (sc : ElabScope) (locals : ECtx) (memo : CallMemo) :
    ∃ out ab final,
      ((((lowerStmt none (.tryCall (.name "receiver") "f" [] [] [.loop {} (.bool true) [.brk]] [] none [] [])).run
        { brk := some b, cnt := some c, ret := some r, inLoop := true }).run sc).run (locals, 9)).run memo =
      if (RawStmt.tryCall (.name "receiver") "f" [] [] [.loop {} (.bool true) [.brk]] [] none [] []).hasJump then
        .error "`break`, `continue` or `return` inside `try` inside a loop"
      else .ok ((((out, ab), final), (locals, 10)), memo) := by
  exact ⟨_, _, _, by
    cases jump : (RawStmt.tryCall (.name "receiver") "f" [] [] [.loop {} (.bool true) [.brk]] [] none [] []).hasJump with
    | false =>
      rw [try_site none _ rfl (.name "receiver") "f" [] [] [.loop {} (.bool true) [.brk]] [] none [] [] jump]
      rw [outside_run]
      simp only [Bool.false_eq_true, ↓reduceIte]
      simp only [← Solidity.Correctness.Lowering.Total.derive_list_eq_lowerList
        (LowerKernel.listMeasure [.loop {} (.bool true) [.brk]] + 1) none [.loop {} (.bool true) [.brk]] (Nat.lt_succ_self _),
        ← Solidity.Correctness.Lowering.Total.derive_list_eq_lowerList
        (LowerKernel.listMeasure [] + 1) none [] (Nat.lt_succ_self _)]
      rfl
    | true =>
      rw [LowerKernel.fixed.2.1]
      simp [LowerKernel.stmtStep, LowerKernel.stmtInside, jump] <;> rfl⟩

/-- The actual statement phase enters a nested break loop and allocates from counter9. -/
example (b c r : String) (sc : ElabScope) (locals : ECtx) (memo : CallMemo) :
    ∃ out ab final,
      ((((lowerStmt none (.loop {} (.bool true) [.brk])).run
        { brk := some b, cnt := some c, ret := some r, inLoop := true }).run sc).run
          (locals, 9)).run memo = .ok ((((out, ab), final), (locals, 10)), memo) := by
  exact ⟨_, _, _, by
    rw [loop_stmt_dispatch none _ rfl,
      ← Solidity.Correctness.Lowering.Total.derive_loop_eq_lowerLoop _ none _ (Nat.lt_succ_self _)]
    rfl⟩

/-- Callee reset can refuse even when every caller spelling is held and the caller is inside. -/
example [FreshNames] (b c r : String) (sc : ElabScope) (locals : ECtx)
    (counter : Nat) (memo : CallMemo) :
    ((((LowerM.outside (lowerStmt none .brk)).run
      { brk := some b, cnt := some c, ret := some r, inLoop := true }).run sc).run
        (locals, counter)).run memo = .error "`break` outside a loop" := by
  apply (outside_error_iff _ _ sc (locals, counter) memo _).mpr
  exact brk_outside none {} rfl sc locals counter memo

/-- A refusing head does not require the following loop to lower successfully. -/
example [FreshNames] (b c r : String) (sc : ElabScope) (locals : ECtx)
    (counter : Nat) (memo : CallMemo) :
    ((((lowerList none [.brk, .loop {} (.bool true) [.cont]]).run
      { brk := some b, cnt := some c, ret := some r }).run sc).run
        (locals, counter)).run memo = .error "`break` outside a loop" := by
  apply (list_error_iff _ _ _ _ sc (locals, counter) memo _).mpr
  exact Or.inl (brk_outside none _ rfl sc locals counter memo)

/-- Both guard forms allocate one fresh spelling, revisit it, retain a held alias,
then pass the exact resulting world to a refusing continuation. -/
example (condition : Option RawExpr) (alias retAlias : String)
    (sc : ElabScope) (locals : ECtx) (memo : CallMemo) :
    ∃ guard,
      ((((notAny [.brk, .cnt, .brk] condition).run
        { cnt := some alias, ret := some retAlias, inLoop := true }).run sc).run
          (locals, 9)).run memo =
        .ok (((guard,
          { brk := some "brk9", cnt := some alias, ret := some retAlias, inLoop := true }),
          (locals, 10)), memo) ∧
      ((((do let _ ← notAny [.brk, .cnt, .brk] condition
             throw "after guards" : LowerM Unit).run
        { cnt := some alias, ret := some retAlias, inLoop := true }).run sc).run
          (locals, 9)).run memo = .error "after guards" := by
  have success : ∃ guard,
      ((((notAny [.brk, .cnt, .brk] condition).run
        { cnt := some alias, ret := some retAlias, inLoop := true }).run sc).run
          (locals, 9)).run memo =
        .ok (((guard,
          { brk := some "brk9", cnt := some alias, ret := some retAlias, inLoop := true }),
          (locals, 10)), memo) := by
    cases condition with
    | none =>
      exact ⟨_, by simpa [orderedNames, selectStep, selected, base, install] using
        (notAny_ordered_bare [.brk, .cnt, .brk]
          { cnt := some alias, ret := some retAlias, inLoop := true } sc locals 9 memo)⟩
    | some c =>
      exact ⟨_, by simpa [orderedNames, selectStep, selected, base, install] using
        (notAny_ordered_condition [.brk, .cnt, .brk]
          { cnt := some alias, ret := some retAlias, inLoop := true } c sc locals 9 memo)⟩
  obtain ⟨guard, success⟩ := success
  refine ⟨guard, success, ?_⟩
  apply (run_bind_error_iff _ _ _ sc (locals, 9) memo "after guards").mpr
  exact Or.inr ⟨guard, _, (locals, 10), memo, success, rfl⟩

/-- Two visited break blocks share fresh brk9; the subsequent actual return refuses.
The reservation theorem supplies the refusing tail's entry floor, not a final error state. -/
example (cntAlias retAlias : String) (names : List String) (start : Nat)
    (floor : ValuesV2.nextIndex names start ≤ 9)
    (sc : ElabScope) (locals : ECtx) (memo : CallMemo) :
    let source := RawStmt.block [.block [.brk], .block [.brk]]
    let fl : LoopFlags := { cnt := some cntAlias, ret := some retAlias, inLoop := true }
    let final : LoopFlags :=
      { brk := some "brk9", cnt := some cntAlias, ret := some retAlias, inLoop := true }
    ((((lowerList none [source, .ret none]).run fl).run sc).run (locals, 9)).run memo =
      .error "`return` outside a function's body" ∧
    ∃ head ah,
      ((((lowerStmt none source).run fl).run sc).run (locals, 9)).run memo =
        .ok ((((head, ah), final), (locals, 10)), memo) ∧
      ∃ head' ah' mid st m,
        ((((lowerStmt none source).run fl).run sc).run (locals, 9)).run memo =
          .ok ((((head', ah'), mid), st), m) ∧
        st.1 = locals ∧ m = memo ∧ 9 ≤ st.2 ∧
        ValuesV2.nextIndex names start ≤ st.2 ∧
        (ah'.isEmpty = true ∨ source.isJump = false) ∧
        ((((lowerList none [.ret none]).run mid).run sc).run st).run m =
          .error "`return` outside a function's body" := by
  dsimp only
  have child : ∃ head ah,
      ((((lowerStmt none (.block [.block [.brk], .block [.brk]])).run
        { cnt := some cntAlias, ret := some retAlias, inLoop := true }).run sc).run
          (locals, 9)).run memo =
        .ok ((((head, ah),
          { brk := some "brk9", cnt := some cntAlias, ret := some retAlias, inLoop := true }),
          (locals, 10)), memo) := by
    refine ⟨.block [.block [.setBool "brk9" true],
      .ite (.unop .not (.name "brk9")) [.block [.setBool "brk9" true]] []], [.brk], ?_⟩
    rw [← Solidity.Correctness.Lowering.Total.derive_stmt_eq_lowerStmt _ none _
      (Nat.lt_succ_self _)]
    rfl
  obtain ⟨head, ah, child⟩ := child
  have tail : ((((lowerList none [.ret none]).run
      { brk := some "brk9", cnt := some cntAlias, ret := some retAlias, inLoop := true }).run
        sc).run (locals, 10)).run memo = .error "`return` outside a function's body" := by
    rw [← Solidity.Correctness.Lowering.Total.derive_list_eq_lowerList _ none _
      (Nat.lt_succ_self _)]
    rfl
  have parent := (list_error_iff none (.block [.block [.brk], .block [.brk]]) [.ret none]
    { cnt := some cntAlias, ret := some retAlias, inLoop := true } sc (locals, 9) memo
    "`return` outside a function's body").mpr
      (Or.inr ⟨head, ah, _, (locals, 10), memo, child, Or.inr rfl, tail⟩)
  refine ⟨parent, head, ah, child, ?_⟩
  rcases list_error_prefix_reserved _ _ _ _ sc (locals, 9) memo _ names start floor parent
    with bad | receipt
  · rw [child] at bad
    cases bad
  · exact receipt

/-- An actual abrupt jump suppresses a tail which would itself refuse. -/
example [FreshNames] (alias : String) (sc : ElabScope) (locals : ECtx)
    (counter : Nat) (memo : CallMemo) :
    ((((lowerList none [.brk, .ret none]).run
      { brk := some alias, inLoop := true }).run sc).run (locals, counter)).run memo ≠
        .error "`return` outside a function's body" := by
  have child : ((((lowerStmt none .brk).run
      { brk := some alias, inLoop := true }).run sc).run (locals, counter)).run memo =
        .ok ((((RawStmt.setBool alias true, [.brk]),
          { brk := some alias, inLoop := true }), (locals, counter)), memo) := by
    rw [brk_site none _ rfl, flag_reuse .brk _ alias sc locals counter memo rfl]
    rfl
  intro run
  rcases (list_error_iff none .brk [.ret none] _ sc (locals, counter) memo _).mp run
    with bad | ⟨head, ah, mid, st, m, headRun, called, tail⟩
  · rw [child] at bad
    cases bad
  · rw [child] at headRun
    simp only [Except.ok.injEq, Prod.mk.injEq] at headRun
    rcases headRun with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    simp [RawStmt.isJump] at called

/-- A false runtime condition does not skip static lowering of either branch:
the then branch allocates brk9, and the else return refuses from that exact state. -/
example (cntAlias retAlias : String) (names : List String) (start : Nat)
    (floor : ValuesV2.nextIndex names start ≤ 9)
    (sc : ElabScope) (locals : ECtx) (memo : CallMemo) :
    let fl : LoopFlags := { cnt := some cntAlias, ret := some retAlias, inLoop := true }
    ((((lowerStmt none (.ite (.bool false) [.brk] [.ret none])).run fl).run sc).run
      (locals, 9)).run memo = .error "`return` outside a function's body" ∧
    ∃ lowered kinds mid st m,
      ((((lowerList none [.brk]).run fl).run sc).run (locals, 9)).run memo =
        .ok ((((lowered, kinds), mid), st), m) ∧
      st.1 = locals ∧ m = memo ∧ 9 ≤ st.2 ∧
      ValuesV2.nextIndex names start ≤ st.2 ∧
      ((((lowerList none [.ret none]).run mid).run sc).run st).run m =
        .error "`return` outside a function's body" := by
  dsimp only
  have child : ((((lowerList none [.brk]).run
      { cnt := some cntAlias, ret := some retAlias, inLoop := true }).run sc).run
        (locals, 9)).run memo =
      .ok (((([RawStmt.setBool "brk9" true], [.brk]),
        { brk := some "brk9", cnt := some cntAlias, ret := some retAlias, inLoop := true }),
        (locals, 10)), memo) := by
    rw [← Solidity.Correctness.Lowering.Total.derive_list_eq_lowerList _ none _
      (Nat.lt_succ_self _)]
    rfl
  have tail : ((((lowerList none [.ret none]).run
      { brk := some "brk9", cnt := some cntAlias, ret := some retAlias, inLoop := true }).run
        sc).run (locals, 10)).run memo = .error "`return` outside a function's body" := by
    rw [← Solidity.Correctness.Lowering.Total.derive_list_eq_lowerList _ none _
      (Nat.lt_succ_self _)]
    rfl
  have parent := (ite_error_iff none (.bool false) [.brk] [.ret none]
    { cnt := some cntAlias, ret := some retAlias, inLoop := true } sc (locals, 9) memo
    "`return` outside a function's body").mpr
      (Or.inr ⟨_, _, _, (locals, 10), memo, child, tail⟩)
  refine ⟨parent, ?_⟩
  rcases ite_error_prefix_reserved none (.bool false) [.brk] [.ret none] _ sc (locals, 9)
    memo _ names start floor parent with bad | receipt
  · rw [child] at bad
    cases bad
  · exact receipt

/-- A block propagates refusal after its body has visited a fresh break prefix. -/
example [FreshNames] (cntAlias retAlias : String) (sc : ElabScope) (locals : ECtx)
    (memo : CallMemo) :
    ((((lowerStmt none (.block [.block [.brk], .ret none])).run
      { cnt := some cntAlias, ret := some retAlias, inLoop := true }).run sc).run
        (locals, 9)).run memo = .error "`return` outside a function's body" := by
  apply (block_error_iff _ _ _ sc (locals, 9) memo _).mpr
  rw [← Solidity.Correctness.Lowering.Total.derive_list_eq_lowerList _ none _
    (Nat.lt_succ_self _)]
  rfl

/-- An unchecked wrapper outside a loop does not make held break flags usable. -/
example [FreshNames] (alias : String) (sc : ElabScope) (locals : ECtx)
    (counter : Nat) (memo : CallMemo) :
    ((((lowerStmt none (.unchecked [.brk])).run { brk := some alias }).run sc).run
      (locals, counter)).run memo = .error "`break` outside a loop" := by
  apply (unchecked_error_iff _ _ _ sc (locals, counter) memo _).mpr
  rw [← Solidity.Correctness.Lowering.Total.derive_list_eq_lowerList _ none _
    (Nat.lt_succ_self _)]
  rfl

/-- Checked wrappers retain their body's actual refusal for every arithmetic mode. -/
example [FreshNames] (mode : OFMode) (alias : String) (sc : ElabScope) (locals : ECtx)
    (counter : Nat) (memo : CallMemo) :
    ((((lowerStmt none (.checked mode [.ret none])).run
      { ret := some alias, inLoop := true }).run sc).run (locals, counter)).run memo =
        .error "`return` outside a function's body" := by
  apply (checked_error_iff mode _ _ _ sc (locals, counter) memo _).mpr
  rw [← Solidity.Correctness.Lowering.Total.derive_list_eq_lowerList _ none _
    (Nat.lt_succ_self _)]
  rfl

/-- An actual fresh-or-reused flag visit followed by empty lowering cannot refuse. -/
example [FreshNames] (k : Abrupt) (rs : Option (List String)) (fl : LoopFlags)
    (sc : ElabScope) (before : ECtx × Nat) (memo : CallMemo) (why : String) :
    ((((do let _ ← LoopFlags.flag k; lowerList rs []).run fl).run sc).run before).run
      memo ≠ .error why := by
  intro bad
  rcases (run_bind_error_iff _ _ fl sc before memo why).mp bad with
    failed | ⟨_, mid, st, m, _, failed⟩
  · exact flag_ne_error k fl sc before memo why failed
  · exact list_nil_ne_error rs mid sc st m why failed

/-- Outside tries visit clauses in order; eight choices exercise all four first-failure positions. -/
example [FreshNames] (first second third : Bool) (b c r : String)
    (sc : ElabScope) (locals : ECtx) (counter : Nat) (memo : CallMemo) :
    let prefixBody := [RawStmt.loop {} (.bool true) [.brk]]
    ((((lowerStmt none (.tryCall (.name "callee") "f" [] []
      (if first then [.brk] else prefixBody) (if second then [.brk] else prefixBody) none
      (if third then [.brk] else prefixBody) [.brk])).run
        { brk := some b, cnt := some c, ret := some r }).run sc).run
          (locals, counter)).run memo = .error "`break` outside a loop" := by
  dsimp only
  cases first <;> cases second <;> cases third
  all_goals
    rw [← Solidity.Correctness.Lowering.Total.derive_stmt_eq_lowerStmt _ none _
      (Nat.lt_succ_self _)]
    rfl

/-- The fourth clause refuses after three actual allocating loop prefixes; the theorem
supplies the caller floor at all three exact successful-prefix boundaries. -/
example [FreshNames] (b c r : String) (names : List String) (start counter : Nat)
    (floor : ValuesV2.nextIndex names start ≤ counter)
    (sc : ElabScope) (locals : ECtx) (memo : CallMemo) :
    let body := [RawStmt.loop {} (.bool true) [.brk]]
    let fl : LoopFlags := { brk := some b, cnt := some c, ret := some r }
    ((((lowerStmt none (.tryCall (.name "callee") "f" [] [] body body none body [.brk])).run
      fl).run sc).run (locals, counter)).run memo = .error "`break` outside a loop" ∧
    ∃ x1 x2 x3 : List RawStmt × List Abrupt,
      ((((lowerList none body).run fl).run sc).run (locals, counter)).run memo =
        .ok (((x1, fl), (locals, counter + 1)), memo) ∧
      ((((lowerList none body).run fl).run sc).run (locals, counter + 1)).run memo =
        .ok (((x2, fl), (locals, counter + 2)), memo) ∧
      ((((lowerList none body).run fl).run sc).run (locals, counter + 2)).run memo =
        .ok (((x3, fl), (locals, counter + 3)), memo) ∧
      ValuesV2.nextIndex names start ≤ counter + 1 ∧
      ValuesV2.nextIndex names start ≤ counter + 2 ∧
      ValuesV2.nextIndex names start ≤ counter + 3 := by
  dsimp only
  let fl : LoopFlags := { brk := some b, cnt := some c, ret := some r }
  have succeeds (n : Nat) : ∃ x : List RawStmt × List Abrupt,
      ((((lowerList none [.loop {} (.bool true) [.brk]]).run fl).run sc).run
        (locals, n)).run memo = .ok (((x, fl), (locals, n + 1)), memo) := by
    rw [← Solidity.Correctness.Lowering.Total.derive_list_eq_lowerList _ none _
      (Nat.lt_succ_self _)]
    exact ⟨_, rfl⟩
  obtain ⟨⟨x1, a1⟩, h1⟩ := succeeds counter
  obtain ⟨⟨x2, a2⟩, h2⟩ := succeeds (counter + 1)
  obtain ⟨⟨x3, a3⟩, h3⟩ := succeeds (counter + 2)
  have last : ((((lowerList none [.brk]).run fl).run sc).run
      (locals, counter + 3)).run memo = .error "`break` outside a loop" := by
    apply (list_error_iff none .brk [] fl sc _ memo _).mpr
    exact Or.inl (brk_outside none fl rfl sc locals _ memo)
  have parent := (try_error_clauses_iff none (.name "callee") "f" [] []
    [.loop {} (.bool true) [.brk]] [.loop {} (.bool true) [.brk]] none
    [.loop {} (.bool true) [.brk]] [.brk] fl sc (locals, counter) memo
    "`break` outside a loop").mpr (Or.inr ⟨by simp [fl],
      Or.inr ⟨x1, a1, fl, (locals, counter + 1), memo, h1,
      Or.inr ⟨x2, a2, fl, (locals, counter + 2), memo, h2,
      Or.inr ⟨x3, a3, fl, (locals, counter + 3), memo, h3, last⟩⟩⟩⟩)
  refine ⟨parent, (x1, a1), (x2, a2), (x3, a3), h1, h2, h3, ?_⟩
  rcases try_error_prefixes_reserved none (.name "callee") "f" [] []
    [.loop {} (.bool true) [.brk]] [.loop {} (.bool true) [.brk]] none
    [.loop {} (.bool true) [.brk]] [.brk] fl sc (locals, counter) memo _ names start floor parent
    with rejected | ⟨noJump, cases⟩
  · simp [fl] at rejected
  · simp only [show fl.inLoop = false from rfl, Bool.false_eq_true, ↓reduceIte] at cases
    rcases cases with bad | ⟨ok', a, f1, s1, m1, q1, ctx1, cache1, grow1, floor1, rest1⟩
    · rw [h1] at bad
      cases bad
    · rw [h1] at q1
      simp only [Except.ok.injEq, Prod.mk.injEq] at q1
      rcases q1 with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      rcases rest1 with bad | ⟨err', a2, f2, s2, m2, q2, ctx2, cache2, grow2, floor2, rest2⟩
      · rw [h2] at bad
        cases bad
      · rw [h2] at q2
        simp only [Except.ok.injEq, Prod.mk.injEq] at q2
        rcases q2 with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
        rcases rest2 with bad | ⟨pnc', a3, f3, s3, m3, q3, ctx3, cache3, grow3, floor3, tail⟩
        · rw [h3] at bad
          cases bad
        · rw [h3] at q3
          simp only [Except.ok.injEq, Prod.mk.injEq] at q3
          rcases q3 with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
          exact ⟨floor1, floor2, floor3⟩

/-- Both classifier outcomes are retained: rejection, or a child refusing from reset flags. -/
example [FreshNames] (b c r : String) (sc : ElabScope) (locals : ECtx)
    (counter : Nat) (memo : CallMemo) :
    let source := RawStmt.tryCall (.name "callee") "f" [] [] [.brk] [] none [] []
    ((((lowerStmt none source).run
      { brk := some b, cnt := some c, ret := some r, inLoop := true }).run sc).run
        (locals, counter)).run memo = .error (if source.hasJump then
          "`break`, `continue` or `return` inside `try` inside a loop" else "`break` outside a loop") := by
  dsimp only
  cases jump : (RawStmt.tryCall (.name "callee") "f" [] [] [.brk] [] none [] []).hasJump with
  | true =>
    apply (try_error_action_iff _ _ _ _ _ _ _ _ _ _ _ sc (locals, counter) memo _).mpr
    exact Or.inl ⟨rfl, jump, rfl⟩
  | false =>
    apply (try_error_action_iff _ _ _ _ _ _ _ _ _ _ _ sc (locals, counter) memo _).mpr
    refine Or.inr ⟨fun _ => jump, ?_⟩
    apply (run_bind_error_iff _ _ {} sc (locals, counter) memo _).mpr
    exact Or.inl ((list_error_iff none .brk [] {} sc (locals, counter) memo _).mpr
      (Or.inl (brk_outside none {} rfl sc locals counter memo)))

/-- Refusal after a body flag write and capture propagates through every finisher form. -/
example [FreshNames] (spec : RawLoopSpec) (c : RawExpr) (init upd : List RawStmt)
    (isDo : Bool) (alias why : String) (outer : LoopFlags) (sc : ElabScope)
    (locals : ECtx) (n : Nat) (memo : CallMemo) :
    ((((LowerKernel.loopFinish spec c init upd isDo (do
      set ({ cnt := some alias, inLoop := true } : LoopFlags); let _ ← freshCapture "prefix"
      throw why)).run outer).run sc).run (locals, n)).run memo = .error why := by
  apply (loopFinish_error_iff _ _ _ _ _ _ outer sc (locals, n) memo why).mpr
  rfl

/-- A do-loop enters loop mode before a functionless return refuses beside held aliases. -/
example [FreshNames] (outer : LoopFlags) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    ((((lowerLoop none (.doWhile {} [.ret none] (.bool false))).run outer).run sc).run st).run memo =
      .error "`return` outside a function's body" := by
  apply (loop_error_iff _ _ outer sc st memo _).mpr
  dsimp only [LowerKernel.loopGuard, LowerKernel.loopParts, LowerKernel.loopBody]
  rw [← Solidity.Correctness.Lowering.Total.derive_list_eq_lowerList _ none _ (Nat.lt_succ_self _)]
  rfl

/-- Actual body capture advances the replay world, preserving the original outer flags. -/
example [FreshNames] (spec : RawLoopSpec) (c : RawExpr) (init upd : List RawStmt) (isDo : Bool)
    (outer flags : LoopFlags) (sc : ElabScope) (locals : ECtx) (n : Nat) (memo : CallMemo) :
    let body : LowerM (List RawStmt × List Abrupt) := do
      set flags; let _ ← freshCapture "prefix"; pure ([], [.brk, .ret, .cnt, .brk])
    ((((LowerKernel.loopFinish spec c init upd isDo body).run outer).run sc).run (locals, n)).run memo =
    ((((LowerKernel.loopFinish spec c init upd isDo (do
      set flags; pure ([], [.brk, .ret, .cnt, .brk]))).run outer).run sc).run (locals, n + 1)).run memo := by
  dsimp only
  exact loopFinish_body_run_ok _ _ _ _ _ _ outer flags sc (locals, n) (locals, n + 1) memo memo _ rfl


end Solidity.Examples.Lowering.Total.Pipeline.Allocation.LoopFlagSites

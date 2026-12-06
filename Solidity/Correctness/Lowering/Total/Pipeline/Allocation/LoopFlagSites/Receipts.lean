import Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlagSites

namespace Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlagSites

/-- Actual block success is exactly its body receipt, with mode-dependent metadata. -/
theorem block_run_success_iff [FreshNames] (rs : Option (List String))
    (body : List RawStmt) (out : RawStmt) (ab : List Abrupt)
    (fl final : LoopFlags) (sc : ElabScope) (before after : ECtx × Nat)
    (memo memo' : CallMemo) :
    ((((lowerStmt rs (.block body)).run fl).run sc).run before).run memo =
      .ok ((((out, ab), final), after), memo') ↔
    ∃ lowered kinds,
      ((((lowerList rs body).run fl).run sc).run before).run memo =
        .ok ((((lowered, kinds), final), after), memo') ∧
      out = RawStmt.block lowered ∧ ab = if fl.inLoop then kinds else [] := by
  have site : ((((lowerStmt rs (.block body)).run fl).run sc).run before).run memo =
      ((((do let (b, a) ← lowerList rs body
             pure (RawStmt.block b, if fl.inLoop then a else []) : LowerM _).run fl).run sc).run before).run memo := by
    rw [LowerKernel.fixed.2.1]
    rcases fl with ⟨brk, cnt, ret, inLoop⟩
    cases inLoop <;> simp only [LowerKernel.stmtStep, LowerKernel.stmtOutside,
      LowerKernel.stmtInside, bind_assoc, pure_bind] <;> rfl
  constructor
  · intro run
    rw [site] at run
    obtain ⟨⟨b, a⟩, flags, st, m, child, finish⟩ :=
      (run_bind_success_iff _ _ fl final sc before after memo memo' (out, ab)).mp run
    change Except.ok ((((RawStmt.block b, if fl.inLoop then a else []), flags), st), m) =
      Except.ok ((((out, ab), final), after), memo') at finish
    simp only [Except.ok.injEq, Prod.mk.injEq] at finish
    rcases finish with ⟨⟨⟨⟨ho, ha⟩, hf⟩, hs⟩, hm⟩
    subst flags st m
    exact ⟨b, a, child, ho.symm, ha.symm⟩
  · rintro ⟨b, a, child, rfl, rfl⟩
    rw [site, run_bind_ok _ _ fl final sc before after memo memo' _ child]
    rfl

/-- A successful block exposes the actual body and derives its reservation floor. -/
theorem block_success_reserved [FreshNames] (rs : Option (List String))
    (body : List RawStmt) (out : RawStmt) (ab : List Abrupt)
    (fl final : LoopFlags) (sc : ElabScope) (before after : ECtx × Nat)
    (memo memo' : CallMemo) (names : List String) (start : Nat)
    (reserved : ValuesV2.nextIndex names start ≤ before.2)
    (run : ((((lowerStmt rs (.block body)).run fl).run sc).run before).run memo =
      .ok ((((out, ab), final), after), memo')) :
    ∃ lowered kinds,
      ((((lowerList rs body).run fl).run sc).run before).run memo =
        .ok ((((lowered, kinds), final), after), memo') ∧
      out = RawStmt.block lowered ∧ ab = (if fl.inLoop then kinds else []) ∧
      after.1 = before.1 ∧ memo' = memo ∧ before.2 ≤ after.2 ∧
      ValuesV2.nextIndex names start ≤ after.2 := by
  obtain ⟨lowered, kinds, child, ho, ha⟩ :=
    (block_run_success_iff rs body out ab fl final sc before after memo memo').mp run
  obtain ⟨ctx, grow, cache⟩ := LoopCounter.lowerList_preserves_flags rs body lowered kinds
    fl final sc before after memo memo' child
  exact ⟨lowered, kinds, child, ho, ha, ctx, cache, grow, Nat.le_trans reserved grow⟩

/-- Actual unchecked success is exactly its body receipt, with mode-dependent metadata. -/
theorem unchecked_run_success_iff [FreshNames] (rs : Option (List String))
    (body : List RawStmt) (out : RawStmt) (ab : List Abrupt)
    (fl final : LoopFlags) (sc : ElabScope) (before after : ECtx × Nat)
    (memo memo' : CallMemo) :
    ((((lowerStmt rs (.unchecked body)).run fl).run sc).run before).run memo =
      .ok ((((out, ab), final), after), memo') ↔
    ∃ lowered kinds,
      ((((lowerList rs body).run fl).run sc).run before).run memo =
        .ok ((((lowered, kinds), final), after), memo') ∧
      out = RawStmt.unchecked lowered ∧ ab = if fl.inLoop then kinds else [] := by
  have site : ((((lowerStmt rs (.unchecked body)).run fl).run sc).run before).run memo =
      ((((do let (b, a) ← lowerList rs body
             pure (RawStmt.unchecked b, if fl.inLoop then a else []) : LowerM _).run fl).run sc).run before).run memo := by
    rw [LowerKernel.fixed.2.1]
    rcases fl with ⟨brk, cnt, ret, inLoop⟩
    cases inLoop <;> simp only [LowerKernel.stmtStep, LowerKernel.stmtOutside,
      LowerKernel.stmtInside, bind_assoc, pure_bind] <;> rfl
  constructor
  · intro run
    rw [site] at run
    obtain ⟨⟨b, a⟩, flags, st, m, child, finish⟩ :=
      (run_bind_success_iff _ _ fl final sc before after memo memo' (out, ab)).mp run
    change Except.ok ((((RawStmt.unchecked b, if fl.inLoop then a else []), flags), st), m) =
      Except.ok ((((out, ab), final), after), memo') at finish
    simp only [Except.ok.injEq, Prod.mk.injEq] at finish
    rcases finish with ⟨⟨⟨⟨ho, ha⟩, hf⟩, hs⟩, hm⟩
    subst flags st m
    exact ⟨b, a, child, ho.symm, ha.symm⟩
  · rintro ⟨b, a, child, rfl, rfl⟩
    rw [site, run_bind_ok _ _ fl final sc before after memo memo' _ child]
    rfl

/-- A successful unchecked exposes the actual body and derives its reservation floor. -/
theorem unchecked_success_reserved [FreshNames] (rs : Option (List String))
    (body : List RawStmt) (out : RawStmt) (ab : List Abrupt)
    (fl final : LoopFlags) (sc : ElabScope) (before after : ECtx × Nat)
    (memo memo' : CallMemo) (names : List String) (start : Nat)
    (reserved : ValuesV2.nextIndex names start ≤ before.2)
    (run : ((((lowerStmt rs (.unchecked body)).run fl).run sc).run before).run memo =
      .ok ((((out, ab), final), after), memo')) :
    ∃ lowered kinds,
      ((((lowerList rs body).run fl).run sc).run before).run memo =
        .ok ((((lowered, kinds), final), after), memo') ∧
      out = RawStmt.unchecked lowered ∧ ab = (if fl.inLoop then kinds else []) ∧
      after.1 = before.1 ∧ memo' = memo ∧ before.2 ≤ after.2 ∧
      ValuesV2.nextIndex names start ≤ after.2 := by
  obtain ⟨lowered, kinds, child, ho, ha⟩ :=
    (unchecked_run_success_iff rs body out ab fl final sc before after memo memo').mp run
  obtain ⟨ctx, grow, cache⟩ := LoopCounter.lowerList_preserves_flags rs body lowered kinds
    fl final sc before after memo memo' child
  exact ⟨lowered, kinds, child, ho, ha, ctx, cache, grow, Nat.le_trans reserved grow⟩

/-- Actual checked success is exactly its body receipt, with mode-dependent metadata. -/
theorem checked_run_success_iff [FreshNames] (mode : OFMode) (rs : Option (List String))
    (body : List RawStmt) (out : RawStmt) (ab : List Abrupt)
    (fl final : LoopFlags) (sc : ElabScope) (before after : ECtx × Nat)
    (memo memo' : CallMemo) :
    ((((lowerStmt rs (.checked mode body)).run fl).run sc).run before).run memo =
      .ok ((((out, ab), final), after), memo') ↔
    ∃ lowered kinds,
      ((((lowerList rs body).run fl).run sc).run before).run memo =
        .ok ((((lowered, kinds), final), after), memo') ∧
      out = RawStmt.checked mode lowered ∧ ab = if fl.inLoop then kinds else [] := by
  have site : ((((lowerStmt rs (.checked mode body)).run fl).run sc).run before).run memo =
      ((((do let (b, a) ← lowerList rs body
             pure (RawStmt.checked mode b, if fl.inLoop then a else []) : LowerM _).run fl).run sc).run before).run memo := by
    rw [LowerKernel.fixed.2.1]
    rcases fl with ⟨brk, cnt, ret, inLoop⟩
    cases inLoop <;> simp only [LowerKernel.stmtStep, LowerKernel.stmtOutside,
      LowerKernel.stmtInside, bind_assoc, pure_bind] <;> rfl
  constructor
  · intro run
    rw [site] at run
    obtain ⟨⟨b, a⟩, flags, st, m, child, finish⟩ :=
      (run_bind_success_iff _ _ fl final sc before after memo memo' (out, ab)).mp run
    change Except.ok ((((RawStmt.checked mode b, if fl.inLoop then a else []), flags), st), m) =
      Except.ok ((((out, ab), final), after), memo') at finish
    simp only [Except.ok.injEq, Prod.mk.injEq] at finish
    rcases finish with ⟨⟨⟨⟨ho, ha⟩, hf⟩, hs⟩, hm⟩
    subst flags st m
    exact ⟨b, a, child, ho.symm, ha.symm⟩
  · rintro ⟨b, a, child, rfl, rfl⟩
    rw [site, run_bind_ok _ _ fl final sc before after memo memo' _ child]
    rfl

/-- A successful checked exposes the actual body and derives its reservation floor. -/
theorem checked_success_reserved [FreshNames] (mode : OFMode) (rs : Option (List String))
    (body : List RawStmt) (out : RawStmt) (ab : List Abrupt)
    (fl final : LoopFlags) (sc : ElabScope) (before after : ECtx × Nat)
    (memo memo' : CallMemo) (names : List String) (start : Nat)
    (reserved : ValuesV2.nextIndex names start ≤ before.2)
    (run : ((((lowerStmt rs (.checked mode body)).run fl).run sc).run before).run memo =
      .ok ((((out, ab), final), after), memo')) :
    ∃ lowered kinds,
      ((((lowerList rs body).run fl).run sc).run before).run memo =
        .ok ((((lowered, kinds), final), after), memo') ∧
      out = RawStmt.checked mode lowered ∧ ab = (if fl.inLoop then kinds else []) ∧
      after.1 = before.1 ∧ memo' = memo ∧ before.2 ≤ after.2 ∧
      ValuesV2.nextIndex names start ≤ after.2 := by
  obtain ⟨lowered, kinds, child, ho, ha⟩ :=
    (checked_run_success_iff mode rs body out ab fl final sc before after memo memo').mp run
  obtain ⟨ctx, grow, cache⟩ := LoopCounter.lowerList_preserves_flags rs body lowered kinds
    fl final sc before after memo memo' child
  exact ⟨lowered, kinds, child, ho, ha, ctx, cache, grow, Nat.le_trans reserved grow⟩



/-- Outside success retains its child's elaborator state and restores only caller flags. -/
theorem outside_success_iff [FreshNames] {α : Type} (x : LowerM α) (value : α)
    (fl final : LoopFlags) (sc : ElabScope) (before after : ECtx × Nat)
    (memo memo' : CallMemo) :
    ((((LowerM.outside x).run fl).run sc).run before).run memo =
      .ok (((value, final), after), memo') ↔
    final = fl ∧ ∃ flags,
      ((((x.run {}).run sc).run before).run memo) =
        .ok (((value, flags), after), memo') := by
  rcases before with ⟨locals, counter⟩
  rw [outside_run]
  cases h : ((((x.run {}).run sc).run (locals, counter)).run memo) with
  | error why => simp [Except.map]
  | ok result =>
    rcases result with ⟨⟨⟨v, f⟩, st⟩, m⟩
    simp only [Except.map, Except.ok.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨rfl, hf⟩, rfl⟩, rfl⟩
      exact ⟨hf.symm, f, ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩⟩
    · rintro ⟨rfl, g, ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩⟩
      exact ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩

/-- Actual successful try lowering exposes the one sequential clause action.
The no-jump condition is derived only in the initial inside-loop mode. -/
theorem try_success_action_iff [FreshNames] (rs : Option (List String))
    (e : RawExpr) (g : String) (args : List RawExpr) (rets : List (RawTy × String))
    (ok err : List RawStmt) (code : Option String) (pnc other : List RawStmt)
    (out : RawStmt) (ab : List Abrupt) (fl final : LoopFlags) (sc : ElabScope)
    (before after : ECtx × Nat) (memo memo' : CallMemo) :
    ((((lowerStmt rs (.tryCall e g args rets ok err code pnc other)).run fl).run sc).run before).run memo =
      .ok ((((out, ab), final), after), memo') ↔
    (fl.inLoop = true → (RawStmt.tryCall e g args rets ok err code pnc other).hasJump = false) ∧
    ∃ flags,
      ((((do pure (RawStmt.tryCall e g args rets (← lowerList rs ok).1
        (← lowerList rs err).1 code (← lowerList rs pnc).1 (← lowerList rs other).1,
          ([] : List Abrupt)) : LowerM _).run
            (if fl.inLoop then ({} : LoopFlags) else fl)).run sc).run before).run memo =
        .ok ((((out, ab), flags), after), memo') ∧
      final = if fl.inLoop then fl else flags := by
  cases mode : fl.inLoop with
  | false =>
    have site : (lowerStmt rs (.tryCall e g args rets ok err code pnc other)).run fl =
        ((do pure (RawStmt.tryCall e g args rets (← lowerList rs ok).1
          (← lowerList rs err).1 code (← lowerList rs pnc).1 (← lowerList rs other).1,
            ([] : List Abrupt)) : LowerM _).run fl) := by
      rw [LowerKernel.fixed.2.1]
      rcases fl with ⟨b, c, r, i⟩
      cases mode
      simp only [LowerKernel.stmtStep, LowerKernel.stmtOutside, bind_assoc, pure_bind]
      rfl
    simp only [site, Bool.false_eq_true, ↓reduceIte, false_implies, true_and]
    constructor
    · intro run; exact ⟨final, run, rfl⟩
    · rintro ⟨flags, run, rfl⟩; exact run
  | true =>
    cases jump : (RawStmt.tryCall e g args rets ok err code pnc other).hasJump with
    | false =>
      rw [try_site rs fl mode e g args rets ok err code pnc other jump]
      simp only [↓reduceIte, true_implies, true_and]
      rw [outside_success_iff]
      constructor
      · rintro ⟨hf, flags, run⟩; exact ⟨flags, run, hf⟩
      · rintro ⟨flags, run, hf⟩; exact ⟨hf, flags, run⟩
    | true =>
      have refuses : ((((lowerStmt rs (.tryCall e g args rets ok err code pnc other)).run fl).run sc).run before).run memo =
          .error "`break`, `continue` or `return` inside `try` inside a loop" := by
        rw [LowerKernel.fixed.2.1]
        rcases fl with ⟨b, c, r, i⟩
        cases mode
        simp [LowerKernel.stmtStep, LowerKernel.stmtInside, jump] <;> rfl
      simp [refuses]

/-- Success exposes all four actual clause receipts and derives every reserved floor. -/
theorem try_success_clauses_reserved [FreshNames] (rs : Option (List String))
    (e : RawExpr) (g : String) (args : List RawExpr) (rets : List (RawTy × String))
    (ok err : List RawStmt) (code : Option String) (pnc other : List RawStmt)
    (out : RawStmt) (ab : List Abrupt) (fl final : LoopFlags) (sc : ElabScope)
    (before after : ECtx × Nat) (memo memo' : CallMemo) (names : List String) (start : Nat)
    (reserved : ValuesV2.nextIndex names start ≤ before.2)
    (run : ((((lowerStmt rs (.tryCall e g args rets ok err code pnc other)).run fl).run sc).run before).run memo =
      .ok ((((out, ab), final), after), memo')) :
    ∃ ok' err' pnc' other' a b c d f1 f2 f3 f4 s1 s2 s3 m1 m2 m3,
      ((((lowerList rs ok).run (if fl.inLoop then ({} : LoopFlags) else fl)).run sc).run before).run memo =
        .ok ((((ok', a), f1), s1), m1) ∧
      ((((lowerList rs err).run f1).run sc).run s1).run m1 =
        .ok ((((err', b), f2), s2), m2) ∧
      ((((lowerList rs pnc).run f2).run sc).run s2).run m2 =
        .ok ((((pnc', c), f3), s3), m3) ∧
      ((((lowerList rs other).run f3).run sc).run s3).run m3 =
        .ok ((((other', d), f4), after), memo') ∧
      out = RawStmt.tryCall e g args rets ok' err' code pnc' other' ∧ ab = [] ∧
      final = (if fl.inLoop then fl else f4) ∧
      (fl.inLoop = true → (RawStmt.tryCall e g args rets ok err code pnc other).hasJump = false) ∧
      s1.1 = before.1 ∧ s2.1 = before.1 ∧ s3.1 = before.1 ∧ after.1 = before.1 ∧
      m1 = memo ∧ m2 = memo ∧ m3 = memo ∧ memo' = memo ∧
      before.2 ≤ s1.2 ∧ s1.2 ≤ s2.2 ∧ s2.2 ≤ s3.2 ∧ s3.2 ≤ after.2 ∧
      ValuesV2.nextIndex names start ≤ s1.2 ∧ ValuesV2.nextIndex names start ≤ s2.2 ∧
      ValuesV2.nextIndex names start ≤ s3.2 ∧ ValuesV2.nextIndex names start ≤ after.2 := by
  obtain ⟨noJump, flags, action, restored⟩ :=
    (try_success_action_iff rs e g args rets ok err code pnc other out ab
      fl final sc before after memo memo').mp run
  obtain ⟨⟨ok', a⟩, f1, s1, m1, h1, rest1⟩ :=
    (run_bind_success_iff _ _ _ flags sc before after memo memo' (out, ab)).mp action
  obtain ⟨⟨err', b⟩, f2, s2, m2, h2, rest2⟩ :=
    (run_bind_success_iff _ _ f1 flags sc s1 after m1 memo' (out, ab)).mp rest1
  obtain ⟨⟨pnc', c⟩, f3, s3, m3, h3, rest3⟩ :=
    (run_bind_success_iff _ _ f2 flags sc s2 after m2 memo' (out, ab)).mp rest2
  obtain ⟨⟨other', d⟩, f4, s4, m4, h4, finish⟩ :=
    (run_bind_success_iff _ _ f3 flags sc s3 after m3 memo' (out, ab)).mp rest3
  change Except.ok ((((RawStmt.tryCall e g args rets ok' err' code pnc' other',
    ([] : List Abrupt)), f4), s4), m4) = Except.ok ((((out, ab), flags), after), memo') at finish
  simp only [Except.ok.injEq, Prod.mk.injEq] at finish
  rcases finish with ⟨⟨⟨⟨ho, ha⟩, hf⟩, hs⟩, hm⟩
  subst f4 s4 m4
  obtain ⟨ctx1, grow1, cache1⟩ := LoopCounter.lowerList_preserves_flags rs ok ok' a
    _ f1 sc before s1 memo m1 h1
  obtain ⟨ctx2, grow2, cache2⟩ := LoopCounter.lowerList_preserves_flags rs err err' b
    f1 f2 sc s1 s2 m1 m2 h2
  obtain ⟨ctx3, grow3, cache3⟩ := LoopCounter.lowerList_preserves_flags rs pnc pnc' c
    f2 f3 sc s2 s3 m2 m3 h3
  obtain ⟨ctx4, grow4, cache4⟩ := LoopCounter.lowerList_preserves_flags rs other other' d
    f3 flags sc s3 after m3 memo' h4
  have floor1 := Nat.le_trans reserved grow1
  have floor2 := Nat.le_trans floor1 grow2
  have floor3 := Nat.le_trans floor2 grow3
  exact ⟨ok', err', pnc', other', a, b, c, d, f1, f2, f3, flags, s1, s2, s3, m1, m2, m3,
    h1, h2, h3, h4, ho.symm, ha.symm, restored, noJump,
    ctx1, ctx2.trans ctx1, ctx3.trans (ctx2.trans ctx1), ctx4.trans (ctx3.trans (ctx2.trans ctx1)),
    cache1, cache2.trans cache1, cache3.trans (cache2.trans cache1),
    cache4.trans (cache3.trans (cache2.trans cache1)), grow1, grow2, grow3, grow4,
    floor1, floor2, floor3, Nat.le_trans floor3 grow4⟩

/-- Loop-shaped statement calls dispatch to the actual production loop phase unchanged. -/
theorem loop_stmt_dispatch [FreshNames] (rs : Option (List String)) (s : RawStmt)
    (shape : (s matches .whileLoop .. | .forLoop .. | .doWhile .. | .loop ..) = true) :
    lowerStmt rs s = lowerLoop rs s := by
  rw [LowerKernel.fixed.2.1]
  cases s <;> simp_all [LowerKernel.stmtStep]

end Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlagSites

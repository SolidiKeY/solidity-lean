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

/-- An actual bind refuses either in its prefix or after an exact successful prefix receipt. -/
theorem run_bind_error_iff {α β : Type} (x : LowerM α) (f : α → LowerM β)
    (fl : LoopFlags) (sc : ElabScope) (before : ECtx × Nat)
    (memo : CallMemo) (why : String) :
    ((((x >>= f).run fl).run sc).run before).run memo = .error why ↔
    (((x.run fl).run sc).run before).run memo = .error why ∨
    ∃ a mid st m, (((x.run fl).run sc).run before).run memo =
      .ok (((a, mid), st), m) ∧
      ((((f a).run mid).run sc).run st).run m = .error why := by
  constructor
  · intro run
    cases hx : (((x.run fl).run sc).run before).run memo with
    | error err =>
      simp only [StateT.run, ReaderT.run, bind, StateT.bind, ReaderT.bind] at hx run
      simp only [hx, Except.bind] at run
      cases run
      exact Or.inl rfl
    | ok receipt =>
      rcases receipt with ⟨⟨⟨a, mid⟩, st⟩, m⟩
      refine Or.inr ⟨a, mid, st, m, rfl, ?_⟩
      rw [run_bind_ok _ _ fl mid sc before st memo m a hx] at run
      exact run
  · rintro (hx | ⟨a, mid, st, m, hx, hf⟩)
    · simp only [StateT.run, ReaderT.run, bind, StateT.bind, ReaderT.bind] at hx ⊢
      simp only [hx, Except.bind]
    · rw [run_bind_ok _ _ fl mid sc before st memo m a hx]
      exact hf

/-- Mapping a successful value cannot introduce a raw lowering refusal. -/
theorem run_bind_pure_error_iff {α β : Type} (x : LowerM α) (f : α → β)
    (fl : LoopFlags) (sc : ElabScope) (before : ECtx × Nat)
    (memo : CallMemo) (why : String) :
    ((((x >>= fun a => pure (f a)).run fl).run sc).run before).run memo = .error why ↔
    (((x.run fl).run sc).run before).run memo = .error why := by
  rw [run_bind_error_iff]
  constructor
  · rintro (hx | ⟨a, mid, st, m, hx, hf⟩)
    · exact hx
    · change Except.ok (((f a, mid), st), m) = Except.error why at hf
      cases hf
  · exact Or.inl

/-- Outside refusal is exactly its child's refusal from empty flags; no final state is exposed. -/
theorem outside_error_iff [FreshNames] {α : Type} (x : LowerM α)
    (fl : LoopFlags) (sc : ElabScope) (before : ECtx × Nat)
    (memo : CallMemo) (why : String) :
    ((((LowerM.outside x).run fl).run sc).run before).run memo = .error why ↔
    (((x.run {}).run sc).run before).run memo = .error why := by
  rcases before with ⟨locals, counter⟩
  rw [outside_run]
  cases h : (((x.run {}).run sc).run (locals, counter)).run memo <;> simp [Except.map]

/-- Actual ordered guard allocation never refuses, for either condition form. -/
theorem notAny_ne_error [FreshNames] (ks : List Abrupt) (condition : Option RawExpr)
    (fl : LoopFlags) (sc : ElabScope) (before : ECtx × Nat)
    (memo : CallMemo) (why : String) :
    ((((notAny ks condition).run fl).run sc).run before).run memo ≠ .error why := by
  rcases before with ⟨locals, counter⟩
  rcases h : orderedNames ks fl counter with ⟨xs, final, n⟩
  cases condition with
  | none => rw [notAny_ordered_bare]; simp [h]
  | some c => rw [notAny_ordered_condition]; simp [h]

private theorem list_finish_ne_error [FreshNames] (head : RawStmt) (ah : List Abrupt)
    (tail : List RawStmt) (other : List Abrupt) (fl : LoopFlags) (sc : ElabScope)
    (before : ECtx × Nat) (memo : CallMemo) (why : String) :
    ((((do
      if tail.isEmpty then pure ([head], ah)
      else pure ([head, RawStmt.ite (← notAny ah) tail []], Abrupt.union ah other) :
        LowerM (List RawStmt × List Abrupt)).run fl).run sc).run before).run memo ≠
      .error why := by
  cases empty : tail.isEmpty with
  | true =>
    simp only [empty, ↓reduceIte]
    intro bad
    change Except.ok (((([head], ah), fl), before), memo) = Except.error why at bad
    cases bad
  | false =>
    simp only [empty, Bool.false_eq_true, ↓reduceIte]
    change ((((notAny ah >>= fun guard => pure
      ([head, RawStmt.ite guard tail []], Abrupt.union ah other)).run fl).run sc).run
        before).run memo ≠ .error why
    intro bad
    have refused := (run_bind_pure_error_iff (notAny ah)
      (fun guard => ([head, RawStmt.ite guard tail []], Abrupt.union ah other))
      fl sc before memo why).mp bad
    exact notAny_ne_error ah none fl sc before memo why refused

/-- Actual list refusal occurs in the head, or in the tail at the exact successful head state. -/
theorem list_error_iff [FreshNames] (rs : Option (List String)) (s : RawStmt)
    (ss : List RawStmt) (fl : LoopFlags) (sc : ElabScope) (before : ECtx × Nat)
    (memo : CallMemo) (why : String) :
    ((((lowerList rs (s :: ss)).run fl).run sc).run before).run memo = .error why ↔
    ((((lowerStmt rs s).run fl).run sc).run before).run memo = .error why ∨
    ∃ head ah mid st m,
      ((((lowerStmt rs s).run fl).run sc).run before).run memo =
        .ok ((((head, ah), mid), st), m) ∧
      (ah.isEmpty = true ∨ s.isJump = false) ∧
      ((((lowerList rs ss).run mid).run sc).run st).run m = .error why := by
  let rest (head : RawStmt) (ah : List Abrupt) : LowerM (List RawStmt × List Abrupt) := do
    if ah.isEmpty then
      let (tail, other) ← lowerList rs ss
      pure (head :: tail, other)
    else if s.isJump then pure ([head], ah)
    else
      let (tail, other) ← lowerList rs ss
      if tail.isEmpty then pure ([head], ah)
      else pure ([head, RawStmt.ite (← notAny ah) tail []], Abrupt.union ah other)
  have suffix (head : RawStmt) (ah : List Abrupt) (mid : LoopFlags)
      (st : ECtx × Nat) (m : CallMemo) :
      ((((rest head ah).run mid).run sc).run st).run m = .error why ↔
      (ah.isEmpty = true ∨ s.isJump = false) ∧
      ((((lowerList rs ss).run mid).run sc).run st).run m = .error why := by
    cases quiet : ah.isEmpty with
    | true =>
      simp only [rest, quiet, ↓reduceIte]
      rw [run_bind_pure_error_iff]
      simp
    | false =>
      cases jump : s.isJump with
      | true =>
        simp only [rest, quiet, jump, Bool.false_eq_true, ↓reduceIte]
        change (Except.ok (((([head], ah), mid), st), m) = Except.error why) ↔ _
        simp
      | false =>
        simp only [rest, quiet, jump, Bool.false_eq_true, ↓reduceIte]
        rw [run_bind_error_iff]
        constructor
        · rintro (bad | ⟨⟨tail, other⟩, next, st2, m2, child, finish⟩)
          · exact ⟨by simp, bad⟩
          · exact False.elim (list_finish_ne_error head ah tail other next sc st2 m2 why finish)
        · rintro ⟨called, bad⟩
          exact Or.inl bad
  rw [LowerKernel.fixed.1]
  change ((((lowerStmt rs s >>= fun (head, ah) => rest head ah).run fl).run sc).run
    before).run memo = .error why ↔ _
  rw [run_bind_error_iff]
  constructor
  · rintro (bad | ⟨⟨head, ah⟩, mid, st, m, child, finish⟩)
    · exact Or.inl bad
    · exact Or.inr ⟨head, ah, mid, st, m, child, (suffix head ah mid st m).mp finish⟩
  · rintro (bad | ⟨head, ah, mid, st, m, child, called, tail⟩)
    · exact Or.inl bad
    · exact Or.inr ⟨(head, ah), mid, st, m, child,
        (suffix head ah mid st m).mpr ⟨called, tail⟩⟩

/-- A refusing list preserves reservation up to its actual successful head prefix. -/
theorem list_error_prefix_reserved [FreshNames] (rs : Option (List String)) (s : RawStmt)
    (ss : List RawStmt) (fl : LoopFlags) (sc : ElabScope) (before : ECtx × Nat)
    (memo : CallMemo) (why : String) (names : List String) (start : Nat)
    (reserved : ValuesV2.nextIndex names start ≤ before.2)
    (run : ((((lowerList rs (s :: ss)).run fl).run sc).run before).run memo = .error why) :
    ((((lowerStmt rs s).run fl).run sc).run before).run memo = .error why ∨
    ∃ head ah mid st m,
      ((((lowerStmt rs s).run fl).run sc).run before).run memo =
        .ok ((((head, ah), mid), st), m) ∧
      st.1 = before.1 ∧ m = memo ∧ before.2 ≤ st.2 ∧
      ValuesV2.nextIndex names start ≤ st.2 ∧
      (ah.isEmpty = true ∨ s.isJump = false) ∧
      ((((lowerList rs ss).run mid).run sc).run st).run m = .error why := by
  rcases (list_error_iff rs s ss fl sc before memo why).mp run with bad | receipt
  · exact Or.inl bad
  · rcases receipt with ⟨head, ah, mid, st, m, child, called, tail⟩
    obtain ⟨ctx, grow, cache⟩ := LoopCounter.lowerStmt_preserves_flags
      rs s head ah fl mid sc before st memo m child
    exact Or.inr ⟨head, ah, mid, st, m, child, ctx, cache, grow,
      Nat.le_trans reserved grow, called, tail⟩

/-- Actual ite lowering visits the then branch first, then the else branch at its exact state. -/
theorem ite_error_iff [FreshNames] (rs : Option (List String)) (c : RawExpr)
    (t e : List RawStmt) (fl : LoopFlags) (sc : ElabScope) (before : ECtx × Nat)
    (memo : CallMemo) (why : String) :
    ((((lowerStmt rs (.ite c t e)).run fl).run sc).run before).run memo = .error why ↔
    ((((lowerList rs t).run fl).run sc).run before).run memo = .error why ∨
    ∃ lowered kinds mid st m,
      ((((lowerList rs t).run fl).run sc).run before).run memo =
        .ok ((((lowered, kinds), mid), st), m) ∧
      ((((lowerList rs e).run mid).run sc).run st).run m = .error why := by
  have site : ((((lowerStmt rs (.ite c t e)).run fl).run sc).run before).run memo =
      ((((do let (x, ax) ← lowerList rs t
             let (y, ay) ← lowerList rs e
             pure (RawStmt.ite c x y, if fl.inLoop then Abrupt.union ax ay else []) :
               LowerM _).run fl).run sc).run before).run memo := by
    rw [LowerKernel.fixed.2.1]
    rcases fl with ⟨brk, cnt, ret, inLoop⟩
    cases inLoop <;> simp only [LowerKernel.stmtStep, LowerKernel.stmtOutside,
      LowerKernel.stmtInside, bind_assoc, pure_bind] <;> rfl
  rw [site, run_bind_error_iff]
  constructor
  · rintro (bad | ⟨⟨lowered, kinds⟩, mid, st, m, child, finish⟩)
    · exact Or.inl bad
    · exact Or.inr ⟨lowered, kinds, mid, st, m, child,
        (run_bind_pure_error_iff _ _ mid sc st m why).mp finish⟩
  · rintro (bad | ⟨lowered, kinds, mid, st, m, child, finish⟩)
    · exact Or.inl bad
    · exact Or.inr ⟨(lowered, kinds), mid, st, m, child,
        (run_bind_pure_error_iff _ _ mid sc st m why).mpr finish⟩

/-- A refusing ite preserves reservation up to its actual successful then-prefix. -/
theorem ite_error_prefix_reserved [FreshNames] (rs : Option (List String)) (c : RawExpr)
    (t e : List RawStmt) (fl : LoopFlags) (sc : ElabScope) (before : ECtx × Nat)
    (memo : CallMemo) (why : String) (names : List String) (start : Nat)
    (reserved : ValuesV2.nextIndex names start ≤ before.2)
    (run : ((((lowerStmt rs (.ite c t e)).run fl).run sc).run before).run memo = .error why) :
    ((((lowerList rs t).run fl).run sc).run before).run memo = .error why ∨
    ∃ lowered kinds mid st m,
      ((((lowerList rs t).run fl).run sc).run before).run memo =
        .ok ((((lowered, kinds), mid), st), m) ∧
      st.1 = before.1 ∧ m = memo ∧ before.2 ≤ st.2 ∧
      ValuesV2.nextIndex names start ≤ st.2 ∧
      ((((lowerList rs e).run mid).run sc).run st).run m = .error why := by
  rcases (ite_error_iff rs c t e fl sc before memo why).mp run with bad | receipt
  · exact Or.inl bad
  · rcases receipt with ⟨lowered, kinds, mid, st, m, child, finish⟩
    obtain ⟨ctx, grow, cache⟩ := LoopCounter.lowerList_preserves_flags
      rs t lowered kinds fl mid sc before st memo m child
    exact Or.inr ⟨lowered, kinds, mid, st, m, child, ctx, cache, grow,
      Nat.le_trans reserved grow, finish⟩

/-- Actual block refusal is exactly its body's refusal, in either incoming mode. -/
theorem block_error_iff [FreshNames] (rs : Option (List String))
    (body : List RawStmt) (fl : LoopFlags) (sc : ElabScope) (before : ECtx × Nat)
    (memo : CallMemo) (why : String) :
    ((((lowerStmt rs (.block body)).run fl).run sc).run before).run memo = .error why ↔
    ((((lowerList rs body).run fl).run sc).run before).run memo = .error why := by
  rw [LowerKernel.fixed.2.1]
  rcases fl with ⟨brk, cnt, ret, inside⟩
  cases inside <;> simp only [LowerKernel.stmtStep, LowerKernel.stmtOutside,
    LowerKernel.stmtInside, bind_assoc, pure_bind]
  · exact run_bind_pure_error_iff (lowerList rs body) (fun (b, _) => (RawStmt.block b, []))
      { brk := brk, cnt := cnt, ret := ret } sc before memo why
  · exact run_bind_pure_error_iff (lowerList rs body) (fun (b, a) => (RawStmt.block b, a))
      { brk := brk, cnt := cnt, ret := ret, inLoop := true } sc before memo why

/-- Actual unchecked refusal is exactly its body's refusal, in either incoming mode. -/
theorem unchecked_error_iff [FreshNames] (rs : Option (List String))
    (body : List RawStmt) (fl : LoopFlags) (sc : ElabScope) (before : ECtx × Nat)
    (memo : CallMemo) (why : String) :
    ((((lowerStmt rs (.unchecked body)).run fl).run sc).run before).run memo = .error why ↔
    ((((lowerList rs body).run fl).run sc).run before).run memo = .error why := by
  rw [LowerKernel.fixed.2.1]
  rcases fl with ⟨brk, cnt, ret, inside⟩
  cases inside <;> simp only [LowerKernel.stmtStep, LowerKernel.stmtOutside,
    LowerKernel.stmtInside, bind_assoc, pure_bind]
  · exact run_bind_pure_error_iff (lowerList rs body) (fun (b, _) => (RawStmt.unchecked b, []))
      { brk := brk, cnt := cnt, ret := ret } sc before memo why
  · exact run_bind_pure_error_iff (lowerList rs body) (fun (b, a) => (RawStmt.unchecked b, a))
      { brk := brk, cnt := cnt, ret := ret, inLoop := true } sc before memo why

/-- Actual checked refusal is exactly its body's refusal, in either incoming mode. -/
theorem checked_error_iff [FreshNames] (mode : OFMode) (rs : Option (List String))
    (body : List RawStmt) (fl : LoopFlags) (sc : ElabScope) (before : ECtx × Nat)
    (memo : CallMemo) (why : String) :
    ((((lowerStmt rs (.checked mode body)).run fl).run sc).run before).run memo = .error why ↔
    ((((lowerList rs body).run fl).run sc).run before).run memo = .error why := by
  rw [LowerKernel.fixed.2.1]
  rcases fl with ⟨brk, cnt, ret, inside⟩
  cases inside <;> simp only [LowerKernel.stmtStep, LowerKernel.stmtOutside,
    LowerKernel.stmtInside, bind_assoc, pure_bind]
  · exact run_bind_pure_error_iff (lowerList rs body) (fun (b, _) => (RawStmt.checked mode b, []))
      { brk := brk, cnt := cnt, ret := ret } sc before memo why
  · exact run_bind_pure_error_iff (lowerList rs body) (fun (b, a) => (RawStmt.checked mode b, a))
      { brk := brk, cnt := cnt, ret := ret, inLoop := true } sc before memo why

/-- The empty actual list has no refusing prefix, for any incoming world. -/
theorem list_nil_ne_error [FreshNames] (rs : Option (List String)) (fl : LoopFlags)
    (sc : ElabScope) (before : ECtx × Nat) (memo : CallMemo) (why : String) :
    ((((lowerList rs []).run fl).run sc).run before).run memo ≠ .error why := by
  rw [LowerKernel.fixed.1]
  intro bad
  change Except.ok ((((([] : List RawStmt), ([] : List Abrupt)), fl), before), memo) =
    Except.error why at bad
  cases bad

/-- Neither actual reuse nor fresh flag allocation introduces a raw refusal. -/
theorem flag_ne_error [FreshNames] (k : Abrupt) (fl : LoopFlags) (sc : ElabScope)
    (before : ECtx × Nat) (memo : CallMemo) (why : String) :
    ((((LoopFlags.flag k).run fl).run sc).run before).run memo ≠ .error why := by
  rcases before with ⟨locals, counter⟩
  rw [flag_run]
  cases selected k fl <;> simp

/-- Actual try refusal is classifier rejection or refusal in the one sequential clause action. -/
theorem try_error_action_iff [FreshNames] (rs : Option (List String))
    (e : RawExpr) (g : String) (args : List RawExpr) (rets : List (RawTy × String))
    (ok err : List RawStmt) (code : Option String) (pnc other : List RawStmt)
    (fl : LoopFlags) (sc : ElabScope) (before : ECtx × Nat) (memo : CallMemo) (why : String) :
    ((((lowerStmt rs (.tryCall e g args rets ok err code pnc other)).run fl).run sc).run before).run memo =
      .error why ↔
    (fl.inLoop = true ∧ (RawStmt.tryCall e g args rets ok err code pnc other).hasJump = true ∧
      why = "`break`, `continue` or `return` inside `try` inside a loop") ∨
    ((fl.inLoop = true → (RawStmt.tryCall e g args rets ok err code pnc other).hasJump = false) ∧
      ((((do pure (RawStmt.tryCall e g args rets (← lowerList rs ok).1
        (← lowerList rs err).1 code (← lowerList rs pnc).1 (← lowerList rs other).1,
          ([] : List Abrupt)) : LowerM _).run
            (if fl.inLoop then ({} : LoopFlags) else fl)).run sc).run before).run memo = .error why) := by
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
    simp only [site, Bool.false_eq_true, ↓reduceIte, false_implies, false_and,
      false_or, true_and]
  | true =>
    cases jump : (RawStmt.tryCall e g args rets ok err code pnc other).hasJump with
    | false =>
      rw [try_site rs fl mode e g args rets ok err code pnc other jump]
      simp only [↓reduceIte, Bool.false_eq_true, and_false, false_and, false_or,
        true_implies, true_and]
      exact outside_error_iff _ fl sc before memo why
    | true =>
      have refuses : ((((lowerStmt rs (.tryCall e g args rets ok err code pnc other)).run fl).run sc).run before).run memo =
          .error "`break`, `continue` or `return` inside `try` inside a loop" := by
        rw [LowerKernel.fixed.2.1]
        rcases fl with ⟨b, c, r, i⟩
        cases mode
        simp [LowerKernel.stmtStep, LowerKernel.stmtInside, jump] <;> rfl
      simp [refuses, eq_comm]

/-- Every actual try refusal is immediate rejection or the first refusing sequential clause. -/
theorem try_error_clauses_iff [FreshNames] (rs : Option (List String))
    (e : RawExpr) (g : String) (args : List RawExpr) (rets : List (RawTy × String))
    (ok err : List RawStmt) (code : Option String) (pnc other : List RawStmt)
    (fl : LoopFlags) (sc : ElabScope) (before : ECtx × Nat) (memo : CallMemo) (why : String) :
    ((((lowerStmt rs (.tryCall e g args rets ok err code pnc other)).run fl).run sc).run before).run memo =
      .error why ↔
    (fl.inLoop = true ∧ (RawStmt.tryCall e g args rets ok err code pnc other).hasJump = true ∧
      why = "`break`, `continue` or `return` inside `try` inside a loop") ∨
    ((fl.inLoop = true → (RawStmt.tryCall e g args rets ok err code pnc other).hasJump = false) ∧
      (((((lowerList rs ok).run (if fl.inLoop then ({} : LoopFlags) else fl)).run sc).run before).run memo =
        .error why ∨
      ∃ ok' a f1 s1 m1,
        ((((lowerList rs ok).run (if fl.inLoop then ({} : LoopFlags) else fl)).run sc).run before).run memo =
          .ok ((((ok', a), f1), s1), m1) ∧
        (((((lowerList rs err).run f1).run sc).run s1).run m1 = .error why ∨
        ∃ err' b f2 s2 m2,
          ((((lowerList rs err).run f1).run sc).run s1).run m1 =
            .ok ((((err', b), f2), s2), m2) ∧
          (((((lowerList rs pnc).run f2).run sc).run s2).run m2 = .error why ∨
          ∃ pnc' c f3 s3 m3,
            ((((lowerList rs pnc).run f2).run sc).run s2).run m2 =
              .ok ((((pnc', c), f3), s3), m3) ∧
            ((((lowerList rs other).run f3).run sc).run s3).run m3 = .error why)))) := by
  rw [try_error_action_iff]
  apply or_congr Iff.rfl
  apply and_congr_right
  intro _
  constructor
  · intro run
    rcases (run_bind_error_iff _ _ _ sc before memo why).mp run with bad | receipt
    · exact Or.inl bad
    · rcases receipt with ⟨⟨ok', a⟩, f1, s1, m1, h1, rest1⟩
      refine Or.inr ⟨ok', a, f1, s1, m1, h1, ?_⟩
      rcases (run_bind_error_iff _ _ f1 sc s1 m1 why).mp rest1 with bad | receipt
      · exact Or.inl bad
      · rcases receipt with ⟨⟨err', b⟩, f2, s2, m2, h2, rest2⟩
        refine Or.inr ⟨err', b, f2, s2, m2, h2, ?_⟩
        rcases (run_bind_error_iff _ _ f2 sc s2 m2 why).mp rest2 with bad | receipt
        · exact Or.inl bad
        · rcases receipt with ⟨⟨pnc', c⟩, f3, s3, m3, h3, rest3⟩
          exact Or.inr ⟨pnc', c, f3, s3, m3, h3,
            (run_bind_pure_error_iff _ _ f3 sc s3 m3 why).mp rest3⟩
  · rintro (bad | ⟨ok', a, f1, s1, m1, h1, rest1⟩)
    · exact (run_bind_error_iff _ _ _ sc before memo why).mpr (Or.inl bad)
    · rw [run_bind_ok _ _ _ f1 sc before s1 memo m1 _ h1]
      rcases rest1 with bad | ⟨err', b, f2, s2, m2, h2, rest2⟩
      · exact (run_bind_error_iff _ _ f1 sc s1 m1 why).mpr (Or.inl bad)
      · rw [run_bind_ok _ _ f1 f2 sc s1 s2 m1 m2 _ h2]
        rcases rest2 with bad | ⟨pnc', c, f3, s3, m3, h3, rest3⟩
        · exact (run_bind_error_iff _ _ f2 sc s2 m2 why).mpr (Or.inl bad)
        · rw [run_bind_ok _ _ f2 f3 sc s2 s3 m2 m3 _ h3]
          exact (run_bind_pure_error_iff _ _ f3 sc s3 m3 why).mpr rest3

/-- Actual try refusal preserves the caller floor at every successful clause-prefix boundary. -/
theorem try_error_prefixes_reserved [FreshNames] (rs : Option (List String))
    (e : RawExpr) (g : String) (args : List RawExpr) (rets : List (RawTy × String))
    (ok err : List RawStmt) (code : Option String) (pnc other : List RawStmt)
    (fl : LoopFlags) (sc : ElabScope) (before : ECtx × Nat) (memo : CallMemo) (why : String)
    (names : List String) (start : Nat) (reserved : ValuesV2.nextIndex names start ≤ before.2)
    (run : ((((lowerStmt rs (.tryCall e g args rets ok err code pnc other)).run fl).run sc).run before).run memo =
      .error why) :
    (fl.inLoop = true ∧ (RawStmt.tryCall e g args rets ok err code pnc other).hasJump = true ∧
      why = "`break`, `continue` or `return` inside `try` inside a loop") ∨
    ((fl.inLoop = true → (RawStmt.tryCall e g args rets ok err code pnc other).hasJump = false) ∧
      (((((lowerList rs ok).run (if fl.inLoop then ({} : LoopFlags) else fl)).run sc).run before).run memo =
        .error why ∨
      ∃ ok' a f1 s1 m1,
        ((((lowerList rs ok).run (if fl.inLoop then ({} : LoopFlags) else fl)).run sc).run before).run memo =
          .ok ((((ok', a), f1), s1), m1) ∧
        s1.1 = before.1 ∧ m1 = memo ∧ before.2 ≤ s1.2 ∧
        ValuesV2.nextIndex names start ≤ s1.2 ∧
        (((((lowerList rs err).run f1).run sc).run s1).run m1 = .error why ∨
        ∃ err' b f2 s2 m2,
          ((((lowerList rs err).run f1).run sc).run s1).run m1 =
            .ok ((((err', b), f2), s2), m2) ∧
          s2.1 = before.1 ∧ m2 = memo ∧ s1.2 ≤ s2.2 ∧
          ValuesV2.nextIndex names start ≤ s2.2 ∧
          (((((lowerList rs pnc).run f2).run sc).run s2).run m2 = .error why ∨
          ∃ pnc' c f3 s3 m3,
            ((((lowerList rs pnc).run f2).run sc).run s2).run m2 =
              .ok ((((pnc', c), f3), s3), m3) ∧
            s3.1 = before.1 ∧ m3 = memo ∧ s2.2 ≤ s3.2 ∧
            ValuesV2.nextIndex names start ≤ s3.2 ∧
            ((((lowerList rs other).run f3).run sc).run s3).run m3 = .error why)))) := by
  rcases (try_error_clauses_iff rs e g args rets ok err code pnc other fl sc before memo why).mp run
    with rejected | ⟨noJump, cases⟩
  · exact Or.inl rejected
  · refine Or.inr ⟨noJump, ?_⟩
    rcases cases with bad | ⟨ok', a, f1, s1, m1, h1, rest1⟩
    · exact Or.inl bad
    · obtain ⟨ctx1, grow1, cache1⟩ := LoopCounter.lowerList_preserves_flags
        rs ok ok' a _ f1 sc before s1 memo m1 h1
      have floor1 := Nat.le_trans reserved grow1
      refine Or.inr ⟨ok', a, f1, s1, m1, h1, ctx1, cache1, grow1, floor1, ?_⟩
      rcases rest1 with bad | ⟨err', b, f2, s2, m2, h2, rest2⟩
      · exact Or.inl bad
      · obtain ⟨ctx2, grow2, cache2⟩ := LoopCounter.lowerList_preserves_flags
          rs err err' b f1 f2 sc s1 s2 m1 m2 h2
        have floor2 := Nat.le_trans floor1 grow2
        refine Or.inr ⟨err', b, f2, s2, m2, h2, ctx2.trans ctx1,
          cache2.trans cache1, grow2, floor2, ?_⟩
        rcases rest2 with bad | ⟨pnc', c, f3, s3, m3, h3, last⟩
        · exact Or.inl bad
        · obtain ⟨ctx3, grow3, cache3⟩ := LoopCounter.lowerList_preserves_flags
            rs pnc pnc' c f2 f3 sc s2 s3 m2 m3 h3
          exact Or.inr ⟨pnc', c, f3, s3, m3, h3, ctx3.trans (ctx2.trans ctx1),
            cache3.trans (cache2.trans cache1), grow3, Nat.le_trans floor2 grow3, last⟩

/-- Share the actual post-body continuation independently of the body action. -/
private theorem uniform_entry [FreshNames] (spec : RawLoopSpec) (c : RawExpr)
    (init upd : List RawStmt) (isDo : Bool) :
    ∃ K : LoopFlags → List RawStmt × List Abrupt → LowerM (RawStmt × List Abrupt),
      ∀ bodyCall : LowerM (List RawStmt × List Abrupt),
      LowerKernel.loopFinish spec c init upd isDo bodyCall =
        (do let outer ← get; set (entry outer); let r ← bodyCall; K outer r) :=
  ⟨_, fun _ => rfl⟩

/-- Replay an actual successful body at its exact post-world, retaining the original outer flags. -/
theorem loopFinish_body_run_ok [FreshNames] (spec : RawLoopSpec) (c : RawExpr)
    (init upd : List RawStmt) (isDo : Bool) (bodyCall : LowerM (List RawStmt × List Abrupt))
    (outer flags : LoopFlags) (sc : ElabScope) (before after : ECtx × Nat)
    (memo memo' : CallMemo) (result : List RawStmt × List Abrupt)
    (ok : (((bodyCall.run (entry outer)).run sc).run before).run memo =
      .ok (((result, flags), after), memo')) :
    ((((LowerKernel.loopFinish spec c init upd isDo bodyCall).run outer).run sc).run before).run memo =
    ((((LowerKernel.loopFinish spec c init upd isDo (do set flags; pure result)).run outer).run sc).run after).run memo' := by
  obtain ⟨K, shape⟩ := uniform_entry spec c init upd isDo
  simp only [shape]
  change ((((bodyCall >>= K outer).run (entry outer)).run sc).run before).run memo =
    ((((K outer result).run flags).run sc).run after).run memo'
  exact run_bind_ok bodyCall (K outer) (entry outer) flags sc before after memo memo' result ok

private theorem bind_ne_error {α β : Type} (x : LowerM α) (f : α → LowerM β)
    (fl : LoopFlags) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) (why : String)
    (hx : (((x.run fl).run sc).run st).run memo ≠ .error why)
    (hf : ∀ a mid after m, ((((f a).run mid).run sc).run after).run m ≠ .error why) :
    ((((x >>= f).run fl).run sc).run st).run memo ≠ .error why := by
  intro bad
  rcases (run_bind_error_iff x f fl sc st memo why).mp bad with bad | ⟨a, mid, after, m, ok, bad⟩
  · exact hx bad
  · exact hf a mid after m bad

private theorem capture_ne_error [FreshNames] (base : String) (fl : LoopFlags)
    (sc : ElabScope) (before : ECtx × Nat) (memo : CallMemo) (why : String) :
    ((((show LowerM Var from do let x ← freshCapture base; pure x).run fl).run sc).run before).run memo ≠
      .error why := by
  rcases before with ⟨locals, counter⟩
  intro bad
  change Except.ok (((_, fl), (locals, counter + 1)), memo) = Except.error why at bad
  cases bad

private def NoError {α : Type} (x : LowerM α) : Prop :=
  ∀ fl sc st memo why, (((x.run fl).run sc).run st).run memo ≠ .error why

private theorem noError_pure {α : Type} (a : α) : NoError (pure a) := by
  intro fl sc st memo why bad
  cases bad

private theorem noError_get : NoError (get : LowerM LoopFlags) := by
  intro fl sc st memo why bad
  cases bad

private theorem noError_set (fl : LoopFlags) : NoError (set fl : LowerM PUnit) := by
  intro fl sc st memo why bad
  cases bad

private theorem noError_bind {α β : Type} {x : LowerM α} {f : α → LowerM β}
    (hx : NoError x) (hf : ∀ a, NoError (f a)) : NoError (x >>= f) := by
  intro fl sc st memo why
  exact bind_ne_error x f fl sc st memo why (hx fl sc st memo why)
    (fun a mid after m => hf a mid sc after m why)

private theorem noError_capture [FreshNames] (base : String) :
    NoError (show LowerM Var from freshCapture base) := by
  intro fl sc st memo why
  exact capture_ne_error base fl sc st memo why

private theorem noError_guard [FreshNames] (kinds : List Abrupt) (cond : Option RawExpr) :
    NoError (notAny kinds cond) := by
  intro fl sc st memo why
  exact notAny_ne_error kinds cond fl sc st memo why

set_option hygiene false in
local macro "loop_noerror_tail" next:ident : tactic =>
  `(tactic| repeat' first
    | with_reducible apply $next
    | with_reducible exact noError_get
    | with_reducible apply noError_set
    | with_reducible apply noError_pure
    | with_reducible apply safeCapture
    | with_reducible apply safeGuard
    | with_reducible apply noError_bind
    | split
    | dsimp only
    | intro _)

private theorem noError_loopFinish [FreshNames] (spec : RawLoopSpec) (c : RawExpr)
    (init upd : List RawStmt) (isDo : Bool) {x : LowerM (List RawStmt × List Abrupt)}
    (h : NoError x) : NoError (LowerKernel.loopFinish spec c init upd isDo x) := by
  have safeCapture : ∀ base : String, NoError (show LowerM Var from freshCapture base) := noError_capture
  have safeGuard : ∀ kinds cond, NoError (notAny kinds cond) := noError_guard
  unfold LowerKernel.loopFinish
  with_reducible apply noError_bind noError_get
  intro outer
  with_reducible apply noError_bind (noError_set _)
  intro unused
  with_reducible apply noError_bind h
  intro out
  split
  extract_lets exits before iter cond heads returns ab' afterUpdate afterContinue afterFirst
  have safeUpdate : ∀ a b c d y, NoError (afterUpdate a b c d y) := by
    intro a b c d y
    simp -zeta only [afterUpdate]
    extract_lets afterExitGuard
    have safeExitGuard : ∀ a b c y, NoError (afterExitGuard a b c y) := by
      intro a b c y
      simp -zeta only [afterExitGuard]
      with_reducible apply noError_bind noError_get
      intro fl
      extract_lets retX afterReturnHead afterBreakHead
      have safeReturnHead : ∀ a b y, NoError (afterReturnHead a b y) := by
        intro a b y
        simp -zeta only [afterReturnHead]
        extract_lets spec' w afterState afterResult
        have safeState : ∀ a y, NoError (afterState a y) := by
          intro a y
          simp -zeta only [afterState]
          with_reducible apply noError_bind (noError_set _)
          intro unused
          extract_lets afterReturn afterPlain
          have safeReturn : ∀ y, NoError (afterReturn y) := by
            intro y
            exact noError_pure _
          clear_value afterReturn
          have safePlain : ∀ y, NoError (afterPlain y) := by
            intro y
            simp -zeta only [afterPlain]
            loop_noerror_tail safeReturn
          clear_value afterPlain
          loop_noerror_tail safePlain
        clear_value afterState
        have safeResult : ∀ a y, NoError (afterResult a y) := by
          intro a y
          simp -zeta only [afterResult]
          loop_noerror_tail safeState
        clear_value afterResult
        loop_noerror_tail safeResult
      clear_value afterReturnHead
      have safeBreakHead : ∀ a b y, NoError (afterBreakHead a b y) := by
        intro a b y
        simp -zeta only [afterBreakHead]
        loop_noerror_tail safeReturnHead
      clear_value afterBreakHead
      loop_noerror_tail safeBreakHead
    clear_value afterExitGuard
    loop_noerror_tail safeExitGuard
  clear_value afterUpdate
  have safeContinue : ∀ a b c d y, NoError (afterContinue a b c d y) := by
    intro a b c d y
    simp -zeta only [afterContinue]
    loop_noerror_tail safeUpdate
  clear_value afterContinue
  have safeFirst : ∀ a b c d y, NoError (afterFirst a b c d y) := by
    intro a b c d y
    simp -zeta only [afterFirst]
    loop_noerror_tail safeContinue
  clear_value afterFirst
  simp only [before, iter]
  loop_noerror_tail safeFirst

/-- Finishing an actual loop introduces no refusal: its only error is its body error. -/
theorem loopFinish_error_iff [FreshNames] (spec : RawLoopSpec) (c : RawExpr)
    (init upd : List RawStmt) (isDo : Bool) (bodyCall : LowerM (List RawStmt × List Abrupt))
    (outer : LoopFlags) (sc : ElabScope) (before : ECtx × Nat) (memo : CallMemo) (why : String) :
    ((((LowerKernel.loopFinish spec c init upd isDo bodyCall).run outer).run sc).run before).run memo =
      .error why ↔
    (((bodyCall.run (entry outer)).run sc).run before).run memo = .error why := by
  constructor
  · intro refused
    cases bodyRun : (((bodyCall.run (entry outer)).run sc).run before).run memo with
    | error err =>
      rcases before with ⟨locals, counter⟩
      have same := loop_entry spec c init upd isDo bodyCall outer sc locals counter memo err bodyRun
      rw [same] at refused
      cases refused
      rfl
    | ok receipt =>
      rcases receipt with ⟨⟨⟨result, flags⟩, after⟩, memo'⟩
      rw [loopFinish_body_run_ok spec c init upd isDo bodyCall outer flags sc before after memo memo'
        result bodyRun] at refused
      exact False.elim ((noError_loopFinish spec c init upd isDo
        (noError_bind (noError_set flags) (fun _ => noError_pure result)))
        outer sc after memo' why refused)
  · intro refused
    rcases before with ⟨locals, counter⟩
    exact loop_entry spec c init upd isDo bodyCall outer sc locals counter memo why refused

/-- Actual loop refusal follows its rewrite call, or its body at exact loop-entry flags. -/
theorem loop_error_iff [FreshNames] (rs : Option (List String)) (s : RawStmt)
    (outer : LoopFlags) (sc : ElabScope) (before : ECtx × Nat) (memo : CallMemo) (why : String) :
    ((((lowerLoop rs s).run outer).run sc).run before).run memo = .error why ↔
    if LowerKernel.loopGuard s then
      ((((lowerLoop rs (LowerKernel.loopRewrite s)).run outer).run sc).run before).run memo = .error why
    else
      ((((lowerList rs (LowerKernel.loopBody s)).run (entry outer)).run sc).run before).run memo =
        .error why := by
  cases mode : LowerKernel.loopGuard s with
  | true =>
    simp only [↓reduceIte]
    rw [LowerKernel.fixed.2.2, Coverage.loopStep_rewrite _ _ rs s mode]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [LowerKernel.fixed.2.2, Coverage.loopStep_finish _ _ rs s mode]
    exact loopFinish_error_iff _ _ _ _ _ _ outer sc before memo why

private theorem do_first_cut [FreshNames] (spec : RawLoopSpec) (c : RawExpr)
    (init upd : List RawStmt) :
    ∃ K : LoopFlags → List RawStmt × List Abrupt → Var → LowerM (RawStmt × List Abrupt),
      ∀ bodyCall : LowerM (List RawStmt × List Abrupt),
      LowerKernel.loopFinish spec c init upd true bodyCall =
        (do let outer ← get; set (entry outer); let r ← bodyCall
            let first ← (show LowerM Var from freshCapture "first")
            K outer r first) :=
  ⟨_, fun _ => rfl⟩

/-- A successful production do-loop reaches the actual first capture above its caller's reserved floor. -/
theorem do_first_reserved [FreshNames] (rs : Option (List String)) (spec : RawLoopSpec)
    (source : List RawStmt) (c : RawExpr) (out : RawStmt) (ab : List Abrupt)
    (outer final : LoopFlags) (sc : ElabScope) (before after : ECtx × Nat)
    (memo memo' : CallMemo) (names : List String) (start : Nat)
    (reserved : ValuesV2.nextIndex names start ≤ before.2)
    (run : ((((lowerLoop rs (.doWhile spec source c)).run outer).run sc).run before).run memo =
      .ok ((((out, ab), final), after), memo')) :
    ∃ K : LoopFlags → List RawStmt × List Abrupt → Var → LowerM (RawStmt × List Abrupt),
      (∀ bodyCall : LowerM (List RawStmt × List Abrupt),
        LowerKernel.loopFinish spec c [] [] true bodyCall =
          (do let caller ← get; set (entry caller); let r ← bodyCall
              let first ← (show LowerM Var from freshCapture "first")
              K caller r first)) ∧
      ∃ body kinds flags st m,
        ((((lowerList rs source).run (entry outer)).run sc).run before).run memo =
          .ok ((((body, kinds), flags), st), m) ∧
        st.1 = before.1 ∧ m = memo ∧ before.2 ≤ st.2 ∧
        ValuesV2.nextIndex names start ≤ st.2 ∧
        ((((show LowerM String from do pure (toString (← freshCapture "first"))).run flags).run sc).run st).run m =
          .ok (((FreshNames.name "first" st.2, flags), (st.1, st.2 + 1)), m) ∧
        (((((K outer (body, kinds) (.fresh "first" st.2)).run flags).run sc).run
          (st.1, st.2 + 1)).run m = .ok ((((out, ab), final), after), memo')) ∧
        FreshNames.parse (FreshNames.name "first" st.2) = some ("first", st.2) ∧
        FreshNames.name "first" st.2 ∉ names ∧
        ∀ spelling ∈ names, FreshNames.parse spelling ≠ some ("first", st.2) := by
  have bodyReceipt := loop_success_prefixes_reserved rs (.doWhile spec source c)
    out ab outer final sc before after memo memo' names start reserved run
  dsimp only [LowerKernel.loopGuard, LowerKernel.loopParts, LowerKernel.loopBody] at bodyReceipt
  obtain ⟨body, kinds, flags, st, m, child, ctx, cache, grow, floor⟩ := bodyReceipt
  obtain ⟨K, cut⟩ := do_first_cut spec c [] []
  refine ⟨K, cut, body, kinds, flags, st, m, child, ctx, cache, grow, floor, ?_, ?_,
    (first_disjoint names start st.2 floor).1,
    (first_disjoint names start st.2 floor).2.1,
    (first_disjoint names start st.2 floor).2.2⟩
  · exact first_capture flags sc st.1 st.2 m
  · rw [LowerKernel.fixed.2.2, Coverage.loopStep_finish _ _ rs _ rfl] at run
    dsimp only [LowerKernel.loopParts, LowerKernel.loopBody] at run
    rw [cut] at run
    change ((((lowerList rs source >>= fun result => do
      let first ← (show LowerM Var from freshCapture "first")
      K outer result first).run (entry outer)).run sc).run before).run memo = _ at run
    rw [run_bind_ok (lowerList rs source) _ (entry outer) flags sc before st memo m
      (body, kinds) child] at run
    rw [run_bind_ok (show LowerM Var from freshCapture "first")
      _ flags flags sc st (st.1, st.2 + 1) m m (.fresh "first" st.2) rfl] at run
    exact run

private theorem condition_cut [FreshNames] (spec : RawLoopSpec) (c : RawExpr)
    (init body : List RawStmt) (kinds : List Abrupt) (flags : LoopFlags)
    (nonempty : (kinds.filter (· != .cnt)).isEmpty = false) :
    ∃ K : LoopFlags → RawExpr → LowerM (RawStmt × List Abrupt), ∀ outer sc locals counter memo,
      ((((LowerKernel.loopFinish spec c init [] false (do set flags; pure (body, kinds))).run outer).run
        sc).run (locals, counter)).run memo =
      ((((notAny (kinds.filter (· != .cnt)) (some c) >>= K outer).run flags).run sc).run
        (locals, counter)).run memo := by
  cases held : flags.cnt <;> exact ⟨_, fun outer sc locals counter memo => by
    unfold LowerKernel.loopFinish
    rw [run_bind_ok _ _ outer outer sc _ _ memo memo outer rfl,
      run_bind_ok _ _ outer (entry outer) sc _ _ memo memo PUnit.unit rfl,
      run_bind_ok _ _ (entry outer) flags sc _ _ memo memo (body, kinds) rfl]
    simp only [pure_bind, List.isEmpty_nil, Bool.false_eq_true, ↓reduceIte]
    rw [run_bind_ok (get : LowerM LoopFlags) _ flags flags sc _ _ memo memo flags rfl]
    simp only [held, nonempty, Bool.false_eq_true, ↓reduceIte]
    rfl⟩
/-- A production for-loop with empty update reaches its nonempty exit-condition guard
at the derived body world; ordered allocation and its real continuation retain reservation. -/
theorem for_condition_reserved [FreshNames] (rs : Option (List String)) (spec : RawLoopSpec)
    (init source : List RawStmt) (c : RawExpr) (out : RawStmt) (ab : List Abrupt)
    (outer final : LoopFlags) (sc : ElabScope) (before after : ECtx × Nat)
    (memo memo' : CallMemo) (names : List String) (start : Nat)
    (reserved : ValuesV2.nextIndex names start ≤ before.2)
    (run : ((((lowerLoop rs (.forLoop spec init (some c) [] source)).run outer).run sc).run before).run
      memo = .ok ((((out, ab), final), after), memo')) :
    ∃ body kinds flags st m,
      ((((lowerList rs source).run (entry outer)).run sc).run before).run memo =
        .ok ((((body, kinds), flags), st), m) ∧
      st.1 = before.1 ∧ m = memo ∧ before.2 ≤ st.2 ∧
      ValuesV2.nextIndex names start ≤ st.2 ∧
      ((kinds.filter (· != .cnt)).isEmpty = true →
        ab = [] ∧ final = { outer with ret := if !outer.inLoop then outer.ret else flags.ret } ∧
          after = st ∧ memo' = m) ∧
      ((kinds.filter (· != .cnt)).isEmpty = false →
        ∃ K : LoopFlags → RawExpr → LowerM (RawStmt × List Abrupt),
          (∀ caller scope locals counter cache,
            ((((LowerKernel.loopFinish spec c init [] false (do set flags; pure (body, kinds))).run
              caller).run scope).run (locals, counter)).run cache =
            ((((notAny (kinds.filter (· != .cnt)) (some c) >>= K caller).run flags).run scope).run
              (locals, counter)).run cache) ∧
          let (xs, next, n) := orderedNames (kinds.filter (· != .cnt)) flags st.2
          let guard := RawExpr.andAll (xs.map fun x => RawExpr.unop .not (.name x)) c
          ((((notAny (kinds.filter (· != .cnt)) (some c)).run flags).run sc).run st).run m =
            .ok (((guard, next), (st.1, n)), m) ∧
          (((((K outer guard).run next).run sc).run (st.1, n)).run m =
            .ok ((((out, ab), final), after), memo')) ∧
          ValuesV2.nextIndex names start ≤ n ∧
          (∀ x ∈ xs, ReservedOrigin flags st.2 names x) ∧
          ∀ k x, selected k next = some x → ReservedOrigin flags st.2 names x) := by
  have receipt := loop_success_prefixes_reserved rs (.forLoop spec init (some c) [] source)
    out ab outer final sc before after memo memo' names start reserved run
  dsimp only [LowerKernel.loopGuard, LowerKernel.loopParts, LowerKernel.loopBody] at receipt
  obtain ⟨body, kinds, flags, st, m, child, ctx, cache, grow, floor⟩ := receipt
  refine ⟨body, kinds, flags, st, m, child, ctx, cache, grow, floor, ?_, ?_⟩
  · intro noExits
    have empty : kinds.filter (· != .cnt) = [] := List.isEmpty_iff.mp noExits
    have noReturn : Abrupt.ret ∉ kinds := by
      intro member
      have survivor : Abrupt.ret ∈ kinds.filter (· != .cnt) :=
        List.mem_filter.mpr ⟨member, by decide⟩
      simp only [empty, List.not_mem_nil] at survivor
    have actualRun := run
    rw [LowerKernel.fixed.2.2, Coverage.loopStep_finish _ _ rs _ rfl] at actualRun
    dsimp only [LowerKernel.loopParts, LowerKernel.loopBody, Option.getD] at actualRun
    have known := loop_exit_no_return_no_update spec c init (lowerList rs source) outer sc
      before.1 before.2 memo body kinds noReturn flags st m child
    simp only [empty, orderedNames] at known
    have worlds := congrArg (fun p => (p.1.1.1.2, p.1.1.2, p.1.2, p.2))
      (Except.ok.inj (known.symm.trans actualRun))
    simp only [Prod.mk.injEq] at worlds
    exact ⟨worlds.1.symm, worlds.2.1.symm, worlds.2.2.1.symm, worlds.2.2.2.symm⟩
  · intro nonempty
    obtain ⟨K, cut⟩ := condition_cut spec c init body kinds flags nonempty
    refine ⟨K, cut, ?_⟩
    rcases order : orderedNames (kinds.filter (· != .cnt)) flags st.2 with ⟨xs, next, n⟩
    have guardRun := notAny_ordered_condition (kinds.filter (· != .cnt)) flags c sc st.1 st.2 m
    simp only [order] at guardRun
    have provenance := orderedNames_reserved (kinds.filter (· != .cnt)) flags names start st.2 floor
    simp only [order] at provenance
    refine ⟨guardRun, ?_, provenance.1, provenance.2⟩
    rw [LowerKernel.fixed.2.2, Coverage.loopStep_finish _ _ rs _ rfl] at run
    dsimp only [LowerKernel.loopParts, LowerKernel.loopBody, Option.getD] at run
    rw [loopFinish_body_run_ok spec c init [] false (lowerList rs source) outer flags sc before st
      memo m (body, kinds) child] at run
    rw [cut outer sc st.1 st.2 m] at run
    rw [run_bind_ok _ _ flags next sc st (st.1, n) m m _ guardRun] at run
    exact run

private theorem visit_stable [FreshNames] (k : Abrupt) (fl : LoopFlags) (counter : Nat) :
    let (x, next, _) := selectStep k fl counter
    selected k next = some x ∧ ∀ j y, selected j fl = some y → selected j next = some y := by
  cases choice : selected k fl with
  | some x =>
    simp only [selectStep, choice]
    exact ⟨True.intro, fun _ _ held => held⟩
  | none =>
    simp only [selectStep, choice]
    constructor
    · cases k <;> rfl
    · intro j y held
      cases k <;> cases j <;> simp_all [selected, install]

private theorem revisit_invariant [FreshNames] (ks : List Abrupt) (fl : LoopFlags) (counter : Nat) :
    let (xs, final, n) := orderedNames ks fl counter
    (∀ k x, selected k fl = some x → selected k final = some x) ∧
      orderedNames ks final n = (xs, final, n) := by
  induction ks generalizing fl counter with
  | nil => exact ⟨fun _ _ held => held, rfl⟩
  | cons k ks ih =>
    rcases step : selectStep k fl counter with ⟨x, next, n⟩
    rcases tail : orderedNames ks next n with ⟨xs, final, m⟩
    have visit := visit_stable k fl counter
    simp only [step] at visit
    have rest := ih next n
    simp only [tail] at rest
    simp only [orderedNames, step, tail]
    constructor
    · intro j y held
      exact rest.1 j y (visit.2 j y held)
    · have held := rest.1 k x visit.1
      simp only [selectStep, held, rest.2]

/-- A second ordered visit reuses every spelling installed by the first, including duplicates. -/
theorem orderedNames_revisit [FreshNames] (ks : List Abrupt) (fl : LoopFlags) (counter : Nat) :
    let (xs, final, n) := orderedNames ks fl counter
    orderedNames ks final n = (xs, final, n) := by
  have stable := revisit_invariant ks fl counter
  rcases result : orderedNames ks fl counter with ⟨xs, final, n⟩
  simp only [result] at stable ⊢
  exact stable.2
/-- The actual bare-then-conditioned pair reuses all first-pass allocations and names. -/
theorem notAny_twice [FreshNames] (ks : List Abrupt) (fl : LoopFlags) (c : RawExpr)
    (sc : ElabScope) (locals : ECtx) (counter : Nat) (memo : CallMemo) :
    let (xs, next, n) := orderedNames ks fl counter
    let bare := match (xs.map fun x => RawExpr.unop .not (.name x)).reverse with
      | g :: rest => RawExpr.andAll rest.reverse g
      | [] => RawExpr.bool true
    ((((do let a ← notAny ks
           let b ← notAny ks (some c)
           pure (a, b) : LowerM (RawExpr × RawExpr)).run fl).run sc).run (locals, counter)).run memo =
      .ok ((((bare, RawExpr.andAll (xs.map fun x => .unop .not (.name x)) c), next),
        (locals, n)), memo) := by
  rcases order : orderedNames ks fl counter with ⟨xs, next, n⟩
  have bare := notAny_ordered_bare ks fl sc locals counter memo
  simp only [order] at bare ⊢
  have again := orderedNames_revisit ks fl counter
  simp only [order] at again
  have condition := notAny_ordered_condition ks next c sc locals n memo
  simp only [again] at condition
  rw [run_bind_ok _ _ fl next sc _ _ memo memo _ bare,
    run_bind_ok _ _ next next sc _ _ memo memo _ condition]
  rfl

private theorem update_cut [FreshNames] (spec : RawLoopSpec) (c : RawExpr)
    (init body : List RawStmt) (u : RawStmt) (us : List RawStmt)
    (kinds : List Abrupt) (flags : LoopFlags)
    (nonempty : (kinds.filter (· != Abrupt.cnt)).isEmpty = false) :
    ∃ K : LoopFlags → RawExpr → RawExpr → LowerM (RawStmt × List Abrupt),
      ∀ outer sc locals counter memo,
      ((((LowerKernel.loopFinish spec c init (u :: us) false (do set flags; pure (body, kinds))).run
        outer).run sc).run (locals, counter)).run memo =
      ((((do let a ← notAny (kinds.filter (· != Abrupt.cnt))
             let b ← notAny (kinds.filter (· != Abrupt.cnt)) (some c)
             K outer a b).run flags).run sc).run (locals, counter)).run memo := by
  cases held : flags.cnt <;> exact ⟨_, fun outer sc locals counter memo => by
    unfold LowerKernel.loopFinish
    rw [run_bind_ok _ _ outer outer sc _ _ memo memo outer rfl,
      run_bind_ok _ _ outer (entry outer) sc _ _ memo memo PUnit.unit rfl,
      run_bind_ok _ _ (entry outer) flags sc _ _ memo memo (body, kinds) rfl]
    simp only [pure_bind, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    rw [run_bind_ok (get : LowerM LoopFlags) _ flags flags sc _ _ memo memo flags rfl]
    simp only [held, nonempty, Bool.false_eq_true, ↓reduceIte]
    rfl⟩

/-- When filtered exits are nonempty, a nonempty-update for-loop reaches both guards;
the condition reuses the bare guard's exact spellings and complete state. -/
theorem for_update_guards_reserved [FreshNames] (rs : Option (List String)) (spec : RawLoopSpec)
    (init source : List RawStmt) (u : RawStmt) (us : List RawStmt) (c : RawExpr)
    (out : RawStmt) (ab : List Abrupt) (outer final : LoopFlags) (sc : ElabScope)
    (before after : ECtx × Nat) (memo memo' : CallMemo) (names : List String) (start : Nat)
    (reserved : ValuesV2.nextIndex names start ≤ before.2)
    (run : ((((lowerLoop rs (.forLoop spec init (some c) (u :: us) source)).run outer).run sc).run
      before).run memo = .ok ((((out, ab), final), after), memo')) :
    ∃ body kinds flags st m,
      ((((lowerList rs source).run (entry outer)).run sc).run before).run memo =
        .ok ((((body, kinds), flags), st), m) ∧
      st.1 = before.1 ∧ m = memo ∧ before.2 ≤ st.2 ∧
      ValuesV2.nextIndex names start ≤ st.2 ∧
      ((kinds.filter (· != .cnt)).isEmpty = false →
        ∃ K : LoopFlags → RawExpr → RawExpr → LowerM (RawStmt × List Abrupt),
          (∀ caller scope locals counter cache,
            ((((LowerKernel.loopFinish spec c init (u :: us) false (do set flags; pure (body, kinds))).run
              caller).run scope).run (locals, counter)).run cache =
            ((((do let a ← notAny (kinds.filter (· != Abrupt.cnt))
                   let b ← notAny (kinds.filter (· != Abrupt.cnt)) (some c)
                   K caller a b).run flags).run scope).run (locals, counter)).run cache) ∧
          let (xs, next, n) := orderedNames (kinds.filter (· != .cnt)) flags st.2
          let bare := match (xs.map fun x => RawExpr.unop .not (.name x)).reverse with
            | g :: rest => RawExpr.andAll rest.reverse g
            | [] => RawExpr.bool true
          let condition := RawExpr.andAll (xs.map fun x => RawExpr.unop .not (.name x)) c
          ((((do let a ← notAny (kinds.filter (· != Abrupt.cnt))
                 let b ← notAny (kinds.filter (· != Abrupt.cnt)) (some c)
                 pure (a, b) : LowerM (RawExpr × RawExpr)).run flags).run sc).run st).run m =
            .ok ((((bare, condition), next), (st.1, n)), m) ∧
          (((((K outer bare condition).run next).run sc).run (st.1, n)).run m =
            .ok ((((out, ab), final), after), memo')) ∧
          ValuesV2.nextIndex names start ≤ n ∧
          (∀ x ∈ xs, ReservedOrigin flags st.2 names x) ∧
          ∀ k x, selected k next = some x → ReservedOrigin flags st.2 names x) := by
  have receipt := loop_success_prefixes_reserved rs (.forLoop spec init (some c) (u :: us) source)
    out ab outer final sc before after memo memo' names start reserved run
  dsimp only [LowerKernel.loopGuard, LowerKernel.loopParts, LowerKernel.loopBody] at receipt
  obtain ⟨body, kinds, flags, st, m, child, ctx, cache, grow, floor⟩ := receipt
  refine ⟨body, kinds, flags, st, m, child, ctx, cache, grow, floor, ?_⟩
  intro nonempty
  obtain ⟨K, cut⟩ := update_cut spec c init body u us kinds flags nonempty
  refine ⟨K, cut, ?_⟩
  rcases order : orderedNames (kinds.filter (· != .cnt)) flags st.2 with ⟨xs, next, n⟩
  have pairRun := notAny_twice (kinds.filter (· != .cnt)) flags c sc st.1 st.2 m
  simp only [order] at pairRun
  have provenance := orderedNames_reserved (kinds.filter (· != .cnt)) flags names start st.2 floor
  simp only [order] at provenance
  refine ⟨pairRun, ?_, provenance.1, provenance.2⟩
  rw [LowerKernel.fixed.2.2, Coverage.loopStep_finish _ _ rs _ rfl] at run
  dsimp only [LowerKernel.loopParts, LowerKernel.loopBody, Option.getD] at run
  rw [loopFinish_body_run_ok spec c init (u :: us) false (lowerList rs source) outer flags sc
    before st memo m (body, kinds) child, cut outer sc st.1 st.2 m] at run
  let pairCall : LowerM (RawExpr × RawExpr) := do
    let a ← notAny (kinds.filter (· != Abrupt.cnt))
    let b ← notAny (kinds.filter (· != Abrupt.cnt)) (some c)
    pure (a, b)
  have finish : ((((pairCall >>= fun p => K outer p.1 p.2).run flags).run sc).run st).run m =
      .ok ((((out, ab), final), after), memo') := by
    simpa only [pairCall, bind_assoc, pure_bind] using run
  rw [run_bind_ok _ _ flags next sc st (st.1, n) m m _ pairRun] at finish
  exact finish

/-- Omitting a for condition is the same actual lowering action as supplying true. -/
theorem for_default_condition [FreshNames] (rs : Option (List String)) (spec : RawLoopSpec)
    (init upd source : List RawStmt) :
    lowerLoop rs (.forLoop spec init none upd source) =
      lowerLoop rs (.forLoop spec init (some (.bool true)) upd source) := by
  rw [LowerKernel.fixed.2.2, Coverage.loopStep_finish _ _ rs _ rfl,
    LowerKernel.fixed.2.2, Coverage.loopStep_finish _ _ rs _ rfl]
  rfl

private theorem do_guard_cut [FreshNames] (spec : RawLoopSpec) (c : RawExpr)
    (body : List RawStmt) (kinds : List Abrupt) (flags : LoopFlags)
    (nonempty : (kinds.filter (· != Abrupt.cnt)).isEmpty = false) :
    ∃ K : LoopFlags → Var → RawExpr → LowerM (RawStmt × List Abrupt),
      ∀ outer sc locals counter memo,
      ((((LowerKernel.loopFinish spec c [] [] true (do set flags; pure (body, kinds))).run outer).run
        sc).run (locals, counter)).run memo =
      ((((do let first ← (show LowerM Var from freshCapture "first")
             let guard ← notAny (kinds.filter (· != Abrupt.cnt))
               (some (.binop .or (.name (toString first)) c))
             K outer first guard).run flags).run sc).run (locals, counter)).run memo := by
  cases held : flags.cnt <;> exact ⟨_, fun outer sc locals counter memo => by
    unfold LowerKernel.loopFinish
    rw [run_bind_ok _ _ outer outer sc _ _ memo memo outer rfl,
      run_bind_ok _ _ outer (entry outer) sc _ _ memo memo PUnit.unit rfl,
      run_bind_ok _ _ (entry outer) flags sc _ _ memo memo (body, kinds) rfl]
    simp only [pure_bind, List.isEmpty_nil, ↓reduceIte]
    rw [run_bind_ok (show LowerM Var from freshCapture "first") _ flags flags sc
      (locals, counter) (locals, counter + 1) memo memo (.fresh "first" counter) rfl]
    rw [run_bind_ok (show LowerM Var from freshCapture "first") _ flags flags sc
      (locals, counter) (locals, counter + 1) memo memo (.fresh "first" counter) rfl]
    generalize (Var.fresh "first" counter) = first
    rw [run_bind_ok (get : LowerM LoopFlags) _ flags flags sc _ _ memo memo flags rfl]
    simp only [held, nonempty, Bool.false_eq_true, ↓reduceIte]
    rfl⟩

private theorem do_empty_state [FreshNames] (spec : RawLoopSpec) (c : RawExpr)
    (body : List RawStmt) (kinds : List Abrupt) (flags outer : LoopFlags)
    (empty : kinds.filter (· != Abrupt.cnt) = [])
    (sc : ElabScope) (locals : ECtx) (counter : Nat) (memo : CallMemo) :
    ∃ out, ((((LowerKernel.loopFinish spec c [] [] true
      (do set flags; pure (body, kinds))).run outer).run sc).run (locals, counter)).run memo =
      .ok ((((out, []), { outer with ret := if !outer.inLoop then outer.ret else flags.ret }),
        (locals, counter + 1)), memo) := by
  unfold LowerKernel.loopFinish
  rw [run_bind_ok _ _ outer outer sc _ _ memo memo outer rfl,
    run_bind_ok _ _ outer (entry outer) sc _ _ memo memo PUnit.unit rfl,
    run_bind_ok _ _ (entry outer) flags sc _ _ memo memo (body, kinds) rfl]
  simp only [pure_bind, List.isEmpty_nil, ↓reduceIte]
  rw [run_bind_ok (show LowerM Var from freshCapture "first") _ flags flags sc
    (locals, counter) (locals, counter + 1) memo memo (.fresh "first" counter) rfl]
  cases hc : flags.cnt <;> cases hb : flags.brk <;> cases ho : outer.inLoop <;>
    simp [empty, hc, hb] <;> exact ⟨_, rfl⟩

/-- Empty filtered exits skip the production do-loop guard; nonempty exits reach it after first.
The guard starts at the body's counter plus one, with the body's exact flags and memo. -/
theorem do_condition_reserved [FreshNames] (rs : Option (List String)) (spec : RawLoopSpec)
    (source : List RawStmt) (c : RawExpr) (out : RawStmt) (ab : List Abrupt)
    (outer final : LoopFlags) (sc : ElabScope) (before after : ECtx × Nat)
    (memo memo' : CallMemo) (names : List String) (start : Nat)
    (reserved : ValuesV2.nextIndex names start ≤ before.2)
    (run : ((((lowerLoop rs (.doWhile spec source c)).run outer).run sc).run before).run memo =
      .ok ((((out, ab), final), after), memo')) :
    ∃ body kinds flags st m,
      ((((lowerList rs source).run (entry outer)).run sc).run before).run memo =
        .ok ((((body, kinds), flags), st), m) ∧
      st.1 = before.1 ∧ m = memo ∧ before.2 ≤ st.2 ∧
      ValuesV2.nextIndex names start ≤ st.2 ∧
      ((kinds.filter (· != .cnt)).isEmpty = true →
        ab = [] ∧ final = { outer with ret := if !outer.inLoop then outer.ret else flags.ret } ∧
          after = (st.1, st.2 + 1) ∧ memo' = m) ∧
      ((kinds.filter (· != .cnt)).isEmpty = false →
        ∃ K : LoopFlags → Var → RawExpr → LowerM (RawStmt × List Abrupt),
          (∀ caller scope locals counter cache,
            ((((LowerKernel.loopFinish spec c [] [] true (do set flags; pure (body, kinds))).run
              caller).run scope).run (locals, counter)).run cache =
            ((((do let first ← (show LowerM Var from freshCapture "first")
                   let guard ← notAny (kinds.filter (· != Abrupt.cnt))
                     (some (.binop .or (.name (toString first)) c))
                   K caller first guard).run flags).run scope).run (locals, counter)).run cache) ∧
          let first := FreshNames.name "first" st.2
          let (xs, next, n) := orderedNames (kinds.filter (· != .cnt)) flags (st.2 + 1)
          let guard := RawExpr.andAll (xs.map fun x => .unop .not (.name x))
            (.binop .or (.name first) c)
          ((((show LowerM Var from freshCapture "first").run flags).run sc).run st).run m =
            .ok ((((.fresh "first" st.2), flags), (st.1, st.2 + 1)), m) ∧
          ((((notAny (kinds.filter (· != .cnt))
            (some (.binop .or (.name first) c))).run flags).run sc).run (st.1, st.2 + 1)).run m =
            .ok (((guard, next), (st.1, n)), m) ∧
          (((((K outer (.fresh "first" st.2) guard).run next).run sc).run (st.1, n)).run m =
            .ok ((((out, ab), final), after), memo')) ∧
          FreshNames.parse first = some ("first", st.2) ∧ first ∉ names ∧
          (∀ spelling ∈ names, FreshNames.parse spelling ≠ some ("first", st.2)) ∧
          ValuesV2.nextIndex names start ≤ n ∧
          (∀ x ∈ xs, ReservedOrigin flags (st.2 + 1) names x) ∧
          ∀ k x, selected k next = some x → ReservedOrigin flags (st.2 + 1) names x) := by
  have receipt := loop_success_prefixes_reserved rs (.doWhile spec source c)
    out ab outer final sc before after memo memo' names start reserved run
  dsimp only [LowerKernel.loopGuard, LowerKernel.loopParts, LowerKernel.loopBody] at receipt
  obtain ⟨body, kinds, flags, st, m, child, ctx, cache, grow, floor⟩ := receipt
  refine ⟨body, kinds, flags, st, m, child, ctx, cache, grow, floor, ?_, ?_⟩
  · intro noExits
    obtain ⟨knownOut, known⟩ := do_empty_state spec c body kinds flags outer
      (List.isEmpty_iff.mp noExits) sc st.1 st.2 m
    have actualRun := run
    rw [LowerKernel.fixed.2.2, Coverage.loopStep_finish _ _ rs _ rfl] at actualRun
    dsimp only [LowerKernel.loopParts, LowerKernel.loopBody] at actualRun
    rw [loopFinish_body_run_ok spec c [] [] true (lowerList rs source) outer flags sc before st
      memo m (body, kinds) child] at actualRun
    have worlds := congrArg (fun p => (p.1.1.1.2, p.1.1.2, p.1.2, p.2))
      (Except.ok.inj (known.symm.trans actualRun))
    simp only [Prod.mk.injEq] at worlds
    exact ⟨worlds.1.symm, worlds.2.1.symm, worlds.2.2.1.symm, worlds.2.2.2.symm⟩
  · intro nonempty
    obtain ⟨K, cut⟩ := do_guard_cut spec c body kinds flags nonempty
    refine ⟨K, cut, ?_⟩
    rcases order : orderedNames (kinds.filter (· != .cnt)) flags (st.2 + 1) with ⟨xs, next, n⟩
    have guardRun := notAny_ordered_condition (kinds.filter (· != .cnt)) flags
      (.binop .or (.name (FreshNames.name "first" st.2)) c) sc st.1 (st.2 + 1) m
    simp only [order] at guardRun
    have provenance := orderedNames_reserved (kinds.filter (· != .cnt)) flags names start
      (st.2 + 1) (Nat.le_trans floor (Nat.le_succ _))
    simp only [order] at provenance
    have safe := first_disjoint names start st.2 floor
    refine ⟨rfl, guardRun, ?_, safe.1, safe.2.1, safe.2.2, provenance.1, provenance.2⟩
    rw [LowerKernel.fixed.2.2, Coverage.loopStep_finish _ _ rs _ rfl] at run
    dsimp only [LowerKernel.loopParts, LowerKernel.loopBody] at run
    rw [loopFinish_body_run_ok spec c [] [] true (lowerList rs source) outer flags sc before st
      memo m (body, kinds) child, cut outer sc st.1 st.2 m] at run
    rw [run_bind_ok (show LowerM Var from freshCapture "first") _ flags flags sc st
      (st.1, st.2 + 1) m m (.fresh "first" st.2) rfl] at run
    change ((((notAny (kinds.filter (· != .cnt))
      (some (.binop .or (.name (FreshNames.name "first" st.2)) c)) >>=
      K outer (.fresh "first" st.2)).run flags).run sc).run (st.1, st.2 + 1)).run m = _ at run
    rw [run_bind_ok _ _ flags next sc (st.1, st.2 + 1) (st.1, n) m m _ guardRun] at run
    exact run

/-- Actual list success derives the tail world before its guarded suffix.
Guard reachability is concluded from the production branch conditions, never assumed at the root. -/
theorem list_success_guard_reserved [FreshNames] (rs : Option (List String))
    (s : RawStmt) (ss out : List RawStmt) (ab : List Abrupt)
    (fl final : LoopFlags) (sc : ElabScope) (before after : ECtx × Nat)
    (memo memo' : CallMemo) (names : List String) (start : Nat)
    (reserved : ValuesV2.nextIndex names start ≤ before.2)
    (run : ((((lowerList rs (s :: ss)).run fl).run sc).run before).run memo =
      .ok ((((out, ab), final), after), memo')) :
    ∃ head ah mid st m,
      ((((lowerStmt rs s).run fl).run sc).run before).run memo =
        .ok ((((head, ah), mid), st), m) ∧
      st.1 = before.1 ∧ m = memo ∧ before.2 ≤ st.2 ∧
      ValuesV2.nextIndex names start ≤ st.2 ∧
      (ah.isEmpty = false → s.isJump = false →
        ∃ tail other next st2 m2,
          ((((lowerList rs ss).run mid).run sc).run st).run m =
            .ok ((((tail, other), next), st2), m2) ∧
          st2.1 = before.1 ∧ m2 = memo ∧ st.2 ≤ st2.2 ∧
          ValuesV2.nextIndex names start ≤ st2.2 ∧
          (tail.isEmpty = false →
            let (xs, flags, n) := orderedNames ah next st2.2
            let guard := match (xs.map fun x => RawExpr.unop .not (.name x)).reverse with
              | g :: rest => RawExpr.andAll rest.reverse g
              | [] => RawExpr.bool true
            ((((notAny ah).run next).run sc).run st2).run m2 =
              .ok (((guard, flags), (st2.1, n)), m2) ∧
            out = [head, RawStmt.ite guard tail []] ∧ ab = Abrupt.union ah other ∧
            final = flags ∧ after = (st2.1, n) ∧ memo' = m2 ∧
            ValuesV2.nextIndex names start ≤ n ∧
            (∀ x ∈ xs, ReservedOrigin next st2.2 names x) ∧
            ∀ k x, selected k flags = some x → ReservedOrigin next st2.2 names x)) := by
  obtain ⟨head, ah, mid, st, m, headRun, ctx, cache, grow, floor, ctxRoot, cacheRoot, tailCall⟩ :=
    list_success_prefixes_reserved rs s ss out ab fl final sc before after memo memo'
      names start reserved run
  refine ⟨head, ah, mid, st, m, headRun, ctx, cache, grow, floor, ?_⟩
  intro abrupt notJump
  obtain ⟨tail, other, next, st2, m2, tailRun, ctx2, cache2, grow2, floor2⟩ :=
    tailCall (Or.inr notJump)
  refine ⟨tail, other, next, st2, m2, tailRun, ctx2, cache2, grow2, floor2, ?_⟩
  intro nonempty
  have actual := list_guard_reserved rs s head ss tail ah other fl mid next sc before st st2
    memo m m2 names start reserved headRun tailRun abrupt notJump nonempty
  rcases order : orderedNames ah next st2.2 with ⟨xs, flags, n⟩
  simp only [order] at actual ⊢
  have guardRun := notAny_ordered_bare ah next sc st2.1 st2.2 m2
  simp only [order] at guardRun
  have worlds := congrArg (fun p => (p.1.1.1.1, p.1.1.1.2, p.1.1.2, p.1.2, p.2))
    (Except.ok.inj (run.symm.trans actual.1))
  simp only [Prod.mk.injEq] at worlds
  exact ⟨guardRun, worlds.1, worlds.2.1, worlds.2.2.1, worlds.2.2.2.1,
    worlds.2.2.2.2, actual.2.2.2⟩

/-- The actual reserved entry lowers its body from empty flags at the computed floor.
This extracts the child run; it does not assert that every typed callee uses this entry. -/
theorem reserved_entry_receipt [FreshNames] (extra : List String) (rs : Option (List String))
    (input output : List RawStmt) (sc : ElabScope) (locals : ECtx) (start : Nat)
    (memo memo' : CallMemo) (after : ECtx × Nat)
    (run : (((LoopFlags.lowerWithReservedFlags extra rs input).run sc).run
      (locals, start)).run memo = .ok ((output, after), memo')) :
    ∃ kinds flags,
      ((((lowerList rs input).run {}).run sc).run
        (locals, ValuesV2.nextIndex (LoopFlags.protectedNames extra sc locals) start)).run memo =
        .ok ((((output, kinds), flags), after), memo') ∧
      after.1 = locals ∧
      ValuesV2.nextIndex (LoopFlags.protectedNames extra sc locals) start ≤ after.2 ∧
      memo' = memo := by
  rw [LoopFlags.lowerWithReservedFlags_run, lowerLoops_empty] at run
  simp only [StateT.run', Functor.map, bind, StateT.bind, StateT.map, ReaderT.bind,
    StateT.run, ReaderT.run, Except.bind] at run
  cases child : lowerList rs input {} sc
    (locals, ValuesV2.nextIndex (LoopFlags.protectedNames extra sc locals) start) memo with
  | error why =>
    rw [child] at run
    cases run
  | ok receipt =>
    rcases receipt with ⟨⟨⟨⟨body, kinds⟩, flags⟩, state⟩, cache⟩
    rw [child] at run
    cases run
    exact ⟨kinds, flags, child,
      LoopCounter.lowerList_preserves_flags rs input body kinds {} flags sc _ state memo cache child⟩

/-- A body entered at the computed protected-name floor threads its actual world
into the ordered guards. The prefix allocation clause derives its floor from
that setup, including when the body or guard list is empty. Held spellings and
duplicate kinds need no side conditions. Origins here are body-relative. -/
theorem entry_body_guard_receipt [FreshNames] (rs : Option (List String))
    (input body : List RawStmt) (ab ks : List Abrupt) (outer bodyfl : LoopFlags)
    (sc : ElabScope) (locals : ECtx) (memo : CallMemo)
    (st : ECtx × Nat) (memo' : CallMemo) (extra : List String) (start : Nat)
    (runs : ((((lowerList rs input).run (entry outer)).run sc).run
      (locals, ValuesV2.nextIndex (LoopFlags.protectedNames extra sc locals) start)).run memo =
        .ok ((((body, ab), bodyfl), st), memo')) :
    let names := LoopFlags.protectedNames extra sc locals
    let floor := ValuesV2.nextIndex names start
    let (xs, final, n) := orderedNames ks bodyfl st.2
    st.1 = locals ∧ memo' = memo ∧ floor ≤ st.2 ∧
    ((((do let _ ← lowerList rs input
           ks.mapM fun k => do pure (RawExpr.unop .not (.name (← LoopFlags.flag k))) :
         LowerM (List RawExpr)).run (entry outer)).run sc).run (locals, floor)).run memo =
      .ok (((xs.map (fun x => RawExpr.unop .not (.name x)), final), (locals, n)), memo) ∧
    floor ≤ n ∧ (∀ x ∈ xs, ReservedOrigin bodyfl st.2 names x) ∧
    (∀ k x, selected k final = some x → ReservedOrigin bodyfl st.2 names x) ∧
    (∀ visited k, let (_, next, index) := orderedNames visited bodyfl st.2
      selected k next = none →
      ((((do let _ ← lowerList rs input
             let _ ← visited.mapM fun j => do pure (RawExpr.unop .not (.name (← LoopFlags.flag j)))
             LoopFlags.flag k : LowerM String).run (entry outer)).run sc).run
          (locals, floor)).run memo =
        .ok (((FreshNames.name (base k) index,
          install k next (FreshNames.name (base k) index)), (locals, index + 1)), memo) ∧
      FreshNames.parse (FreshNames.name (base k) index) = some (base k, index) ∧
      FreshNames.name (base k) index ∉ names ∧
      ∀ spelling ∈ names, FreshNames.parse spelling ≠ some (base k, index)) := by
  dsimp only
  obtain ⟨ctx, grow, cache⟩ := LoopCounter.lowerList_preserves_flags rs input body ab
    (entry outer) bodyfl sc _ st memo memo' runs
  have guards := production_guards_reserved rs input body ab ks (entry outer) bodyfl sc
    locals _ memo st memo' (LoopFlags.protectedNames extra sc locals) start (Nat.le_refl _) runs
  rcases result : orderedNames ks bodyfl st.2 with ⟨xs, final, n⟩
  simp only [result] at guards ⊢
  refine ⟨ctx, cache, grow, guards.1, guards.2.1, guards.2.2.1, guards.2.2.2, ?_⟩
  intro visited k
  have fresh := guard_prefix_fresh visited k bodyfl sc st.1 st.2 memo'
    (LoopFlags.protectedNames extra sc locals) start grow
  rcases visitedResult : orderedNames visited bodyfl st.2 with ⟨ys, next, index⟩
  simp only [visitedResult] at fresh ⊢
  intro miss
  obtain ⟨run, protection⟩ := fresh miss
  refine ⟨?_, protection⟩
  rw [run_bind_ok _ _ (entry outer) bodyfl sc _ _ memo memo' _ runs]
  cases st with
  | mk l counter =>
    change l = locals at ctx
    subst l
    simpa only [cache] using run

end Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlagSites

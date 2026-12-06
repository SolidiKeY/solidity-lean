import Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags
import Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopCounter

/-! Exact local allocation sites in the existing raw loop lowerer, their
attribution to the actual `lowerStmt` jump sites, nested-loop entry flags and
callee isolation. Loop-exit restoration and typed allocation are separate obligations. -/
namespace Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlagSites

/-- The selected incoming spelling, including noncanonical spellings. -/
def selected (k : Abrupt) (fl : LoopFlags) : Option String :=
  match k with
  | .brk => fl.brk
  | .cnt => fl.cnt
  | .ret => fl.ret

def base (k : Abrupt) : String :=
  match k with
  | .brk => "brk"
  | .cnt => "cnt"
  | .ret => "ret"

/-- Change only the selected slot. -/
def install (k : Abrupt) (fl : LoopFlags) (x : String) : LoopFlags :=
  match k with
  | .brk => { fl with brk := some x }
  | .cnt => { fl with cnt := some x }
  | .ret => { fl with ret := some x }

/-- Exact execution, retaining both state layers and the incoming loop flags. -/
theorem flag_run [FreshNames] (k : Abrupt) (fl : LoopFlags) (sc : ElabScope)
    (locals : ECtx) (counter : Nat) (memo : CallMemo) :
    ((((LoopFlags.flag k).run fl).run sc).run (locals, counter)).run memo =
      match selected k fl with
      | some x => .ok (((x, fl), (locals, counter)), memo)
      | none => .ok (((FreshNames.name (base k) counter,
          install k fl (FreshNames.name (base k) counter)), (locals, counter + 1)), memo) := by
  rcases fl with ⟨b, c, r, i⟩
  cases k with
  | brk => cases b <;> rfl
  | cnt => cases c <;> rfl
  | ret => cases r <;> rfl

/-- Reuse preserves the supplied spelling, locals, counter, memo and every flag. -/
theorem flag_reuse [FreshNames] (k : Abrupt) (fl : LoopFlags) (x : String)
    (sc : ElabScope) (locals : ECtx) (counter : Nat) (memo : CallMemo)
    (reuse : selected k fl = some x) :
    ((((LoopFlags.flag k).run fl).run sc).run (locals, counter)).run memo =
      .ok (((x, fl), (locals, counter)), memo) := by
  rw [flag_run, reuse]

/-- First use advances exactly once and changes only the selected slot. -/
theorem flag_fresh [FreshNames] (k : Abrupt) (fl : LoopFlags)
    (sc : ElabScope) (locals : ECtx) (counter : Nat) (memo : CallMemo)
    (fresh : selected k fl = none) :
    ((((LoopFlags.flag k).run fl).run sc).run (locals, counter)).run memo =
      .ok (((FreshNames.name (base k) counter,
        install k fl (FreshNames.name (base k) counter)), (locals, counter + 1)), memo) := by
  rw [flag_run, fresh]

/-- The actual singleton guard reads exactly the flag returned by actual execution,
    with precisely the same final state. -/
theorem notAny_singleton [FreshNames] (k : Abrupt) (fl : LoopFlags)
    (sc : ElabScope) (locals : ECtx) (counter : Nat) (memo : CallMemo) :
    ((((notAny [k]).run fl).run sc).run (locals, counter)).run memo =
      (((((LoopFlags.flag k).run fl).run sc).run (locals, counter)).run memo).map
        (fun (((x, flags), state), memo') =>
          (((RawExpr.unop .not (.name x), flags), state), memo')) := by
  rcases fl with ⟨b, cn, r, i⟩
  cases k with
  | brk => cases b <;> rfl
  | cnt => cases cn <;> rfl
  | ret => cases r <;> rfl

/-- The conditioned singleton uses that same selected read as its left operand. -/
theorem notAny_singleton_condition [FreshNames] (k : Abrupt) (fl : LoopFlags)
    (c : RawExpr) (sc : ElabScope) (locals : ECtx) (counter : Nat) (memo : CallMemo) :
    ((((notAny [k] (some c)).run fl).run sc).run (locals, counter)).run memo =
      (((((LoopFlags.flag k).run fl).run sc).run (locals, counter)).run memo).map
        (fun (((x, flags), state), memo') =>
          (((RawExpr.binop .and (.unop .not (.name x)) c, flags), state), memo')) := by
  rcases fl with ⟨b, cn, r, i⟩
  cases k with
  | brk => cases b <;> rfl
  | cnt => cases cn <;> rfl
  | ret => cases r <;> rfl

/-- Both canonical strings and parsed aliases are disjoint above reservation. -/
theorem fresh_disjoint [FreshNames] (k : Abrupt) (names : List String)
    (start counter : Nat) (reserved : ValuesV2.nextIndex names start ≤ counter) :
    FreshNames.parse (FreshNames.name (base k) counter) = some (base k, counter) ∧
      FreshNames.name (base k) counter ∉ names ∧
      ∀ spelling ∈ names, FreshNames.parse spelling ≠ some (base k, counter) := by
  apply LoopFlags.atOrAbove_safe names start counter (base k) reserved
  cases k <;> simp [base]

/-- The do-loop first-iteration capture, including its string conversion and
    unchanged incoming loop flags, before any subsequent lowering effects. -/
theorem first_capture [FreshNames] (fl : LoopFlags) (sc : ElabScope) (locals : ECtx)
    (counter : Nat) (memo : CallMemo) :
    ((((show LowerM String from do
      pure (toString (← freshCapture "first"))).run fl).run sc).run
        (locals, counter)).run memo =
      .ok (((FreshNames.name "first" counter, fl), (locals, counter + 1)), memo) := rfl

/-- Reservation also protects the do-loop's first-iteration flag. -/
theorem first_disjoint [FreshNames] (names : List String) (start counter : Nat)
    (reserved : ValuesV2.nextIndex names start ≤ counter) :
    FreshNames.parse (FreshNames.name "first" counter) = some ("first", counter) ∧
      FreshNames.name "first" counter ∉ names ∧
      ∀ spelling ∈ names, FreshNames.parse spelling ≠ some ("first", counter) := by
  exact LoopFlags.atOrAbove_safe names start counter "first" reserved (by simp)

/-! Recursive site attribution: the actual `lowerStmt` jump sites, read through
the kernel's fixed-point equations (`LowerKernel.fixed`), call exactly
`LoopFlags.flag` with the incoming state. -/

/-- Inside a loop, `break;` lowers to `brk = true;` at the flag `LoopFlags.flag .brk`
    computes, with that same final state. -/
theorem brk_site [FreshNames] (rs : Option (List String)) (fl : LoopFlags)
    (inside : fl.inLoop = true) (sc : ElabScope) (locals : ECtx) (counter : Nat)
    (memo : CallMemo) :
    ((((lowerStmt rs .brk).run fl).run sc).run (locals, counter)).run memo =
      (((((LoopFlags.flag .brk).run fl).run sc).run (locals, counter)).run memo).map
        (fun (((x, flags), state), memo') =>
          ((((RawStmt.setBool x true, [Abrupt.brk]), flags), state), memo')) := by
  rw [LowerKernel.fixed.2.1]
  rcases fl with ⟨b, cn, r, i⟩
  cases inside
  cases b <;> rfl

/-- Inside a loop, `continue;` lowers to `cnt = true;` at the flag `LoopFlags.flag .cnt`
    computes, with that same final state. -/
theorem cnt_site [FreshNames] (rs : Option (List String)) (fl : LoopFlags)
    (inside : fl.inLoop = true) (sc : ElabScope) (locals : ECtx) (counter : Nat)
    (memo : CallMemo) :
    ((((lowerStmt rs .cont).run fl).run sc).run (locals, counter)).run memo =
      (((((LoopFlags.flag .cnt).run fl).run sc).run (locals, counter)).run memo).map
        (fun (((x, flags), state), memo') =>
          ((((RawStmt.setBool x true, [Abrupt.cnt]), flags), state), memo')) := by
  rw [LowerKernel.fixed.2.1]
  rcases fl with ⟨b, cn, r, i⟩
  cases inside
  cases cn <;> rfl

/-- Inside a loop of a function body, `return;` lowers to `ret = true;` at the flag
    `LoopFlags.flag .ret` computes, with that same final state. -/
theorem ret_site [FreshNames] (slots : List String) (fl : LoopFlags)
    (inside : fl.inLoop = true) (sc : ElabScope) (locals : ECtx) (counter : Nat)
    (memo : CallMemo) :
    ((((lowerStmt (some slots) (.ret none)).run fl).run sc).run (locals, counter)).run memo =
      (((((LoopFlags.flag .ret).run fl).run sc).run (locals, counter)).run memo).map
        (fun (((x, flags), state), memo') =>
          ((((RawStmt.block [RawStmt.setBool x true], [Abrupt.ret]), flags), state), memo')) := by
  rw [LowerKernel.fixed.2.1]
  rcases fl with ⟨b, cn, r, i⟩
  cases inside
  cases r <;> rfl

/-- A valued `return e;` in a loop first writes the return slots, then sets the
    same `LoopFlags.flag .ret` flag, from the unchanged incoming state. -/
theorem ret_value_site [FreshNames] (slots : List String) (e : RawExpr) (pre : List RawStmt)
    (lowered : lowerReturn slots e = .ok pre) (fl : LoopFlags)
    (inside : fl.inLoop = true) (sc : ElabScope) (locals : ECtx) (counter : Nat)
    (memo : CallMemo) :
    ((((lowerStmt (some slots) (.ret (some e))).run fl).run sc).run (locals, counter)).run memo =
      (((((LoopFlags.flag .ret).run fl).run sc).run (locals, counter)).run memo).map
        (fun (((x, flags), state), memo') =>
          ((((RawStmt.block (pre ++ [RawStmt.setBool x true]), [Abrupt.ret]), flags), state),
            memo')) := by
  rw [LowerKernel.fixed.2.1]
  rcases fl with ⟨b, cn, r, i⟩
  cases inside
  cases r <;> simp [LowerKernel.stmtStep, LowerKernel.stmtInside, lowered] <;> rfl

/-- Outside every loop no flag is allocated: `break;` is refused before any state change. -/
theorem brk_outside [FreshNames] (rs : Option (List String)) (fl : LoopFlags)
    (outside : fl.inLoop = false) (sc : ElabScope) (locals : ECtx) (counter : Nat)
    (memo : CallMemo) :
    ((((lowerStmt rs .brk).run fl).run sc).run (locals, counter)).run memo =
      .error "`break` outside a loop" := by
  rw [LowerKernel.fixed.2.1]
  rcases fl with ⟨b, cn, r, i⟩
  cases outside
  rfl

/-- Outside every loop no flag is allocated: `continue;` is refused before any state change. -/
theorem cnt_outside [FreshNames] (rs : Option (List String)) (fl : LoopFlags)
    (outside : fl.inLoop = false) (sc : ElabScope) (locals : ECtx) (counter : Nat)
    (memo : CallMemo) :
    ((((lowerStmt rs .cont).run fl).run sc).run (locals, counter)).run memo =
      .error "`continue` outside a loop" := by
  rw [LowerKernel.fixed.2.1]
  rcases fl with ⟨b, cn, r, i⟩
  cases outside
  rfl

/-- The flags a loop's body starts from: fresh `brk`/`cnt` for this loop, and the
    `ret` flag shared with the enclosing loop of the same nest (none at the outermost). -/
def entry (outer : LoopFlags) : LoopFlags :=
  { ret := if !outer.inLoop then none else outer.ret, inLoop := true }

/-- Nested loops: the actual loop kernel reads the outer flags, sets `entry outer`,
    and only then runs its body; everything after the body is some continuation `K`. -/
theorem loopFinish_entry [FreshNames] (spec : RawLoopSpec) (c : RawExpr) (init upd : List RawStmt)
    (isDo : Bool) (bodyCall : LowerM (List RawStmt × List Abrupt)) :
    ∃ K : LoopFlags → List RawStmt × List Abrupt → LowerM (RawStmt × List Abrupt),
      LowerKernel.loopFinish spec c init upd isDo bodyCall =
        (do let o ← get; set (entry o); let r ← bodyCall; K o r) := ⟨_, rfl⟩

/-- Consequence of `loopFinish_entry`: a body refusing from `entry outer` makes the
    loop refuse with the same error (the body's start state is exactly `entry outer`
    with the caller's elaborator state). -/
theorem loop_entry [FreshNames] (spec : RawLoopSpec) (c : RawExpr) (init upd : List RawStmt)
    (isDo : Bool) (bodyCall : LowerM (List RawStmt × List Abrupt)) (outer : LoopFlags)
    (sc : ElabScope) (locals : ECtx) (counter : Nat) (memo : CallMemo) (err : String)
    (refuses : (((bodyCall.run (entry outer)).run sc).run (locals, counter)).run memo = .error err) :
    ((((LowerKernel.loopFinish spec c init upd isDo bodyCall).run outer).run sc).run
      (locals, counter)).run memo = .error err := by
  obtain ⟨K, hK⟩ := loopFinish_entry spec c init upd isDo bodyCall
  rw [hK]
  simp only [StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, set,
    StateT.set, pure] at refuses ⊢
  simp only [ReaderT.run, ReaderT.bind, ReaderT.pure] at refuses ⊢
  simp only [pure_bind]
  simp only [bind, StateT.bind]
  simp only [refuses]
  rfl

/-- Running a bind whose first step succeeds continues from that step's state. -/
theorem run_bind_ok {α β : Type} (x : LowerM α) (f : α → LowerM β) (fl fl' : LoopFlags)
    (sc : ElabScope) (st st' : ECtx × Nat) (m m' : CallMemo) (a : α)
    (ok : (((x.run fl).run sc).run st).run m = .ok (((a, fl'), st'), m')) :
    ((((x >>= f).run fl).run sc).run st).run m = ((((f a).run fl').run sc).run st').run m' := by
  simp only [StateT.run, ReaderT.run, bind, StateT.bind, ReaderT.bind] at ok ⊢
  simp only [ok]
  rfl

/-- A successful actual bind necessarily has a successful prefix and continuation. -/
theorem run_bind_success_iff {α β : Type} (x : LowerM α) (f : α → LowerM β)
    (fl final : LoopFlags) (sc : ElabScope) (before after : ECtx × Nat)
    (memo memo' : CallMemo) (b : β) :
    ((((x >>= f).run fl).run sc).run before).run memo =
      .ok (((b, final), after), memo') ↔
    ∃ a mid st m, (((x.run fl).run sc).run before).run memo =
      .ok (((a, mid), st), m) ∧
      ((((f a).run mid).run sc).run st).run m = .ok (((b, final), after), memo') := by
  constructor
  · intro run
    cases hx : (((x.run fl).run sc).run before).run memo with
    | error why =>
      simp only [StateT.run, ReaderT.run, bind, StateT.bind, ReaderT.bind] at hx run
      simp only [hx, Except.bind] at run
      cases run
    | ok receipt =>
      rcases receipt with ⟨⟨⟨a, mid⟩, st⟩, m⟩
      refine ⟨a, mid, st, m, rfl, ?_⟩
      rw [run_bind_ok _ _ fl mid sc before st memo m a hx] at run
      exact run
  · rintro ⟨a, mid, st, m, hx, hf⟩
    rw [run_bind_ok _ _ fl mid sc before st memo m a hx]
    exact hf

/-- Loop exit, for a `while`/`for` body (no update list) that ends with no abrupt
    kind and no `brk`/`cnt` flag: the actual kernel emits the bare loop after `init`
    and restores the caller's flags, keeping only the nest's `ret` when nested. -/
theorem loop_exit_quiet [FreshNames] (spec : RawLoopSpec) (c : RawExpr) (init : List RawStmt)
    (bodyCall : LowerM (List RawStmt × List Abrupt)) (outer : LoopFlags)
    (sc : ElabScope) (locals : ECtx) (counter : Nat) (memo : CallMemo)
    (body : List RawStmt) (r : Option String) (i : Bool) (st : ECtx × Nat) (memo' : CallMemo)
    (runs : (((bodyCall.run (entry outer)).run sc).run (locals, counter)).run memo =
      .ok ((((body, []), { ret := r, inLoop := i }), st), memo')) :
    ((((LowerKernel.loopFinish spec c init [] false bodyCall).run outer).run sc).run
      (locals, counter)).run memo =
      .ok ((((if init.isEmpty then RawStmt.loop spec c body
          else RawStmt.block (init ++ [RawStmt.loop spec c body]), ([] : List Abrupt)),
        { outer with ret := if !outer.inLoop then outer.ret else r }), st), memo') := by
  unfold LowerKernel.loopFinish
  rw [run_bind_ok _ _ outer outer sc _ _ memo memo outer rfl,
    run_bind_ok _ _ outer (entry outer) sc _ _ memo memo PUnit.unit rfl,
    run_bind_ok _ _ _ _ sc _ _ memo _ _ runs]
  rcases spec with ⟨⟩
  cases hi : init.isEmpty <;> simp [hi] <;> rfl

/-- The loop spec the kernel emits when `heads` are the exit flags it reads. -/
def exitSpec (spec : RawLoopSpec) (heads : List String) (brk : Bool) : RawLoopSpec :=
  if spec.inv.isEmpty && spec.qinv.isEmpty then spec else
    { spec with inv := spec.inv ++ heads.map fun f => .binop .or (.name f) (.unop .not (.name f)),
                brk := spec.brk || brk }

/-- Loop exit, for a `while`/`for` body (no update list) whose only abrupt kind is
    `break`, with break flag `x` and no `cnt` flag: the kernel declares `x` false after
    `init`, guards the condition by `!x`, and restores the caller's flags, keeping
    only the nest's `ret` when nested. -/
theorem loop_exit_break [FreshNames] (spec : RawLoopSpec) (c : RawExpr) (init : List RawStmt)
    (bodyCall : LowerM (List RawStmt × List Abrupt)) (outer : LoopFlags)
    (sc : ElabScope) (locals : ECtx) (counter : Nat) (memo : CallMemo)
    (body : List RawStmt) (x : String) (r : Option String) (i : Bool) (st : ECtx × Nat)
    (memo' : CallMemo)
    (runs : (((bodyCall.run (entry outer)).run sc).run (locals, counter)).run memo =
      .ok ((((body, [Abrupt.brk]), { brk := some x, ret := r, inLoop := i }), st), memo')) :
    ((((LowerKernel.loopFinish spec c init [] false bodyCall).run outer).run sc).run
      (locals, counter)).run memo =
      .ok ((((RawStmt.block (init ++ [RawStmt.declBool x false,
          RawStmt.loop (exitSpec spec [x] true)
            (.binop .and (.unop .not (.name x)) c) body]), ([] : List Abrupt)),
        { outer with ret := if !outer.inLoop then outer.ret else r }), st), memo') := by
  unfold LowerKernel.loopFinish
  rw [run_bind_ok _ _ outer outer sc _ _ memo memo outer rfl,
    run_bind_ok _ _ outer (entry outer) sc _ _ memo memo PUnit.unit rfl,
    run_bind_ok _ _ _ _ sc _ _ memo _ _ runs]
  have guard := notAny_singleton_condition .brk { brk := some x, ret := r, inLoop := i } c sc
    st.1 st.2 memo'
  rw [flag_reuse .brk _ x sc st.1 st.2 memo' rfl] at guard
  rcases spec with ⟨⟩
  simp [exitSpec]
  simp only [guard]
  rfl

/-- Loop exit, for a `while`/`for` body (no update list) whose only abrupt kind is
    `continue`, with continue flag `y` and no `brk` flag: each iteration starts with
    `bool y = false;`, the condition is unguarded, and the caller's flags are restored,
    keeping only the nest's `ret` when nested. -/
theorem loop_exit_continue [FreshNames] (spec : RawLoopSpec) (c : RawExpr) (init : List RawStmt)
    (bodyCall : LowerM (List RawStmt × List Abrupt)) (outer : LoopFlags)
    (sc : ElabScope) (locals : ECtx) (counter : Nat) (memo : CallMemo)
    (body : List RawStmt) (y : String) (r : Option String) (i : Bool) (st : ECtx × Nat)
    (memo' : CallMemo)
    (runs : (((bodyCall.run (entry outer)).run sc).run (locals, counter)).run memo =
      .ok ((((body, [Abrupt.cnt]), { cnt := some y, ret := r, inLoop := i }), st), memo')) :
    ((((LowerKernel.loopFinish spec c init [] false bodyCall).run outer).run sc).run
      (locals, counter)).run memo =
      .ok ((((if init.isEmpty then
            RawStmt.loop (exitSpec spec [] false) c (RawStmt.declBool y false :: body)
          else RawStmt.block (init ++
            [RawStmt.loop (exitSpec spec [] false) c (RawStmt.declBool y false :: body)]),
          ([] : List Abrupt)),
        { outer with ret := if !outer.inLoop then outer.ret else r }), st), memo') := by
  unfold LowerKernel.loopFinish
  rw [run_bind_ok _ _ outer outer sc _ _ memo memo outer rfl,
    run_bind_ok _ _ outer (entry outer) sc _ _ memo memo PUnit.unit rfl,
    run_bind_ok _ _ _ _ sc _ _ memo _ _ runs]
  rcases spec with ⟨⟩
  cases hi : init.isEmpty <;> simp [hi, exitSpec] <;> rfl

/-- Loop exit, for an outermost `while`/`for` (no update list) whose body's only abrupt
    kind is `return`, with return flag `z` and no `brk`/`cnt` flag: `bool z = false;` after
    `init`, condition `!z && c`, then `if (z) return;`; the caller's flags come back whole. -/
theorem loop_exit_return_outermost [FreshNames] (spec : RawLoopSpec) (c : RawExpr)
    (init : List RawStmt) (bodyCall : LowerM (List RawStmt × List Abrupt)) (outer : LoopFlags)
    (outermost : outer.inLoop = false)
    (sc : ElabScope) (locals : ECtx) (counter : Nat) (memo : CallMemo)
    (body : List RawStmt) (z : String) (i : Bool) (st : ECtx × Nat) (memo' : CallMemo)
    (runs : (((bodyCall.run (entry outer)).run sc).run (locals, counter)).run memo =
      .ok ((((body, [Abrupt.ret]), { ret := some z, inLoop := i }), st), memo')) :
    ((((LowerKernel.loopFinish spec c init [] false bodyCall).run outer).run sc).run
      (locals, counter)).run memo =
      .ok ((((RawStmt.block (init ++ [RawStmt.declBool z false,
          RawStmt.loop (exitSpec spec [z] false)
            (.binop .and (.unop .not (.name z)) c) body,
          RawStmt.ite (.name z) [.ret none] []]), ([] : List Abrupt)),
        outer), st), memo') := by
  unfold LowerKernel.loopFinish
  rw [run_bind_ok _ _ outer outer sc _ _ memo memo outer rfl,
    run_bind_ok _ _ outer (entry outer) sc _ _ memo memo PUnit.unit rfl,
    run_bind_ok _ _ _ _ sc _ _ memo _ _ runs]
  have guard := notAny_singleton_condition .ret { ret := some z, inLoop := i } c sc
    st.1 st.2 memo'
  rw [flag_reuse .ret _ z sc st.1 st.2 memo' rfl] at guard
  rcases spec with ⟨⟩
  rcases outer with ⟨ob, oc, orr, oi⟩
  cases outermost
  simp [exitSpec]
  simp only [guard]
  rfl

/-- Loop exit, for a nested `while`/`for` (no update list) whose body's only abrupt
    kind is `return`, with return flag `z` and no `brk`/`cnt` flag: the condition is
    `!z && c`, no flag is declared here, `[ret]` propagates to the enclosing loop, and
    the caller's flags come back with the nest's `ret` flag set to `z`. -/
theorem loop_exit_return_nested [FreshNames] (spec : RawLoopSpec) (c : RawExpr)
    (init : List RawStmt) (bodyCall : LowerM (List RawStmt × List Abrupt)) (outer : LoopFlags)
    (nested : outer.inLoop = true)
    (sc : ElabScope) (locals : ECtx) (counter : Nat) (memo : CallMemo)
    (body : List RawStmt) (z : String) (i : Bool) (st : ECtx × Nat) (memo' : CallMemo)
    (runs : (((bodyCall.run (entry outer)).run sc).run (locals, counter)).run memo =
      .ok ((((body, [Abrupt.ret]), { ret := some z, inLoop := i }), st), memo')) :
    ((((LowerKernel.loopFinish spec c init [] false bodyCall).run outer).run sc).run
      (locals, counter)).run memo =
      .ok ((((if init.isEmpty then
            RawStmt.loop (exitSpec spec [z] false) (.binop .and (.unop .not (.name z)) c) body
          else RawStmt.block (init ++ [RawStmt.loop (exitSpec spec [z] false)
            (.binop .and (.unop .not (.name z)) c) body]), [Abrupt.ret]),
        { outer with ret := some z }), st), memo') := by
  unfold LowerKernel.loopFinish
  rw [run_bind_ok _ _ outer outer sc _ _ memo memo outer rfl,
    run_bind_ok _ _ outer (entry outer) sc _ _ memo memo PUnit.unit rfl,
    run_bind_ok _ _ _ _ sc _ _ memo _ _ runs]
  have guard := notAny_singleton_condition .ret { ret := some z, inLoop := i } c sc
    st.1 st.2 memo'
  rw [flag_reuse .ret _ z sc st.1 st.2 memo' rfl] at guard
  rcases spec with ⟨⟩
  rcases outer with ⟨ob, oc, orr, oi⟩
  cases nested
  cases hi : init.isEmpty <;> simp [hi, exitSpec] <;> simp only [guard] <;> rfl

/-- Loop exit, for a `for` loop with any update list whose body ends with no abrupt
    kind and no `brk`/`cnt` flag: the update runs unguarded after the body, and the
    caller's flags are restored, keeping only the nest's `ret` when nested. -/
theorem loop_exit_quiet_update [FreshNames] (spec : RawLoopSpec) (c : RawExpr)
    (init upd : List RawStmt) (bodyCall : LowerM (List RawStmt × List Abrupt)) (outer : LoopFlags)
    (sc : ElabScope) (locals : ECtx) (counter : Nat) (memo : CallMemo)
    (body : List RawStmt) (r : Option String) (i : Bool) (st : ECtx × Nat) (memo' : CallMemo)
    (runs : (((bodyCall.run (entry outer)).run sc).run (locals, counter)).run memo =
      .ok ((((body, []), { ret := r, inLoop := i }), st), memo')) :
    ((((LowerKernel.loopFinish spec c init upd false bodyCall).run outer).run sc).run
      (locals, counter)).run memo =
      .ok ((((if init.isEmpty then RawStmt.loop spec c (body ++ upd)
          else RawStmt.block (init ++ [RawStmt.loop spec c (body ++ upd)]), ([] : List Abrupt)),
        { outer with ret := if !outer.inLoop then outer.ret else r }), st), memo') := by
  unfold LowerKernel.loopFinish
  rw [run_bind_ok _ _ outer outer sc _ _ memo memo outer rfl,
    run_bind_ok _ _ outer (entry outer) sc _ _ memo memo PUnit.unit rfl,
    run_bind_ok _ _ _ _ sc _ _ memo _ _ runs]
  rcases spec with ⟨⟩
  cases hu : upd.isEmpty
  · cases hi : init.isEmpty <;> simp [hi] <;> rfl
  · rw [List.isEmpty_iff.mp hu]
    cases hi : init.isEmpty <;> simp [hi] <;> rfl

/-- Loop exit, for a `do … while (c)` whose body ends with no abrupt kind and no
    `brk`/`cnt` flag: the first-iteration flag `first<n>` is captured after the body at
    the body's final counter `n`, declared true, cleared in each iteration and or-ed into
    the condition; the caller's flags are restored, keeping only the nest's `ret`. -/
theorem loop_exit_do_quiet [FreshNames] (spec : RawLoopSpec) (c : RawExpr)
    (init : List RawStmt) (bodyCall : LowerM (List RawStmt × List Abrupt)) (outer : LoopFlags)
    (sc : ElabScope) (locals : ECtx) (counter : Nat) (memo : CallMemo)
    (body : List RawStmt) (r : Option String) (i : Bool) (locals' : ECtx) (n : Nat)
    (memo' : CallMemo)
    (runs : (((bodyCall.run (entry outer)).run sc).run (locals, counter)).run memo =
      .ok ((((body, []), { ret := r, inLoop := i }), (locals', n)), memo')) :
    ((((LowerKernel.loopFinish spec c init [] true bodyCall).run outer).run sc).run
      (locals, counter)).run memo =
      .ok ((((RawStmt.block (init ++ [RawStmt.declBool (FreshNames.name "first" n) true,
          RawStmt.loop (exitSpec spec [FreshNames.name "first" n] false)
            (.binop .or (.name (FreshNames.name "first" n)) c)
            (RawStmt.setBool (FreshNames.name "first" n) false :: body)]), ([] : List Abrupt)),
        { outer with ret := if !outer.inLoop then outer.ret else r }), (locals', n + 1)), memo') := by
  unfold LowerKernel.loopFinish
  rw [run_bind_ok _ _ outer outer sc _ _ memo memo outer rfl,
    run_bind_ok _ _ outer (entry outer) sc _ _ memo memo PUnit.unit rfl,
    run_bind_ok _ _ _ _ sc _ _ memo _ _ runs]
  rcases spec with ⟨⟩
  simp [exitSpec]
  rfl

/-- Independent one-visit selection: reuse the supplied spelling or install a fresh one. -/
def selectStep [FreshNames] (k : Abrupt) (fl : LoopFlags) (counter : Nat) :
    String × LoopFlags × Nat :=
  match selected k fl with
  | some x => (x, fl, counter)
  | none => let x := FreshNames.name (base k) counter
            (x, install k fl x, counter + 1)

/-- Left-to-right allocation, passing each visit's flags to the next visit. -/
def orderedNames [FreshNames] : List Abrupt → LoopFlags → Nat → List String × LoopFlags × Nat
  | [], fl, counter => ([], fl, counter)
  | k :: ks, fl, counter =>
    let (x, next, n) := selectStep k fl counter
    let (xs, final, m) := orderedNames ks next n
    (x :: xs, final, m)

/-- The independent visit is exactly the production flag computation. -/
theorem flag_selectStep [FreshNames] (k : Abrupt) (fl : LoopFlags) (sc : ElabScope)
    (locals : ECtx) (counter : Nat) (memo : CallMemo) :
    ((((LoopFlags.flag k).run fl).run sc).run (locals, counter)).run memo =
      let (x, final, n) := selectStep k fl counter
      .ok (((x, final), (locals, n)), memo) := by
  rw [flag_run]
  unfold selectStep
  cases selected k fl <;> rfl

/-- Ordered guards for every list, including mixed misses, reuses and duplicate visits. -/
theorem guards_ordered [FreshNames] (ks : List Abrupt) (fl : LoopFlags)
    (sc : ElabScope) (locals : ECtx) (counter : Nat) (memo : CallMemo) :
    ((((ks.mapM fun k => do pure (RawExpr.unop .not (.name (← LoopFlags.flag k)))).run fl).run
      sc).run (locals, counter)).run memo =
      let (xs, final, n) := orderedNames ks fl counter
      .ok (((xs.map fun x => RawExpr.unop .not (.name x), final), (locals, n)), memo) := by
  induction ks generalizing fl counter with
  | nil => rfl
  | cons k ks ih =>
    rcases step : selectStep k fl counter with ⟨x, next, n⟩
    rcases tail : orderedNames ks next n with ⟨xs, final, m⟩
    have flag := flag_selectStep k fl sc locals counter memo
    simp only [step] at flag
    have head :
        ((((do pure (RawExpr.unop .not (.name (← LoopFlags.flag k))) : LowerM RawExpr).run
          fl).run sc).run (locals, counter)).run memo =
          .ok (((RawExpr.unop .not (.name x), next), (locals, n)), memo) := by
      rw [run_bind_ok _ _ fl next sc _ _ memo memo x flag]
      rfl
    rw [List.mapM_cons, run_bind_ok _ _ fl next sc _ _ memo memo _ head]
    have rest := ih next n
    simp only [tail] at rest
    rw [run_bind_ok _ _ next final sc _ _ memo memo _ rest]
    simp only [orderedNames, step, tail, List.map_cons]
    rfl

/-- Actual conditioned notAny, with the exact ordered guards and complete final state. -/
theorem notAny_ordered_condition [FreshNames] (ks : List Abrupt) (fl : LoopFlags)
    (c : RawExpr) (sc : ElabScope) (locals : ECtx) (counter : Nat) (memo : CallMemo) :
    ((((notAny ks (some c)).run fl).run sc).run (locals, counter)).run memo =
      let (xs, final, n) := orderedNames ks fl counter
      .ok (((RawExpr.andAll (xs.map fun x => RawExpr.unop .not (.name x)) c, final),
        (locals, n)), memo) := by
  rcases result : orderedNames ks fl counter with ⟨xs, final, n⟩
  have guards := guards_ordered ks fl sc locals counter memo
  simp only [result] at guards ⊢
  unfold notAny
  rw [run_bind_ok _ _ fl final sc _ _ memo memo _ guards]
  rfl

/-- Actual bare notAny: the last guard is innermost and the empty list is true. -/
theorem notAny_ordered_bare [FreshNames] (ks : List Abrupt) (fl : LoopFlags)
    (sc : ElabScope) (locals : ECtx) (counter : Nat) (memo : CallMemo) :
    ((((notAny ks).run fl).run sc).run (locals, counter)).run memo =
      let (xs, final, n) := orderedNames ks fl counter
      .ok (((match (xs.map fun x => RawExpr.unop .not (.name x)).reverse with
        | g :: rest => RawExpr.andAll rest.reverse g
        | [] => RawExpr.bool true, final), (locals, n)), memo) := by
  rcases result : orderedNames ks fl counter with ⟨xs, final, n⟩
  have guards := guards_ordered ks fl sc locals counter memo
  simp only [result] at guards ⊢
  unfold notAny
  rw [run_bind_ok _ _ fl final sc _ _ memo memo _ guards]
  cases (xs.map fun x => RawExpr.unop .not (.name x)).reverse <;> rfl

/-- Installing a safe spelling preserves any predicate on all selected spellings. -/
theorem install_invariant (P : String → Prop) (k : Abrupt) (fl : LoopFlags) (x : String)
    (held : ∀ j y, selected j fl = some y → P y) (fresh : P x) :
    ∀ j y, selected j (install k fl x) = some y → P y := by
  intro j y h
  cases k <;> cases j
  · exact (Option.some.inj h) ▸ fresh
  · exact held .cnt y h
  · exact held .ret y h
  · exact held .brk y h
  · exact (Option.some.inj h) ▸ fresh
  · exact held .ret y h
  · exact held .brk y h
  · exact held .cnt y h
  · exact (Option.some.inj h) ▸ fresh

/-- A visit preserves selected-name predicates and never moves the counter backward. -/
theorem selectStep_invariant [FreshNames] (P : String → Prop) (k : Abrupt)
    (fl : LoopFlags) (counter : Nat)
    (held : ∀ j y, selected j fl = some y → P y)
    (fresh : P (FreshNames.name (base k) counter)) :
    let (x, next, n) := selectStep k fl counter
    counter ≤ n ∧ P x ∧ ∀ j y, selected j next = some y → P y := by
  unfold selectStep
  cases choice : selected k fl with
  | some x => exact ⟨Nat.le_refl _, held k x choice, held⟩
  | none => exact ⟨Nat.le_succ _, fresh, install_invariant P k fl _ held fresh⟩

/-- The ordered recursion preserves predicates on both emitted and held spellings.
Freshness obligations are needed only at counters at or above the incoming one. -/
theorem orderedNames_invariant [FreshNames] (ks : List Abrupt) (fl : LoopFlags)
    (counter : Nat) (P : String → Prop)
    (held : ∀ k x, selected k fl = some x → P x)
    (fresh : ∀ k n, counter ≤ n → P (FreshNames.name (base k) n)) :
    let (xs, final, n) := orderedNames ks fl counter
    counter ≤ n ∧ (∀ x ∈ xs, P x) ∧ ∀ k x, selected k final = some x → P x := by
  induction ks generalizing fl counter with
  | nil => exact ⟨Nat.le_refl _, (fun _ member => nomatch member), held⟩
  | cons k ks ih =>
    rcases step : selectStep k fl counter with ⟨x, next, n⟩
    rcases tail : orderedNames ks next n with ⟨xs, final, m⟩
    have one := selectStep_invariant P k fl counter held (fresh k counter (Nat.le_refl _))
    simp only [step] at one
    have rest := ih next n one.2.2 (fun j i bound => fresh j i (Nat.le_trans one.1 bound))
    simp only [tail] at rest
    simp only [orderedNames, step, tail]
    refine ⟨Nat.le_trans one.1 rest.1, ?_, rest.2.2⟩
    intro y member
    rcases List.mem_cons.mp member with rfl | member
    · exact one.2.1
    · exact rest.2.1 _ member

/-- Every prefix of an ordered guard run retains the incoming counter floor. -/
theorem orderedNames_counter [FreshNames] (ks : List Abrupt) (fl : LoopFlags) (counter : Nat) :
    counter ≤ (orderedNames ks fl counter).2.2 := by
  have invariant := orderedNames_invariant ks fl counter (fun _ => True)
    (fun _ _ _ => True.intro) (fun _ _ _ => True.intro)
  rcases result : orderedNames ks fl counter with ⟨xs, final, n⟩
  simp only [result] at invariant ⊢
  exact invariant.1

/-- Held spellings retain their incoming provenance, without a canonicality or
safety premise. Newly allocated spellings exclude protected strings and parsed aliases. -/
def ReservedOrigin [FreshNames] (initial : LoopFlags) (lower : Nat)
    (protectedNames : List String) (x : String) : Prop :=
  (∃ k, selected k initial = some x) ∨
    ∃ k n, lower ≤ n ∧ x = FreshNames.name (base k) n ∧
      FreshNames.parse x = some (base k, n) ∧ x ∉ protectedNames ∧
      ∀ spelling ∈ protectedNames, FreshNames.parse spelling ≠ some (base k, n)

/-- Reservation propagates throughout the ordered recursion, including duplicates.
A reused incoming spelling is identified as held, rather than asserted to be fresh. -/
theorem orderedNames_reserved [FreshNames] (ks : List Abrupt) (fl : LoopFlags)
    (names : List String) (start counter : Nat)
    (reserved : ValuesV2.nextIndex names start ≤ counter) :
    let (xs, final, n) := orderedNames ks fl counter
    ValuesV2.nextIndex names start ≤ n ∧
      (∀ x ∈ xs, ReservedOrigin fl counter names x) ∧
      ∀ k x, selected k final = some x → ReservedOrigin fl counter names x := by
  have invariant := orderedNames_invariant ks fl counter (ReservedOrigin fl counter names)
    (fun k x held => Or.inl ⟨k, held⟩)
    (fun k n bound => Or.inr ⟨k, n, bound, rfl,
      fresh_disjoint k names start n (Nat.le_trans reserved bound)⟩)
  rcases result : orderedNames ks fl counter with ⟨xs, final, n⟩
  simp only [result] at invariant ⊢
  exact ⟨Nat.le_trans reserved invariant.1, invariant.2⟩

/-- An actual fresh flag visit after any actual guard prefix is above reservation.
The equation retains all flags, locals and memo, not only the allocated spelling. -/
theorem guard_prefix_fresh [FreshNames] (ks : List Abrupt) (k : Abrupt) (fl : LoopFlags)
    (sc : ElabScope) (locals : ECtx) (counter : Nat) (memo : CallMemo)
    (names : List String) (start : Nat)
    (reserved : ValuesV2.nextIndex names start ≤ counter) :
    let (_, next, n) := orderedNames ks fl counter
    selected k next = none →
      ((((do let _ ← ks.mapM fun j => do pure (RawExpr.unop .not (.name (← LoopFlags.flag j)))
             LoopFlags.flag k : LowerM String).run fl).run sc).run (locals, counter)).run memo =
        .ok (((FreshNames.name (base k) n, install k next (FreshNames.name (base k) n)),
          (locals, n + 1)), memo) ∧
      FreshNames.parse (FreshNames.name (base k) n) = some (base k, n) ∧
      FreshNames.name (base k) n ∉ names ∧
      ∀ spelling ∈ names, FreshNames.parse spelling ≠ some (base k, n) := by
  rcases result : orderedNames ks fl counter with ⟨xs, next, n⟩
  intro miss
  have floor := orderedNames_counter ks fl counter
  simp only [result] at floor
  have guardRun := guards_ordered ks fl sc locals counter memo
  simp only [result] at guardRun
  constructor
  · rw [run_bind_ok _ _ fl next sc _ _ memo memo _ guardRun]
    exact flag_fresh k next sc locals n memo miss
  · exact fresh_disjoint k names start n (Nat.le_trans reserved floor)

/-- Actual production body lowering retains the reservation floor before an
ordered guard traversal. This attributes the body-to-guard boundary, without
assuming that an arbitrary `LowerM` computation preserves the counter. -/
theorem production_guards_reserved [FreshNames] (rs : Option (List String))
    (input body : List RawStmt) (ab ks : List Abrupt) (fl bodyfl : LoopFlags)
    (sc : ElabScope) (locals : ECtx) (counter : Nat) (memo : CallMemo)
    (st : ECtx × Nat) (memo' : CallMemo) (names : List String) (start : Nat)
    (reserved : ValuesV2.nextIndex names start ≤ counter)
    (runs : ((((lowerList rs input).run fl).run sc).run (locals, counter)).run memo =
      .ok ((((body, ab), bodyfl), st), memo')) :
    let (xs, final, n) := orderedNames ks bodyfl st.2
    ((((do let _ ← lowerList rs input
           ks.mapM fun k => do pure (RawExpr.unop .not (.name (← LoopFlags.flag k))) :
         LowerM (List RawExpr)).run fl).run sc).run (locals, counter)).run memo =
      .ok (((xs.map (fun x => RawExpr.unop .not (.name x)), final), (locals, n)), memo) ∧
    ValuesV2.nextIndex names start ≤ n ∧
    (∀ x ∈ xs, ReservedOrigin bodyfl st.2 names x) ∧
    (∀ k x, selected k final = some x → ReservedOrigin bodyfl st.2 names x) := by
  obtain ⟨sameLocals, grows, sameMemo⟩ :=
    LoopCounter.lowerList_preserves_flags rs input body ab fl bodyfl sc
      (locals, counter) st memo memo' runs
  have floor := Nat.le_trans reserved grows
  rcases result : orderedNames ks bodyfl st.2 with ⟨xs, final, n⟩
  constructor
  · rw [run_bind_ok _ _ fl bodyfl sc _ _ memo memo' _ runs]
    have guards := guards_ordered ks bodyfl sc st.1 st.2 memo'
    simp only [result, sameLocals, sameMemo] at guards ⊢
    cases st with
    | mk l n =>
      change l = locals at sameLocals
      subst l
      exact guards
  · have provenance := orderedNames_reserved ks bodyfl names start st.2 floor
    simpa only [result] using provenance

/-- Actual recursive list-guard execution after successful head and tail calls.
The reserved floor is derived through both production prefixes, not assumed at
the guard. Origins are relative to the tail's final flags/counter. -/
theorem list_guard_reserved [FreshNames] (rs : Option (List String))
    (s head : RawStmt) (ss tail : List RawStmt) (ab ab' : List Abrupt)
    (fl mid next : LoopFlags) (sc : ElabScope) (before st1 st2 : ECtx × Nat)
    (memo m1 m2 : CallMemo) (names : List String) (start : Nat)
    (reserved : ValuesV2.nextIndex names start ≤ before.2)
    (headRun : ((((lowerStmt rs s).run fl).run sc).run before).run memo =
      .ok ((((head, ab), mid), st1), m1))
    (tailRun : ((((lowerList rs ss).run mid).run sc).run st1).run m1 =
      .ok ((((tail, ab'), next), st2), m2))
    (abrupt : ab.isEmpty = false) (notJump : s.isJump = false)
    (nonempty : tail.isEmpty = false) :
    let (xs, final, n) := orderedNames ab next st2.2
    let g := match (xs.map fun x => RawExpr.unop .not (.name x)).reverse with
      | g :: rest => RawExpr.andAll rest.reverse g
      | [] => RawExpr.bool true
    ((((lowerList rs (s :: ss)).run fl).run sc).run before).run memo =
      .ok (((([head, RawStmt.ite g tail []], Abrupt.union ab ab'), final),
        (st2.1, n)), m2) ∧
    st2.1 = before.1 ∧ m2 = memo ∧ ValuesV2.nextIndex names start ≤ n ∧
      (∀ x ∈ xs, ReservedOrigin next st2.2 names x) ∧
      (∀ k x, selected k final = some x → ReservedOrigin next st2.2 names x) := by
  obtain ⟨ctx1, grow1, cache1⟩ := LoopCounter.lowerStmt_preserves_flags rs s head ab
    fl mid sc before st1 memo m1 headRun
  obtain ⟨ctx2, grow2, cache2⟩ := LoopCounter.lowerList_preserves_flags rs ss tail ab'
    mid next sc st1 st2 m1 m2 tailRun
  have floor := Nat.le_trans reserved (Nat.le_trans grow1 grow2)
  rcases result : orderedNames ab next st2.2 with ⟨xs, final, n⟩
  have guard := notAny_ordered_bare ab next sc st2.1 st2.2 m2
  simp only [result] at guard
  constructor
  · rw [LowerKernel.fixed.1]
    simp only [LowerKernel.listStep]
    rw [run_bind_ok _ _ fl mid sc before st1 memo m1 _ headRun]
    simp only [abrupt, notJump, Bool.false_eq_true, ↓reduceIte]
    rw [run_bind_ok _ _ mid next sc st1 st2 m1 m2 _ tailRun]
    simp only [nonempty, Bool.false_eq_true, ↓reduceIte]
    rw [run_bind_ok _ _ next final sc _ _ m2 m2 _ guard]
    rfl
  · refine ⟨ctx2.trans ctx1, cache2.trans cache1, ?_⟩
    have provenance := orderedNames_reserved ab next names start st2.2 floor
    simpa only [result] using provenance

/-- Actual sequential branch calls retain the reserved floor at both boundaries. -/
theorem ite_reserved [FreshNames] (rs : Option (List String)) (c : RawExpr)
    (t e t' e' : List RawStmt) (a b : List Abrupt)
    (fl mid final : LoopFlags) (sc : ElabScope)
    (before st1 st2 : ECtx × Nat) (memo m1 m2 : CallMemo)
    (names : List String) (start : Nat)
    (reserved : ValuesV2.nextIndex names start ≤ before.2)
    (thenRun : ((((lowerList rs t).run fl).run sc).run before).run memo =
      .ok ((((t', a), mid), st1), m1))
    (elseRun : ((((lowerList rs e).run mid).run sc).run st1).run m1 =
      .ok ((((e', b), final), st2), m2)) :
    ((((lowerStmt rs (.ite c t e)).run fl).run sc).run before).run memo =
      .ok ((((RawStmt.ite c t' e', if fl.inLoop then Abrupt.union a b else []), final), st2), m2) ∧
    st1.1 = before.1 ∧ st2.1 = before.1 ∧ m1 = memo ∧ m2 = memo ∧
    ValuesV2.nextIndex names start ≤ st1.2 ∧
    ValuesV2.nextIndex names start ≤ st2.2 := by
  obtain ⟨ctx1, grow1, cache1⟩ := LoopCounter.lowerList_preserves_flags rs t t' a
    fl mid sc before st1 memo m1 thenRun
  obtain ⟨ctx2, grow2, cache2⟩ := LoopCounter.lowerList_preserves_flags rs e e' b
    mid final sc st1 st2 m1 m2 elseRun
  have site : ((((lowerStmt rs (.ite c t e)).run fl).run sc).run before).run memo =
      ((((do let (x, ax) ← lowerList rs t
             let (y, ay) ← lowerList rs e
             pure (RawStmt.ite c x y, if fl.inLoop then Abrupt.union ax ay else []) : LowerM _).run fl).run sc).run before).run memo := by
    rw [LowerKernel.fixed.2.1]
    rcases fl with ⟨brk, cnt, ret, inLoop⟩
    cases inLoop <;> simp only [LowerKernel.stmtStep, LowerKernel.stmtOutside,
      LowerKernel.stmtInside, bind_assoc, pure_bind] <;> rfl
  constructor
  · rw [site, run_bind_ok _ _ fl mid sc before st1 memo m1 _ thenRun]
    rw [run_bind_ok _ _ mid final sc st1 st2 m1 m2 _ elseRun]
    rfl
  · exact ⟨ctx1, ctx2.trans ctx1, cache1, cache2.trans cache1,
      Nat.le_trans reserved grow1, Nat.le_trans reserved (Nat.le_trans grow1 grow2)⟩

/-- Actual successful ite lowering is equivalent to its two sequential child receipts. -/
theorem ite_run_success_iff [FreshNames] (rs : Option (List String)) (c : RawExpr)
    (t e : List RawStmt) (out : RawStmt) (ab : List Abrupt)
    (fl final : LoopFlags) (sc : ElabScope) (before after : ECtx × Nat)
    (memo memo' : CallMemo) :
    ((((lowerStmt rs (.ite c t e)).run fl).run sc).run before).run memo =
      .ok ((((out, ab), final), after), memo') ↔
    ∃ t' e' a b mid st m,
      ((((lowerList rs t).run fl).run sc).run before).run memo =
        .ok ((((t', a), mid), st), m) ∧
      ((((lowerList rs e).run mid).run sc).run st).run m =
        .ok ((((e', b), final), after), memo') ∧
      out = RawStmt.ite c t' e' ∧ ab = if fl.inLoop then Abrupt.union a b else [] := by
  have site : ((((lowerStmt rs (.ite c t e)).run fl).run sc).run before).run memo =
      ((((do let (x, ax) ← lowerList rs t
             let (y, ay) ← lowerList rs e
             pure (RawStmt.ite c x y, if fl.inLoop then Abrupt.union ax ay else []) :
               LowerM _).run fl).run sc).run before).run memo := by
    rw [LowerKernel.fixed.2.1]
    rcases fl with ⟨brk, cnt, ret, inLoop⟩
    cases inLoop <;> simp only [LowerKernel.stmtStep, LowerKernel.stmtOutside,
      LowerKernel.stmtInside, bind_assoc, pure_bind] <;> rfl
  constructor
  · intro run
    rw [site] at run
    obtain ⟨⟨t', a⟩, mid, st, m, ht, rest⟩ :=
      (run_bind_success_iff _ _ fl final sc before after memo memo' (out, ab)).mp run
    obtain ⟨⟨e', b⟩, g2, s2, m2, he, finish⟩ :=
      (run_bind_success_iff _ _ mid final sc st after m memo' (out, ab)).mp rest
    change Except.ok ((((RawStmt.ite c t' e',
      if fl.inLoop then Abrupt.union a b else []), g2), s2), m2) =
      Except.ok ((((out, ab), final), after), memo') at finish
    simp only [Except.ok.injEq, Prod.mk.injEq] at finish
    rcases finish with ⟨⟨⟨⟨hOut, hAb⟩, hFlags⟩, hState⟩, hMemo⟩
    subst g2 s2 m2
    exact ⟨t', e', a, b, mid, st, m, ht, he, hOut.symm, hAb.symm⟩
  · rintro ⟨t', e', a, b, mid, st, m, ht, he, rfl, rfl⟩
    rw [site, run_bind_ok _ _ fl mid sc before st memo m _ ht]
    rw [run_bind_ok _ _ mid final sc st after m memo' _ he]
    rfl

/-- A successful production ite exposes both actual reserved branch boundaries. -/
theorem ite_success_reserved [FreshNames] (rs : Option (List String)) (c : RawExpr)
    (t e : List RawStmt) (out : RawStmt) (ab : List Abrupt)
    (fl final : LoopFlags) (sc : ElabScope) (before after : ECtx × Nat)
    (memo memo' : CallMemo) (names : List String) (start : Nat)
    (reserved : ValuesV2.nextIndex names start ≤ before.2)
    (run : ((((lowerStmt rs (.ite c t e)).run fl).run sc).run before).run memo =
      .ok ((((out, ab), final), after), memo')) :
    ∃ t' e' a b mid st m,
      ((((lowerList rs t).run fl).run sc).run before).run memo =
        .ok ((((t', a), mid), st), m) ∧
      ((((lowerList rs e).run mid).run sc).run st).run m =
        .ok ((((e', b), final), after), memo') ∧
      out = RawStmt.ite c t' e' ∧ ab = (if fl.inLoop then Abrupt.union a b else []) ∧
      st.1 = before.1 ∧ after.1 = before.1 ∧ m = memo ∧ memo' = memo ∧
      before.2 ≤ st.2 ∧ st.2 ≤ after.2 ∧
      ValuesV2.nextIndex names start ≤ st.2 ∧
      ValuesV2.nextIndex names start ≤ after.2 := by
  obtain ⟨t', e', a, b, mid, st, m, ht, he, ho, ha⟩ :=
    (ite_run_success_iff rs c t e out ab fl final sc before after memo memo').mp run
  obtain ⟨ctx1, grow1, cache1⟩ := LoopCounter.lowerList_preserves_flags rs t t' a
    fl mid sc before st memo m ht
  obtain ⟨ctx2, grow2, cache2⟩ := LoopCounter.lowerList_preserves_flags rs e e' b
    mid final sc st after m memo' he
  exact ⟨t', e', a, b, mid, st, m, ht, he, ho, ha, ctx1, ctx2.trans ctx1,
    cache1, cache2.trans cache1, grow1, grow2, Nat.le_trans reserved grow1,
    Nat.le_trans reserved (Nat.le_trans grow1 grow2)⟩

/-- A successful nonempty list exposes its actual head and every called tail prefix. -/
theorem list_success_prefixes_reserved [FreshNames] (rs : Option (List String))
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
      after.1 = before.1 ∧ memo' = memo ∧
      ((ah.isEmpty = true ∨ s.isJump = false) →
        ∃ tail tailKinds next st2 m2,
          ((((lowerList rs ss).run mid).run sc).run st).run m =
            .ok ((((tail, tailKinds), next), st2), m2) ∧
          st2.1 = before.1 ∧ m2 = memo ∧ st.2 ≤ st2.2 ∧
          ValuesV2.nextIndex names start ≤ st2.2) := by
  obtain ⟨ctxRoot, growRoot, cacheRoot⟩ := LoopCounter.lowerList_preserves_flags
    rs (s :: ss) out ab fl final sc before after memo memo' run
  rw [LowerKernel.fixed.1] at run
  simp only [LowerKernel.listStep] at run
  obtain ⟨⟨head, ah⟩, mid, st, m, headRun, rest⟩ :=
    (run_bind_success_iff _ _ fl final sc before after memo memo' (out, ab)).mp run
  obtain ⟨ctx1, grow1, cache1⟩ := LoopCounter.lowerStmt_preserves_flags
    rs s head ah fl mid sc before st memo m headRun
  have floor1 := Nat.le_trans reserved grow1
  refine ⟨head, ah, mid, st, m, headRun, ctx1, cache1, grow1, floor1,
    ctxRoot, cacheRoot, ?_⟩
  intro called
  have tail_bound (k : (List RawStmt × List Abrupt) → LowerM (List RawStmt × List Abrupt))
      (success : ((((lowerList rs ss >>= k).run mid).run sc).run st).run m =
        .ok ((((out, ab), final), after), memo')) :
      ∃ tail tailKinds next st2 m2,
        ((((lowerList rs ss).run mid).run sc).run st).run m =
          .ok ((((tail, tailKinds), next), st2), m2) ∧
        st2.1 = before.1 ∧ m2 = memo ∧ st.2 ≤ st2.2 ∧
        ValuesV2.nextIndex names start ≤ st2.2 := by
    obtain ⟨⟨tail, tailKinds⟩, next, st2, m2, tailRun, finish⟩ :=
      (run_bind_success_iff _ _ mid final sc st after m memo' (out, ab)).mp success
    obtain ⟨ctx2, grow2, cache2⟩ := LoopCounter.lowerList_preserves_flags
      rs ss tail tailKinds mid next sc st st2 m m2 tailRun
    exact ⟨tail, tailKinds, next, st2, m2, tailRun, ctx2.trans ctx1, cache2.trans cache1,
      grow2, Nat.le_trans floor1 grow2⟩
  cases quiet : ah.isEmpty with
  | true =>
    apply tail_bound (fun (tail, other) => pure (head :: tail, other))
    simpa only [quiet, ↓reduceIte] using rest
  | false =>
    have notJump : s.isJump = false := by
      rcases called with h | h
      · rw [quiet] at h; cases h
      · exact h
    apply tail_bound (fun (tail, other) => do
      if tail.isEmpty then pure ([head], ah)
      else pure ([head, RawStmt.ite (← notAny ah) tail []], Abrupt.union ah other))
    simpa only [quiet, notJump, Bool.false_eq_true, ↓reduceIte] using rest

/-- Actual loop success exposes its rewrite call or its body at the exact entry flags. -/
theorem loop_success_prefixes_reserved [FreshNames] (rs : Option (List String)) (s : RawStmt)
    (out : RawStmt) (ab : List Abrupt) (outer final : LoopFlags) (sc : ElabScope)
    (before after : ECtx × Nat) (memo memo' : CallMemo) (names : List String) (start : Nat)
    (reserved : ValuesV2.nextIndex names start ≤ before.2)
    (run : ((((lowerLoop rs s).run outer).run sc).run before).run memo =
      .ok ((((out, ab), final), after), memo')) :
    if LowerKernel.loopGuard s then
      ((((lowerLoop rs (LowerKernel.loopRewrite s)).run outer).run sc).run before).run memo =
        .ok ((((out, ab), final), after), memo')
    else ∃ body kinds flags st m,
      ((((lowerList rs (LowerKernel.loopBody s)).run (entry outer)).run sc).run before).run memo =
        .ok ((((body, kinds), flags), st), m) ∧
      st.1 = before.1 ∧ m = memo ∧ before.2 ≤ st.2 ∧
      ValuesV2.nextIndex names start ≤ st.2 := by
  cases mode : LowerKernel.loopGuard s with
  | true =>
    simp only [mode, ↓reduceIte]
    rwa [LowerKernel.fixed.2.2, Coverage.loopStep_rewrite _ _ rs s mode] at run
  | false =>
    simp only [mode, Bool.false_eq_true, ↓reduceIte]
    rw [LowerKernel.fixed.2.2, Coverage.loopStep_finish _ _ rs s mode] at run
    rcases parts : LowerKernel.loopParts s with ⟨spec, c, init, upd, source, isDo⟩
    simp only [parts, LowerKernel.loopBody] at run
    obtain ⟨K, hK⟩ := loopFinish_entry spec c init upd isDo (lowerList rs source)
    rw [hK] at run
    change ((((lowerList rs source >>= K outer).run (entry outer)).run sc).run before).run memo =
      .ok ((((out, ab), final), after), memo') at run
    obtain ⟨⟨body, kinds⟩, flags, st, m, bodyRun, finish⟩ :=
      (run_bind_success_iff _ _ (entry outer) final sc before after memo memo' (out, ab)).mp run
    obtain ⟨ctx, grow, cache⟩ := LoopCounter.lowerList_preserves_flags
      rs source body kinds (entry outer) flags sc before st memo m bodyRun
    refine ⟨body, kinds, flags, st, m, ?_, ctx, cache, grow, Nat.le_trans reserved grow⟩
    simpa only [LowerKernel.loopBody, parts] using bodyRun

/-- The guards of a list of kinds whose flags are all held: each read is a reuse, so
    the state is unchanged and the guards are read in order. -/
theorem guards_reuse [FreshNames] (ks : List Abrupt) (fl : LoopFlags) (nm : Abrupt → String)
    (held : ∀ k ∈ ks, selected k fl = some (nm k))
    (sc : ElabScope) (locals : ECtx) (counter : Nat) (memo : CallMemo) :
    ((((ks.mapM fun k => do pure (RawExpr.unop .not (.name (← LoopFlags.flag k)))).run fl).run
      sc).run (locals, counter)).run memo =
      .ok (((ks.map fun k => RawExpr.unop .not (.name (nm k)), fl), (locals, counter)), memo) := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [List.mapM_cons]
    rw [run_bind_ok _ _ fl fl sc _ _ memo memo (RawExpr.unop .not (.name (nm k)))]
    · rw [run_bind_ok _ _ fl fl sc _ _ memo memo (ks.map fun k => RawExpr.unop .not (.name (nm k)))
        (ih fun k' mem => held k' (List.mem_cons_of_mem _ mem))]
      rfl
    · rw [run_bind_ok _ _ fl fl sc _ _ memo memo (nm k)
        (flag_reuse k fl (nm k) sc locals counter memo (held k (List.mem_cons_self ..)))]
      rfl

/-- The actual multi-kind conditioned guard `!f₁ && … && !fₙ && c`, for kinds whose
    flags are all held: no allocation, no state change. -/
theorem notAny_reuse [FreshNames] (ks : List Abrupt) (fl : LoopFlags) (nm : Abrupt → String)
    (held : ∀ k ∈ ks, selected k fl = some (nm k)) (c : RawExpr)
    (sc : ElabScope) (locals : ECtx) (counter : Nat) (memo : CallMemo) :
    ((((notAny ks (some c)).run fl).run sc).run (locals, counter)).run memo =
      .ok (((RawExpr.andAll (ks.map fun k => RawExpr.unop .not (.name (nm k))) c, fl),
        (locals, counter)), memo) := by
  unfold notAny
  rw [run_bind_ok _ _ fl fl sc _ _ memo memo _ (guards_reuse ks fl nm held sc locals counter memo)]
  rfl

/-- Loop exit, for an outermost `while`/`for` (no update list) whose body may `break`
    (flag `x`) and `return` (flag `z`), with no `cnt` flag: both flags are declared false
    after `init`, the condition is `!x && !z && c`, then `if (z) return;`; the caller's
    flags come back whole. -/
theorem loop_exit_break_return_outermost [FreshNames] (spec : RawLoopSpec) (c : RawExpr)
    (init : List RawStmt) (bodyCall : LowerM (List RawStmt × List Abrupt)) (outer : LoopFlags)
    (outermost : outer.inLoop = false)
    (sc : ElabScope) (locals : ECtx) (counter : Nat) (memo : CallMemo)
    (body : List RawStmt) (x z : String) (i : Bool) (st : ECtx × Nat) (memo' : CallMemo)
    (runs : (((bodyCall.run (entry outer)).run sc).run (locals, counter)).run memo =
      .ok ((((body, [Abrupt.brk, Abrupt.ret]), { brk := some x, ret := some z, inLoop := i }), st),
        memo')) :
    ((((LowerKernel.loopFinish spec c init [] false bodyCall).run outer).run sc).run
      (locals, counter)).run memo =
      .ok ((((RawStmt.block (init ++ [RawStmt.declBool x false, RawStmt.declBool z false,
          RawStmt.loop (exitSpec spec [x, z] true)
            (.binop .and (.unop .not (.name x)) (.binop .and (.unop .not (.name z)) c)) body,
          RawStmt.ite (.name z) [.ret none] []]), ([] : List Abrupt)),
        outer), st), memo') := by
  unfold LowerKernel.loopFinish
  rw [run_bind_ok _ _ outer outer sc _ _ memo memo outer rfl,
    run_bind_ok _ _ outer (entry outer) sc _ _ memo memo PUnit.unit rfl,
    run_bind_ok _ _ _ _ sc _ _ memo _ _ runs]
  have guard := notAny_reuse [.brk, .ret] { brk := some x, ret := some z, inLoop := i }
    (fun k => match k with | .brk => x | .cnt => "" | .ret => z)
    (by intro k mem; cases k <;> simp_all [selected]) c sc st.1 st.2 memo'
  rcases spec with ⟨⟩
  rcases outer with ⟨ob, oc, orr, oi⟩
  cases outermost
  simp [exitSpec]
  simp only [guard]
  rfl

/-- The actual bare multi-kind guard over held flags: the last guard is innermost,
    the others are conjoined before it in list order; `true` for no kinds. -/
theorem notAny_reuse_bare [FreshNames] (ks : List Abrupt) (fl : LoopFlags) (nm : Abrupt → String)
    (held : ∀ k ∈ ks, selected k fl = some (nm k))
    (sc : ElabScope) (locals : ECtx) (counter : Nat) (memo : CallMemo) :
    ((((notAny ks).run fl).run sc).run (locals, counter)).run memo =
      .ok (((match (ks.map fun k => RawExpr.unop .not (.name (nm k))).reverse with
          | g :: rest => RawExpr.andAll rest.reverse g
          | [] => RawExpr.bool true, fl), (locals, counter)), memo) := by
  unfold notAny
  rw [run_bind_ok _ _ fl fl sc _ _ memo memo _ (guards_reuse ks fl nm held sc locals counter memo)]
  cases (ks.map fun k => RawExpr.unop .not (.name (nm k))).reverse <;> rfl

/-- Loop exit, for a `for` loop with a non-empty update list whose body's only abrupt
    kind is `break` (flag `x`, no `cnt` flag): the update runs under `if (!x)`, the
    condition is `!x && c`, `x` is declared after `init`, and the caller's flags are
    restored, keeping only the nest's `ret` when nested. -/
theorem loop_exit_break_update [FreshNames] (spec : RawLoopSpec) (c : RawExpr)
    (init upd : List RawStmt) (nonempty : upd.isEmpty = false)
    (bodyCall : LowerM (List RawStmt × List Abrupt)) (outer : LoopFlags)
    (sc : ElabScope) (locals : ECtx) (counter : Nat) (memo : CallMemo)
    (body : List RawStmt) (x : String) (r : Option String) (i : Bool) (st : ECtx × Nat)
    (memo' : CallMemo)
    (runs : (((bodyCall.run (entry outer)).run sc).run (locals, counter)).run memo =
      .ok ((((body, [Abrupt.brk]), { brk := some x, ret := r, inLoop := i }), st), memo')) :
    ((((LowerKernel.loopFinish spec c init upd false bodyCall).run outer).run sc).run
      (locals, counter)).run memo =
      .ok ((((RawStmt.block (init ++ [RawStmt.declBool x false,
          RawStmt.loop (exitSpec spec [x] true)
            (.binop .and (.unop .not (.name x)) c)
            (body ++ [RawStmt.ite (.unop .not (.name x)) upd []])]), ([] : List Abrupt)),
        { outer with ret := if !outer.inLoop then outer.ret else r }), st), memo') := by
  unfold LowerKernel.loopFinish
  rw [run_bind_ok _ _ outer outer sc _ _ memo memo outer rfl,
    run_bind_ok _ _ outer (entry outer) sc _ _ memo memo PUnit.unit rfl,
    run_bind_ok _ _ _ _ sc _ _ memo _ _ runs]
  have bare := notAny_reuse_bare [.brk] { brk := some x, ret := r, inLoop := i } (fun _ => x)
    (by intro k mem; simp at mem; subst mem; rfl) sc st.1 st.2 memo'
  have guard := notAny_reuse [.brk] { brk := some x, ret := r, inLoop := i } (fun _ => x)
    (by intro k mem; simp at mem; subst mem; rfl) c sc st.1 st.2 memo'
  rcases spec with ⟨⟩
  simp [exitSpec, nonempty]
  simp only [bare, bind, Except.bind]
  simp only [guard]
  rfl

/-- Loop exit, for a `for` loop with any update list whose body's only abrupt kind is
    `continue` (flag `y`, no `brk` flag): each iteration starts with `bool y = false;`
    and the update runs unguarded after the body, so `continue` still reaches it; the
    caller's flags are restored, keeping only the nest's `ret` when nested. -/
theorem loop_exit_continue_update [FreshNames] (spec : RawLoopSpec) (c : RawExpr)
    (init upd : List RawStmt) (bodyCall : LowerM (List RawStmt × List Abrupt)) (outer : LoopFlags)
    (sc : ElabScope) (locals : ECtx) (counter : Nat) (memo : CallMemo)
    (body : List RawStmt) (y : String) (r : Option String) (i : Bool) (st : ECtx × Nat)
    (memo' : CallMemo)
    (runs : (((bodyCall.run (entry outer)).run sc).run (locals, counter)).run memo =
      .ok ((((body, [Abrupt.cnt]), { cnt := some y, ret := r, inLoop := i }), st), memo')) :
    ((((LowerKernel.loopFinish spec c init upd false bodyCall).run outer).run sc).run
      (locals, counter)).run memo =
      .ok ((((if init.isEmpty then
            RawStmt.loop (exitSpec spec [] false) c (RawStmt.declBool y false :: (body ++ upd))
          else RawStmt.block (init ++
            [RawStmt.loop (exitSpec spec [] false) c (RawStmt.declBool y false :: (body ++ upd))]),
          ([] : List Abrupt)),
        { outer with ret := if !outer.inLoop then outer.ret else r }), st), memo') := by
  unfold LowerKernel.loopFinish
  rw [run_bind_ok _ _ outer outer sc _ _ memo memo outer rfl,
    run_bind_ok _ _ outer (entry outer) sc _ _ memo memo PUnit.unit rfl,
    run_bind_ok _ _ _ _ sc _ _ memo _ _ runs]
  rcases spec with ⟨⟩
  cases hu : upd.isEmpty
  · cases hi : init.isEmpty <;> simp [hi, exitSpec] <;> rfl
  · rw [List.isEmpty_iff.mp hu]
    cases hi : init.isEmpty <;> simp [hi, exitSpec] <;> rfl

/-- Loop exit, for a `while`/`for` body (no update list) that may `break` (flag `x`) and
    `continue` (flag `y`): `y` is reset at the start of each iteration, `x` is declared
    after `init` and guards the condition; the caller's flags are restored, keeping
    only the nest's `ret` when nested. -/
theorem loop_exit_break_continue [FreshNames] (spec : RawLoopSpec) (c : RawExpr)
    (init : List RawStmt) (bodyCall : LowerM (List RawStmt × List Abrupt)) (outer : LoopFlags)
    (sc : ElabScope) (locals : ECtx) (counter : Nat) (memo : CallMemo)
    (body : List RawStmt) (x y : String) (r : Option String) (i : Bool) (st : ECtx × Nat)
    (memo' : CallMemo)
    (runs : (((bodyCall.run (entry outer)).run sc).run (locals, counter)).run memo =
      .ok ((((body, [Abrupt.brk, Abrupt.cnt]),
        { brk := some x, cnt := some y, ret := r, inLoop := i }), st), memo')) :
    ((((LowerKernel.loopFinish spec c init [] false bodyCall).run outer).run sc).run
      (locals, counter)).run memo =
      .ok ((((RawStmt.block (init ++ [RawStmt.declBool x false,
          RawStmt.loop (exitSpec spec [x] true)
            (.binop .and (.unop .not (.name x)) c) (RawStmt.declBool y false :: body)]),
          ([] : List Abrupt)),
        { outer with ret := if !outer.inLoop then outer.ret else r }), st), memo') := by
  unfold LowerKernel.loopFinish
  rw [run_bind_ok _ _ outer outer sc _ _ memo memo outer rfl,
    run_bind_ok _ _ outer (entry outer) sc _ _ memo memo PUnit.unit rfl,
    run_bind_ok _ _ _ _ sc _ _ memo _ _ runs]
  have guard := notAny_reuse [.brk] { brk := some x, cnt := some y, ret := r, inLoop := i }
    (fun _ => x) (by intro k mem; simp at mem; subst mem; rfl) c sc st.1 st.2 memo'
  rcases spec with ⟨⟩
  simp [exitSpec]
  simp only [guard]
  rfl

/-- A `for` body that may break and continue resets the continue flag each
iteration, guards the nonempty update by the break flag, and retains the exact
caller state and nested return spelling after restoring the outer flags. -/
theorem loop_exit_break_continue_update [FreshNames] (spec : RawLoopSpec) (c : RawExpr)
    (init upd : List RawStmt) (nonempty : upd.isEmpty = false)
    (bodyCall : LowerM (List RawStmt × List Abrupt)) (outer : LoopFlags)
    (sc : ElabScope) (locals : ECtx) (counter : Nat) (memo : CallMemo)
    (body : List RawStmt) (x y : String) (r : Option String) (i : Bool) (st : ECtx × Nat)
    (memo' : CallMemo)
    (runs : (((bodyCall.run (entry outer)).run sc).run (locals, counter)).run memo =
      .ok ((((body, [Abrupt.brk, Abrupt.cnt]),
        { brk := some x, cnt := some y, ret := r, inLoop := i }), st), memo')) :
    ((((LowerKernel.loopFinish spec c init upd false bodyCall).run outer).run sc).run
      (locals, counter)).run memo =
      .ok ((((RawStmt.block (init ++ [RawStmt.declBool x false,
          RawStmt.loop (exitSpec spec [x] true)
            (.binop .and (.unop .not (.name x)) c)
            (RawStmt.declBool y false ::
              (body ++ [RawStmt.ite (.unop .not (.name x)) upd []]))]), ([] : List Abrupt)),
        { outer with ret := if !outer.inLoop then outer.ret else r }), st), memo') := by
  unfold LowerKernel.loopFinish
  rw [run_bind_ok _ _ outer outer sc _ _ memo memo outer rfl,
    run_bind_ok _ _ outer (entry outer) sc _ _ memo memo PUnit.unit rfl,
    run_bind_ok _ _ _ _ sc _ _ memo _ _ runs]
  have bare := notAny_reuse_bare [.brk]
    { brk := some x, cnt := some y, ret := r, inLoop := i } (fun _ => x)
    (by intro k mem; simp at mem; subst mem; rfl) sc st.1 st.2 memo'
  have guard := notAny_reuse [.brk]
    { brk := some x, cnt := some y, ret := r, inLoop := i } (fun _ => x)
    (by intro k mem; simp at mem; subst mem; rfl) c sc st.1 st.2 memo'
  rcases spec with ⟨⟩
  simp [exitSpec, nonempty]
  simp only [bare, bind, Except.bind]
  simp only [guard]
  rfl

/-- A return-only `for` with a nonempty update guards both the update and the
condition by its held return spelling. Outermost loops declare and discharge it;
nested loops propagate it. The complete final state is the body's actual state. -/
theorem loop_exit_return_update [FreshNames] (spec : RawLoopSpec) (c : RawExpr)
    (init upd : List RawStmt) (nonempty : upd.isEmpty = false)
    (bodyCall : LowerM (List RawStmt × List Abrupt)) (outer : LoopFlags)
    (sc : ElabScope) (locals : ECtx) (counter : Nat) (memo : CallMemo)
    (body : List RawStmt) (z : String) (i : Bool) (st : ECtx × Nat) (memo' : CallMemo)
    (runs : (((bodyCall.run (entry outer)).run sc).run (locals, counter)).run memo =
      .ok ((((body, [Abrupt.ret]), { ret := some z, inLoop := i }), st), memo')) :
    let w := RawStmt.loop (exitSpec spec [z] false)
      (.binop .and (.unop .not (.name z)) c)
      (body ++ [RawStmt.ite (.unop .not (.name z)) upd []])
    ((((LowerKernel.loopFinish spec c init upd false bodyCall).run outer).run sc).run
      (locals, counter)).run memo =
      .ok ((((if outer.inLoop then
          ((if init.isEmpty then w else RawStmt.block (init ++ [w])), [Abrupt.ret])
        else (RawStmt.block (init ++ [RawStmt.declBool z false, w,
          RawStmt.ite (.name z) [.ret none] []]), [])),
        { outer with ret := if !outer.inLoop then outer.ret else some z }), st), memo') := by
  dsimp only
  unfold LowerKernel.loopFinish
  rw [run_bind_ok _ _ outer outer sc _ _ memo memo outer rfl,
    run_bind_ok _ _ outer (entry outer) sc _ _ memo memo PUnit.unit rfl,
    run_bind_ok _ _ _ _ sc _ _ memo _ _ runs]
  have bare := notAny_reuse_bare [.ret] { ret := some z, inLoop := i } (fun _ => z)
    (by intro k mem; simp at mem; subst mem; rfl) sc st.1 st.2 memo'
  have guard := notAny_reuse [.ret] { ret := some z, inLoop := i } (fun _ => z)
    (by intro k mem; simp at mem; subst mem; rfl) c sc st.1 st.2 memo'
  rcases spec with ⟨⟩
  rcases outer with ⟨ob, oc, orr, oi⟩
  cases oi <;> cases hi : init.isEmpty <;> simp [exitSpec, nonempty, hi] <;>
    simp only [bare, bind, Except.bind] <;> simp only [guard] <;> rfl

/-- Every return-containing abrupt list finishes a `while`/`for` with no update
in its actual order, including duplicates and missing flags. The one ordered
condition traversal determines final names/counter; both nesting modes retain
exact flags, body locals and memo, without held or canonical-spelling premises. -/
theorem loop_exit_return_no_update [FreshNames] (spec : RawLoopSpec) (c : RawExpr)
    (init : List RawStmt) (bodyCall : LowerM (List RawStmt × List Abrupt)) (outer : LoopFlags)
    (sc : ElabScope) (locals : ECtx) (counter : Nat) (memo : CallMemo)
    (body : List RawStmt) (ab : List Abrupt) (hasReturn : Abrupt.ret ∈ ab)
    (fl : LoopFlags) (st : ECtx × Nat) (memo' : CallMemo)
    (runs : (((bodyCall.run (entry outer)).run sc).run (locals, counter)).run memo =
      .ok ((((body, ab), fl), st), memo')) :
    ((((LowerKernel.loopFinish spec c init [] false bodyCall).run outer).run sc).run
      (locals, counter)).run memo =
      let exits := ab.filter (· != .cnt)
      let (xs, final, n) := orderedNames exits fl st.2
      let before := init ++ final.brk.toList.map (fun x => RawStmt.declBool x false)
      let heads := (if exits.contains .brk then final.brk.toList else []) ++ final.ret.toList
      let w := RawStmt.loop (exitSpec spec heads (exits.contains .brk))
        (RawExpr.andAll (xs.map fun x => .unop .not (.name x)) c)
        (fl.cnt.toList.map (fun x => RawStmt.declBool x false) ++ body)
      .ok ((((if !outer.inLoop then
          (RawStmt.block (before ++ [RawStmt.declBool (final.ret.getD "") false, w,
            RawStmt.ite (.name (final.ret.getD "")) [.ret none] []]), [])
        else ((if before.isEmpty then w else RawStmt.block (before ++ [w])), [Abrupt.ret])),
        { outer with ret := if !outer.inLoop then outer.ret else final.ret }),
        (st.1, n)), memo') := by
  let exits := ab.filter (· != .cnt)
  have returns : exits.contains .ret = true := by
    simp only [exits, List.contains_iff_mem, List.mem_filter]
    exact ⟨hasReturn, rfl⟩
  have retMem : Abrupt.ret ∈ exits := List.contains_iff_mem.mp returns
  have exitsNonempty : exits.isEmpty = false := by
    cases h : exits with
    | nil => simp only [h, List.contains_nil, Bool.false_eq_true] at returns
    | cons k ks => rfl
  rcases allocation : orderedNames exits fl st.2 with ⟨xs, final, n⟩
  have guard := notAny_ordered_condition exits fl c sc st.1 st.2 memo'
  simp only [allocation] at guard
  unfold LowerKernel.loopFinish
  rw [run_bind_ok _ _ outer outer sc _ _ memo memo outer rfl,
    run_bind_ok _ _ outer (entry outer) sc _ _ memo memo PUnit.unit rfl,
    run_bind_ok _ _ _ _ sc _ _ memo _ _ runs]
  simp only [show ab.filter (· != .cnt) = exits from rfl, allocation]
  cases hc : fl.cnt <;>
    simp only [Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil, exitsNonempty,
      List.contains_eq_mem, decide_eq_true_eq, retMem, decide_true, Bool.true_and,
      Bool.not_eq_eq_eq_not, Bool.not_true, List.append_assoc, List.cons_append,
      List.nil_append, Bool.not_not, Bool.and_eq_true, List.isEmpty_iff,
      List.append_eq_nil_iff, reduceCtorEq, and_false, false_and, List.map_append,
      bind_pure_comp, map_pure, pure_bind, List.cons_ne_self,
      StateT.run_bind, StateT.run_get, hc, ReaderT.run_bind] <;>
    simp only [guard, bind, Except.bind] <;>
    by_cases breaks : Abrupt.brk ∈ exits <;>
    cases hb : final.brk <;> cases ho : outer.inLoop <;>
    simp only [breaks, ↓reduceIte, Bool.and_eq_true, List.isEmpty_iff,
      Option.toList_none, List.map_nil, List.nil_append, decide_true, Bool.or_true,
      Bool.not_false, List.append_nil, exitSpec, List.contains_eq_mem,
      Bool.true_eq_false, retMem, Bool.not_true, Bool.and_false, Bool.and_true,
      Option.toList_some, List.map_cons, List.cons_append,
      List.append_eq_nil_iff, List.cons_ne_self, and_false,
      decide_false, Bool.or_false] <;>
    first | rfl | (cases hi : init.isEmpty <;>
      simp only [List.contains_eq_mem, Bool.not_true, Bool.and_false, Bool.not_false,
        Bool.and_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
        List.isEmpty_iff, List.append_nil,
        hi, Bool.and_self] <;> rfl)

/-- Exact finishing without return or update, for arbitrary kind order,
duplicates and missing slots. The condition's ordered traversal determines the
final state; declarations still follow production's actual slot tests. -/
theorem loop_exit_no_return_no_update [FreshNames] (spec : RawLoopSpec) (c : RawExpr)
    (init : List RawStmt) (bodyCall : LowerM (List RawStmt × List Abrupt)) (outer : LoopFlags)
    (sc : ElabScope) (locals : ECtx) (counter : Nat) (memo : CallMemo)
    (body : List RawStmt) (ab : List Abrupt) (noReturn : Abrupt.ret ∉ ab)
    (fl : LoopFlags) (st : ECtx × Nat) (memo' : CallMemo)
    (runs : (((bodyCall.run (entry outer)).run sc).run (locals, counter)).run memo =
      .ok ((((body, ab), fl), st), memo')) :
    ((((LowerKernel.loopFinish spec c init [] false bodyCall).run outer).run sc).run
      (locals, counter)).run memo =
      let exits := ab.filter (· != .cnt)
      let (xs, final, n) := orderedNames exits fl st.2
      let before := init ++ final.brk.toList.map (fun x => RawStmt.declBool x false)
      let heads := if exits.contains .brk then final.brk.toList else []
      let w := RawStmt.loop (exitSpec spec heads (exits.contains .brk))
        (RawExpr.andAll (xs.map fun x => .unop .not (.name x)) c)
        (fl.cnt.toList.map (fun x => RawStmt.declBool x false) ++ body)
      .ok ((((if before.isEmpty then w else RawStmt.block (before ++ [w]), []),
        { outer with ret := if !outer.inLoop then outer.ret else final.ret }),
        (st.1, n)), memo') := by
  let exits := ab.filter (· != .cnt)
  have noRet : Abrupt.ret ∉ exits := by
    intro mem
    exact noReturn (List.mem_filter.mp mem).1
  rcases allocation : orderedNames exits fl st.2 with ⟨xs, final, n⟩
  have guard := notAny_ordered_condition exits fl c sc st.1 st.2 memo'
  simp only [allocation] at guard
  unfold LowerKernel.loopFinish
  rw [run_bind_ok _ _ outer outer sc _ _ memo memo outer rfl,
    run_bind_ok _ _ outer (entry outer) sc _ _ memo memo PUnit.unit rfl,
    run_bind_ok _ _ _ _ sc _ _ memo _ _ runs]
  simp only [show ab.filter (· != .cnt) = exits from rfl, allocation,
    Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil, pure_bind]
  cases he : exits.isEmpty with
  | true =>
    have empty : exits = [] := List.isEmpty_iff.mp he
    simp only [empty, orderedNames] at allocation
    cases allocation
    simp only [empty, List.isEmpty_nil, List.contains_nil, Bool.false_eq_true,
      ↓reduceIte, Bool.false_and, Bool.not_false, Bool.and_true, pure_bind]
    cases hc : fl.cnt <;>
      simp only [StateT.run_bind, StateT.run_get, ReaderT.run_bind, hc, pure_bind] <;>
      cases hb : fl.brk <;> cases ho : outer.inLoop <;> cases hi : init.isEmpty <;>
      simp only [hb, ho, hi, Bool.not_true, Bool.not_false, Bool.and_true,
        Bool.and_false, Bool.false_eq_true, ↓reduceIte, List.append_nil,
        List.nil_append, List.cons_append, List.append_assoc, Option.toList_none,
        Option.toList_some, List.map_nil, List.map_cons, List.isEmpty_nil,
        List.isEmpty_cons, List.isEmpty_iff, List.append_eq_nil_iff, and_false,
        false_and, exitSpec, Bool.or_false, List.cons_ne_self] <;> rfl
  | false =>
    cases hc : fl.cnt <;>
      simp only [Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil, he,
        List.contains_eq_mem, decide_eq_true_eq, noRet, decide_false, Bool.false_and,
        Bool.not_false, List.append_assoc, List.cons_append, List.nil_append,
        List.append_nil, List.map_append, bind_pure_comp, map_pure, pure_bind,
        StateT.run_bind, StateT.run_get, hc, ReaderT.run_bind] <;>
      simp only [guard, bind, Except.bind] <;>
      by_cases breaks : Abrupt.brk ∈ exits <;>
      cases hb : final.brk <;> cases ho : outer.inLoop <;>
      cases hi : init.isEmpty <;>
      simp only [breaks, noRet, hb, ho, hi, exitSpec, ↓reduceIte,
        Bool.and_eq_true, List.isEmpty_iff, Option.toList_none, List.map_nil,
        List.nil_append, decide_true, Bool.or_true, Bool.not_false, List.append_nil,
        List.contains_eq_mem, Bool.true_eq_false, Bool.not_true, Bool.and_false,
        Bool.and_true, Bool.false_and, Option.toList_some, List.map_cons,
        List.cons_append, List.append_eq_nil_iff, List.cons_ne_self, and_false,
        decide_false, Bool.or_false, Bool.and_self] <;> rfl

/-- Exact non-do finishing without return and with a nonempty update list.
Both ordered traversals are retained, including duplicates and missing slots;
when exits are empty, updates are appended directly without a guard node. -/
theorem loop_exit_no_return_update [FreshNames] (spec : RawLoopSpec) (c : RawExpr)
    (init upd : List RawStmt) (nonempty : upd.isEmpty = false)
    (bodyCall : LowerM (List RawStmt × List Abrupt)) (outer : LoopFlags)
    (sc : ElabScope) (locals : ECtx) (counter : Nat) (memo : CallMemo)
    (body : List RawStmt) (ab : List Abrupt) (noReturn : Abrupt.ret ∉ ab)
    (fl : LoopFlags) (st : ECtx × Nat) (memo' : CallMemo)
    (runs : (((bodyCall.run (entry outer)).run sc).run (locals, counter)).run memo =
      .ok ((((body, ab), fl), st), memo')) :
    ((((LowerKernel.loopFinish spec c init upd false bodyCall).run outer).run sc).run
      (locals, counter)).run memo =
      let exits := ab.filter (· != .cnt)
      let (xs, next, n) := orderedNames exits fl st.2
      let (ys, final, m) := orderedNames exits next n
      let updateGuard := match (xs.map fun x => RawExpr.unop .not (.name x)).reverse with
        | g :: rest => RawExpr.andAll rest.reverse g
        | [] => RawExpr.bool true
      let suffix := if exits.isEmpty then upd else [RawStmt.ite updateGuard upd []]
      let before := init ++ final.brk.toList.map (fun x => RawStmt.declBool x false)
      let heads := if exits.contains .brk then final.brk.toList else []
      let w := RawStmt.loop (exitSpec spec heads (exits.contains .brk))
        (RawExpr.andAll (ys.map fun x => .unop .not (.name x)) c)
        (fl.cnt.toList.map (fun x => RawStmt.declBool x false) ++ body ++ suffix)
      .ok ((((if before.isEmpty then w else RawStmt.block (before ++ [w]), []),
        { outer with ret := if !outer.inLoop then outer.ret else final.ret }),
        (st.1, m)), memo') := by
  let exits := ab.filter (· != .cnt)
  have noRet : Abrupt.ret ∉ exits := by
    intro mem
    exact noReturn (List.mem_filter.mp mem).1
  rcases first : orderedNames exits fl st.2 with ⟨xs, next, n⟩
  rcases second : orderedNames exits next n with ⟨ys, final, m⟩
  have bare := notAny_ordered_bare exits fl sc st.1 st.2 memo'
  have guard := notAny_ordered_condition exits next c sc st.1 n memo'
  simp only [first] at bare
  simp only [second] at guard
  unfold LowerKernel.loopFinish
  rw [run_bind_ok _ _ outer outer sc _ _ memo memo outer rfl,
    run_bind_ok _ _ outer (entry outer) sc _ _ memo memo PUnit.unit rfl,
    run_bind_ok _ _ _ _ sc _ _ memo _ _ runs]
  simp only [show ab.filter (· != .cnt) = exits from rfl, first, second,
    Bool.false_eq_true, ↓reduceIte, nonempty, pure_bind]
  cases he : exits.isEmpty with
  | true =>
    have empty : exits = [] := List.isEmpty_iff.mp he
    simp only [empty, orderedNames] at first
    cases first
    simp only [empty, orderedNames] at second
    cases second
    simp only [empty, List.isEmpty_nil, List.contains_nil, Bool.false_eq_true,
      ↓reduceIte, Bool.false_and, Bool.not_false, Bool.and_true, pure_bind]
    cases hc : fl.cnt <;>
      simp only [StateT.run_bind, StateT.run_get, ReaderT.run_bind, hc, pure_bind] <;>
      cases hb : fl.brk <;> cases ho : outer.inLoop <;> cases hi : init.isEmpty <;>
      simp only [hb, ho, hi, Bool.not_true, Bool.not_false, Bool.and_true,
        Bool.and_false, Bool.false_eq_true, ↓reduceIte, List.append_nil,
        List.nil_append, List.cons_append, List.append_assoc, Option.toList_none,
        Option.toList_some, List.map_nil, List.map_cons, List.isEmpty_nil,
        List.isEmpty_cons, List.isEmpty_iff, List.append_eq_nil_iff, and_false,
        false_and, exitSpec, Bool.or_false, List.cons_ne_self] <;> rfl
  | false =>
    cases hc : fl.cnt <;>
      simp only [Bool.false_eq_true, ↓reduceIte, he, List.contains_eq_mem,
        decide_eq_true_eq, noRet, decide_false, Bool.false_and, Bool.not_false,
        List.append_assoc, List.cons_append, List.nil_append, List.append_nil,
        List.map_append, bind_pure_comp, map_pure, pure_bind,
        StateT.run_bind, StateT.run_get, hc, ReaderT.run_bind] <;>
      simp only [bare, bind, Except.bind] <;> simp only [guard] <;>
      by_cases breaks : Abrupt.brk ∈ exits <;>
      cases hb : final.brk <;> cases ho : outer.inLoop <;> cases hi : init.isEmpty <;>
      simp only [breaks, noRet, hb, ho, hi, exitSpec, ↓reduceIte,
        Bool.and_eq_true, List.isEmpty_iff, Option.toList_none, List.map_nil,
        List.nil_append, decide_true, Bool.or_true, Bool.not_false, List.append_nil,
        List.contains_eq_mem, Bool.true_eq_false, Bool.not_true, Bool.and_false,
        Bool.and_true, Bool.false_and, Option.toList_some, List.map_cons,
        List.cons_append, List.append_eq_nil_iff, List.cons_ne_self, and_false,
        decide_false, Bool.or_false, Bool.and_self, List.append_assoc] <;> rfl

/-- An outermost loop's body starts with no flag at all; a nested one keeps only
    the enclosing `ret` flag. -/
theorem entry_flags (outer : LoopFlags) :
    (entry outer).brk = none ∧ (entry outer).cnt = none ∧ (entry outer).inLoop = true ∧
      (entry outer).ret = (if outer.inLoop then outer.ret else none) := by
  cases h : outer.inLoop <;> simp [entry, h]

/-- Callees and `try` clauses: `LowerM.outside` runs its argument from empty flags and
    restores the caller's flags exactly, keeping the elaborator state it produced. -/
theorem outside_run [FreshNames] {α : Type} (x : LowerM α) (fl : LoopFlags)
    (sc : ElabScope) (locals : ECtx) (counter : Nat) (memo : CallMemo) :
    ((((LowerM.outside x).run fl).run sc).run (locals, counter)).run memo =
      ((((x.run {}).run sc).run (locals, counter)).run memo).map
        (fun (((r, _), state), memo') => (((r, fl), state), memo')) := by
  show (x {} sc (locals, counter) memo).bind _ = Except.map _ (x {} sc (locals, counter) memo)
  cases x {} sc (locals, counter) memo with
  | error e => rfl
  | ok a =>
    rcases a with ⟨⟨⟨r, f⟩, st⟩, m⟩
    rfl

/-- A `try` inside a loop (with no jump in it) lowers its clauses through
    `LowerM.outside`, so `outside_run` applies at the actual site. -/
theorem try_site [FreshNames] (rs : Option (List String)) (fl : LoopFlags)
    (inside : fl.inLoop = true) (e : RawExpr) (g : String) (as : List RawExpr)
    (rets : List (RawTy × String)) (ok err : List RawStmt) (code : Option String) (pnc other : List RawStmt)
    (noJump : (RawStmt.tryCall e g as rets ok err code pnc other).hasJump = false) :
    (lowerStmt rs (.tryCall e g as rets ok err code pnc other)).run fl =
      (LowerM.outside (do
        pure (RawStmt.tryCall e g as rets (← lowerList rs ok).1 (← lowerList rs err).1 code
          (← lowerList rs pnc).1 (← lowerList rs other).1, ([] : List Abrupt)))).run fl := by
  rw [LowerKernel.fixed.2.1]
  rcases fl with ⟨b, cn, r, i⟩
  cases inside
  simp [LowerKernel.stmtStep, LowerKernel.stmtInside, noJump]

/-- `lowerLoops` (the entry point function bodies are lowered through) starts its
    lowering from empty flags; that every callee body goes through it is not stated here. -/
theorem lowerLoops_empty [FreshNames] (rs : Option (List String)) (ss : List RawStmt) :
    lowerLoops rs ss = (lowerList rs ss).run' {} >>= fun r => pure r.1 :=
  LowerKernel.helpers_unchanged.1 rs ss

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

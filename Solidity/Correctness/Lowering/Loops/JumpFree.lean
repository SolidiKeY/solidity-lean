import Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlagSites

/-!
# Loop lowering of jump-free loops

`lowerLoops` turns `break`, `continue` and `return` into Boolean flags. This
file fixes what it returns when there are none: on a list satisfying
`jumpFreeList`, at every return-slot list, reader scope, local context, fresh
counter and callee memo, it succeeds with the direct translation `directList`
(`lowerLoops_jumpFree`). No abrupt kind is reported (`lowerList_jumpFree`) and
no `brk`, `cnt` or `ret` flag is allocated: every loop body ends with the empty
flags it started from (`body_flags`). The counter advances by the number of
`do … while` loops reached, `doWhilesList`, each taking one `first`
name after its body. Without them the lowering is a pure function that leaves
the state alone (`lowerLoops_jumpFree_pure`).

One limit: for a `try` inside a loop, `jumpFree` includes the producer's own
test `RawStmt.hasJump`, a `partial def` the kernel cannot evaluate, so there the
hypothesis cannot be discharged by computation alone.

This is a fact about the raw output only: nothing here gives it a meaning.
`Solidity.Goals.lowerLoopsCorrect` is about the typed `XProg.lowerLoops`, not this lowering.
-/
namespace Solidity.Correctness.Lowering.Loops.JumpFree

open Solidity.LowerKernel (loopGuard loopFinish)
open Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlagSites
  (entry entry_flags exitSpec loop_exit_quiet_update loop_exit_do_quiet)

/-! ### Jump-free programs -/

mutual
/-- No `break`, `continue` or `return` occurs, and no `while` condition is
rewritten into a synthetic `break` (`LowerKernel.loopGuard`). Loops may nest.

`inLoop` says whether the statement is inside a loop. There `lowerStmt` first
asks `RawStmt.hasJump` of a `try`; that test is a `partial def`, opaque to the
kernel, so its answer is part of the condition instead of following from it. -/
def jumpFree (inLoop : Bool) : RawStmt → Bool
  | .brk | .cont | .ret _ => false
  | .block b | .unchecked b | .checked _ b => jumpFreeList inLoop b
  | .ite _ t e => jumpFreeList inLoop t && jumpFreeList inLoop e
  | .tryCall e g as rets ok err code pnc other =>
    !(inLoop && (RawStmt.tryCall e g as rets ok err code pnc other).hasJump) &&
      (jumpFreeList false ok && jumpFreeList false err &&
        jumpFreeList false pnc && jumpFreeList false other)
  | .whileLoop a c b => !loopGuard (.whileLoop a c b) && jumpFreeList true b
  | .loop _ _ b | .doWhile _ b _ => jumpFreeList true b
  | .forLoop _ i _ u b => jumpFreeList true i && jumpFreeList true u && jumpFreeList true b
  | _ => true
/-- `jumpFree` of every statement. -/
def jumpFreeList (inLoop : Bool) : List RawStmt → Bool
  | [] => true
  | s :: ss => jumpFree inLoop s && jumpFreeList inLoop ss
end

mutual
/-- The `do … while` loops `lowerStmt` reaches. The initializer and update of a
`for` are copied without being lowered, so loops there do not count. -/
def doWhiles : RawStmt → Nat
  | .block b | .unchecked b | .checked _ b => doWhilesList b
  | .ite _ t e => doWhilesList t + doWhilesList e
  | .tryCall _ _ _ _ ok err _ pnc other =>
    doWhilesList ok + doWhilesList err + doWhilesList pnc + doWhilesList other
  | .whileLoop _ _ b | .loop _ _ b | .forLoop _ _ _ _ b => doWhilesList b
  | .doWhile _ b _ => doWhilesList b + 1
  | _ => 0
/-- `doWhiles`, summed. -/
def doWhilesList : List RawStmt → Nat
  | [] => 0
  | s :: ss => doWhiles s + doWhilesList ss
end

/-! ### The direct translation -/

/-- A loop after its initializers, in a block when there are any. -/
def afterInit (init : List RawStmt) (w : RawStmt) : RawStmt :=
  if init.isEmpty then w else .block (init ++ [w])

variable [FreshNames]

mutual
/-- The direct translation from fresh counter `n`: `while` and `for` become a
`.loop` after the initializers, the update appended to the body; `do … while`
also runs while its flag `first`, named after the body's, is set, and
`exitSpec` adds `first || !first` to a stated invariant. The initializer and
update of a `for` are copied as they are, a loop there included. -/
def direct (n : Nat) : RawStmt → RawStmt
  | .block b => .block (directList n b)
  | .unchecked b => .unchecked (directList n b)
  | .checked o b => .checked o (directList n b)
  | .ite c t e => .ite c (directList n t) (directList (n + doWhilesList t) e)
  | .tryCall e g as rets ok err code pnc other =>
    .tryCall e g as rets (directList n ok) (directList (n + doWhilesList ok) err) code
      (directList (n + doWhilesList ok + doWhilesList err) pnc)
      (directList (n + doWhilesList ok + doWhilesList err + doWhilesList pnc) other)
  | .whileLoop a c b | .loop a c b => .loop a c (directList n b)
  | .forLoop a i c u b => afterInit i (.loop a (c.getD (.bool true)) (directList n b ++ u))
  | .doWhile a b c =>
    let first := FreshNames.name "first" (n + doWhilesList b)
    .block [.declBool first true,
      .loop (exitSpec a [first] false) (.binop .or (.name first) c)
        (.setBool first false :: directList n b)]
  | s => s
/-- `direct` of each statement, the counter threaded. -/
def directList (n : Nat) : List RawStmt → List RawStmt
  | [] => []
  | s :: ss => direct n s :: directList (n + doWhiles s) ss
end

/-! ### The production lowering returns it -/

/-- `x` run at counter `n` gives `value` with no abrupt kind, leaves the loop
flags, locals and memo as they were, and advances the counter by `k`. -/
def Runs {α : Type} (x : LowerM (α × List Abrupt)) (fl : LoopFlags) (n : Nat) (value : α)
    (k : Nat) : Prop :=
  ∀ scope Γ memo, x fl scope (Γ, n) memo = .ok ((((value, []), fl), (Γ, n + k)), memo)

private theorem finish_plain {x : LowerM (List RawStmt × List Abrupt)} {fl : LoopFlags}
    {n k : Nat} {b : List RawStmt} (h : Runs x (entry fl) n b k)
    (a : RawLoopSpec) (c : RawExpr) (i u : List RawStmt) :
    Runs (loopFinish a c i u false x) fl n (afterInit i (.loop a c (b ++ u))) k := by
  intro scope Γ memo
  have run := loop_exit_quiet_update a c i u x fl scope Γ n memo b _ _ _ _ (h scope Γ memo)
  rcases fl with ⟨_, _, _, l⟩
  cases l <;> exact run

private theorem finish_do {x : LowerM (List RawStmt × List Abrupt)} {fl : LoopFlags}
    {n k : Nat} {b : List RawStmt} (h : Runs x (entry fl) n b k) (a : RawLoopSpec) (c : RawExpr) :
    Runs (loopFinish a c [] [] true x) fl n
      (let first := FreshNames.name "first" (n + k)
       .block [.declBool first true, .loop (exitSpec a [first] false) (.binop .or (.name first) c)
        (.setBool first false :: b)]) (k + 1) := by
  intro scope Γ memo
  have run := loop_exit_do_quiet a c [] x fl scope Γ n memo b _ _ _ _ _ (h scope Γ memo)
  rcases fl with ⟨_, _, _, l⟩
  cases l <;> exact run

/-- The empty list lowers to itself. -/
theorem runs_nil (rs : Option (List String)) (fl : LoopFlags) (n : Nat) :
    Runs (lowerList rs []) fl n [] 0 := by
  rw [LowerKernel.fixed.1]
  intro _ _ _
  rfl

/-- A statement that reports no abrupt kind, then the rest of its list, unguarded. -/
theorem runs_cons {rs : Option (List String)} {fl : LoopFlags} {n j k : Nat}
    {s s' : RawStmt} {ss ss' : List RawStmt} (h : Runs (lowerStmt rs s) fl n s' j)
    (t : Runs (lowerList rs ss) fl (n + j) ss' k) :
    Runs (lowerList rs (s :: ss)) fl n (s' :: ss') (j + k) := by
  rw [LowerKernel.fixed.1]
  intro scope Γ memo
  have h := h scope Γ memo
  have t := t scope Γ memo
  simp only [LowerKernel.listStep, bind, StateT.bind, ReaderT.bind, Except.bind]
  rw [h]
  simp only [List.isEmpty_nil, if_true, StateT.bind, ReaderT.bind, bind, Except.bind]
  rw [t, Nat.add_assoc]
  rfl

/-- A loop whose condition is not rewritten is its body, finished. -/
private theorem step_loop (rs : Option (List String)) (s : RawStmt)
    (loop : s matches .whileLoop .. | .forLoop .. | .doWhile .. | .loop ..)
    (plain : loopGuard s = false) :
    lowerStmt rs s =
      (let (a, c, i, u, b, isDo) := LowerKernel.loopParts s
       loopFinish a c i u isDo (lowerList rs b)) := by
  have call : LowerKernel.stmtStep lowerList lowerLoop rs s = lowerLoop rs s := by
    cases s <;> first | cases loop; done | exact bind_pure (m := LowerM) _
  rw [LowerKernel.fixed.2.1, call, LowerKernel.fixed.2.2,
    Total.Coverage.loopStep_finish _ _ _ _ plain]
  rfl

/-- Run one step of `lowerStmt` whose parts run by the given equations. -/
local macro "part_step" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp [LowerKernel.stmtStep, LowerKernel.stmtOutside, LowerKernel.stmtInside, LowerM.outside,
    bind, StateT.bind, ReaderT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get,
    set, StateT.set, pure, StateT.pure, ReaderT.pure, Except.pure, Abrupt.union, Nat.add_assoc,
    direct, doWhiles, $hs,*])

mutual
/-- A jump-free statement lowers to its direct translation. -/
theorem lowerStmt_jumpFree (rs : Option (List String)) (s : RawStmt) (fl : LoopFlags) (n : Nat)
    (free : jumpFree fl.inLoop s = true) :
    Runs (lowerStmt rs s) fl n (direct n s) (doWhiles s) := by
  cases s with
  | whileLoop a c b =>
    simp only [jumpFree, Bool.and_eq_true, Bool.not_eq_true'] at free
    rw [step_loop rs _ rfl free.1]
    simpa [LowerKernel.loopParts, direct, doWhiles, afterInit] using
      finish_plain (lowerList_jumpFree rs b (entry fl) n free.2) a c [] []
  | loop a c b =>
    simp only [jumpFree] at free
    rw [step_loop rs _ rfl rfl]
    simpa [LowerKernel.loopParts, direct, doWhiles, afterInit] using
      finish_plain (lowerList_jumpFree rs b (entry fl) n free) a c [] []
  | forLoop a i c u b =>
    simp only [jumpFree, Bool.and_eq_true] at free
    rw [step_loop rs _ rfl rfl]
    exact finish_plain (lowerList_jumpFree rs b (entry fl) n free.2) a _ i u
  | doWhile a b c =>
    simp only [jumpFree] at free
    rw [step_loop rs _ rfl rfl]
    exact finish_do (lowerList_jumpFree rs b (entry fl) n free) a c
  | brk => simp [jumpFree] at free
  | cont => simp [jumpFree] at free
  | ret e => simp [jumpFree] at free
  | block b | unchecked b | checked _ b =>
    have hb := lowerList_jumpFree rs b fl n (by simpa only [jumpFree] using free)
    rw [LowerKernel.fixed.2.1]
    intro scope Γ memo
    rcases fl with ⟨fb, fc, fr, l⟩
    cases l <;> part_step [hb _ _ _]
  | ite c t e =>
    simp only [jumpFree, Bool.and_eq_true] at free
    have ht := lowerList_jumpFree rs t fl n free.1
    have he := lowerList_jumpFree rs e fl (n + doWhilesList t) free.2
    rw [LowerKernel.fixed.2.1]
    intro scope Γ memo
    rcases fl with ⟨fb, fc, fr, l⟩
    cases l <;> part_step [ht _ _ _, he _ _ _]
  | tryCall e g as rets ok err code pnc other =>
    simp only [jumpFree, Bool.and_eq_true, Bool.not_eq_true'] at free
    obtain ⟨noJump, ⟨⟨hok, herr⟩, hpnc⟩, hother⟩ := free
    have run (fl : LoopFlags) (out : fl.inLoop = false) :=
      And.intro (lowerList_jumpFree rs ok fl n (out ▸ hok)) <|
      And.intro (lowerList_jumpFree rs err fl (n + doWhilesList ok) (out ▸ herr)) <|
      And.intro (lowerList_jumpFree rs pnc fl (n + doWhilesList ok + doWhilesList err)
        (out ▸ hpnc))
      (lowerList_jumpFree rs other fl (n + doWhilesList ok + doWhilesList err + doWhilesList pnc)
        (out ▸ hother))
    rw [LowerKernel.fixed.2.1]
    intro scope Γ memo
    rcases fl with ⟨fb, fc, fr, l⟩
    cases l with
    | false =>
      obtain ⟨h1, h2, h3, h4⟩ := run ⟨fb, fc, fr, false⟩ rfl
      simp only [Nat.add_assoc] at h1 h2 h3 h4
      part_step [h1 _ _ _, h2 _ _ _, h3 _ _ _, h4 _ _ _]
    | true =>
      obtain ⟨h1, h2, h3, h4⟩ := run {} rfl
      simp only [Nat.add_assoc] at h1 h2 h3 h4
      simp only [Bool.true_and] at noJump
      part_step [h1 _ _ _, h2 _ _ _, h3 _ _ _, h4 _ _ _, noJump]
  | _ =>
    rw [LowerKernel.fixed.2.1]
    intro scope Γ memo
    rcases fl with ⟨fb, fc, fr, l⟩
    cases l <;> rfl
/-- A jump-free list lowers to its direct translation, with no abrupt kind, at
any incoming flags, which come back unchanged. -/
theorem lowerList_jumpFree (rs : Option (List String)) (ss : List RawStmt) (fl : LoopFlags)
    (n : Nat) (free : jumpFreeList fl.inLoop ss = true) :
    Runs (lowerList rs ss) fl n (directList n ss) (doWhilesList ss) := by
  cases ss with
  | nil => exact runs_nil rs fl n
  | cons s ss =>
    simp only [jumpFreeList, Bool.and_eq_true] at free
    exact runs_cons (lowerStmt_jumpFree rs s fl n free.1)
      (lowerList_jumpFree rs ss fl (n + doWhiles s) free.2)
end

/-- No jump flag is allocated for a loop: its body, run from the flags
`loopFinish` gives it (`entry`), ends with no `brk` or `cnt` flag, and with the
`ret` flag of the enclosing nest, none for an outermost loop. -/
theorem body_flags (rs : Option (List String)) (b : List RawStmt) (outer : LoopFlags) (n : Nat)
    (free : jumpFreeList true b = true) (scope : ElabScope) (Γ : ECtx) (memo : CallMemo) :
    ∃ fl, lowerList rs b (entry outer) scope (Γ, n) memo =
        .ok ((((directList n b, []), fl), (Γ, n + doWhilesList b)), memo) ∧
      fl.brk = none ∧ fl.cnt = none ∧ fl.ret = if outer.inLoop then outer.ret else none :=
  have ⟨brk, cnt, _, ret⟩ := entry_flags outer
  ⟨_, lowerList_jumpFree rs b (entry outer) n free scope Γ memo, brk, cnt, ret⟩

/-- `lowerLoops` returns what `lowerList` does from the empty flags. -/
theorem lowerLoops_of_runs {rs : Option (List String)} {ss out : List RawStmt} {n k : Nat}
    (run : Runs (lowerList rs ss) {} n out k) (scope : ElabScope) (Γ : ECtx) (memo : CallMemo) :
    lowerLoops rs ss scope (Γ, n) memo = .ok ((out, (Γ, n + k)), memo) := by
  refine (show _ = Except.bind (Except.bind (lowerList rs ss {} scope (Γ, n) memo) _) _
    from rfl).trans ?_
  rw [run scope Γ memo]
  rfl

/-- **Loop lowering of jump-free programs**: `lowerLoops` returns the direct
translation, keeps the locals and memo, and moves the fresh counter by exactly
the number of `do … while` loops it reaches. -/
theorem lowerLoops_jumpFree (rs : Option (List String)) (ss : List RawStmt)
    (free : jumpFreeList false ss = true) (scope : ElabScope) (Γ : ECtx) (n : Nat)
    (memo : CallMemo) :
    lowerLoops rs ss scope (Γ, n) memo =
      .ok ((directList n ss, (Γ, n + doWhilesList ss)), memo) :=
  lowerLoops_of_runs (lowerList_jumpFree rs ss {} n free) scope Γ memo

/-! ### Without `do … while` -/

mutual
/-- With no `do … while` the translation does not read the counter. -/
theorem direct_counter (s : RawStmt) (none : doWhiles s = 0) (n m : Nat) :
    direct n s = direct m s := by
  cases s with
  | block b | unchecked b | checked _ b | whileLoop _ _ b | loop _ _ b | forLoop _ _ _ _ b =>
    simp only [direct, directList_counter b none n m]
  | ite c t e =>
    simp only [doWhiles, Nat.add_eq_zero_iff] at none
    simp only [direct, directList_counter t none.1 n m,
      directList_counter e none.2 (n + doWhilesList t) (m + doWhilesList t)]
  | tryCall _ _ _ _ ok err _ pnc other =>
    simp only [doWhiles, Nat.add_eq_zero_iff] at none
    simp only [direct, none, Nat.add_zero, directList_counter ok none.1.1.1 n m,
      directList_counter err none.1.1.2 n m, directList_counter pnc none.1.2 n m,
      directList_counter other none.2 n m]
  | doWhile _ b _ => exact absurd none (Nat.succ_ne_zero _)
  | _ => rfl
theorem directList_counter (ss : List RawStmt) (none : doWhilesList ss = 0) (n m : Nat) :
    directList n ss = directList m ss := by
  cases ss with
  | nil => rfl
  | cons s ss =>
    simp only [doWhilesList, Nat.add_eq_zero_iff] at none
    simp only [directList, direct_counter s none.1 n m,
      directList_counter ss none.2 (n + doWhiles s) (m + doWhiles s)]
end

/-- Without `do … while`, lowering is a pure function: the state is unchanged
and the output does not depend on it. -/
theorem lowerLoops_jumpFree_pure (rs : Option (List String)) (ss : List RawStmt)
    (free : jumpFreeList false ss = true) (none : doWhilesList ss = 0) :
    lowerLoops rs ss = pure (directList 0 ss) := by
  funext scope ⟨Γ, n⟩ memo
  rw [lowerLoops_jumpFree rs ss free, none, directList_counter ss none n 0]
  rfl

/-- info: 'Solidity.Correctness.Lowering.Loops.JumpFree.body_flags' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms body_flags

/-- info: 'Solidity.Correctness.Lowering.Loops.JumpFree.lowerList_jumpFree' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerList_jumpFree

/-- info: 'Solidity.Correctness.Lowering.Loops.JumpFree.lowerLoops_jumpFree' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerLoops_jumpFree

/-- info: 'Solidity.Correctness.Lowering.Loops.JumpFree.lowerLoops_jumpFree_pure' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerLoops_jumpFree_pure

end Solidity.Correctness.Lowering.Loops.JumpFree

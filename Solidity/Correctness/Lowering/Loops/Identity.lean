import Solidity.Syntax.Elab.Lower

/-!
# Loop lowering is the identity on loop-free programs

`loopFree` holds of a raw statement list with no loop, `break` or `continue`
at any depth. Outside every loop, the producer `lowerLoops` returns such a list
unchanged, with the locals, fresh counter and callee memo it was given
(`lowerLoops_loopFree`, `lowerLoops_loopFree_run`), so lowering it again changes
nothing (`lowerLoops_loopFree_twice`). A `break` or `continue` that follows a
loop-free prefix at the top level of the list is refused with the producer's
error (`lowerLoops_brk`, `lowerLoops_cont`); a jump nested in a block or after a
loop is not covered. The proofs use only the equations of `lowerKernel_total`.
Nothing here concerns the meaning of a lowered loop.
-/

namespace Solidity.Correctness.Lowering.Loops.Identity

mutual

/-- No loop, `break` or `continue` occurs in the statement, at any depth. A
`return` is allowed. -/
def loopFreeStmt : RawStmt → Bool
  | .whileLoop .. | .forLoop .. | .doWhile .. | .loop .. | .brk | .cont => false
  | .block b | .unchecked b | .checked _ b => loopFree b
  | .ite _ t e => loopFree t && loopFree e
  | .tryCall _ _ _ _ ok err _ pnc other =>
    loopFree ok && loopFree err && loopFree pnc && loopFree other
  | _ => true

/-- No loop, `break` or `continue` occurs in the list, at any depth. -/
def loopFree : List RawStmt → Bool
  | [] => true
  | s :: ss => loopFreeStmt s && loopFree ss

end

variable [FreshNames]

private theorem list_eq (rs : Option (List String)) (ss : List RawStmt) :
    lowerList rs ss = LowerKernel.listStep lowerList lowerStmt rs ss :=
  lowerKernel_total.1.1 rs ss

private theorem stmt_eq (rs : Option (List String)) (s : RawStmt) :
    lowerStmt rs s = LowerKernel.stmtStep lowerList lowerLoop rs s :=
  lowerKernel_total.1.2.1 rs s

mutual

/-- Outside every loop, `lowerStmt` returns a loop-free statement unchanged,
ends it normally and keeps the loop flags. -/
theorem lowerStmt_loopFree (rs : Option (List String)) (s : RawStmt) (fl : LoopFlags)
    (out : fl.inLoop = false) (free : loopFreeStmt s = true) :
    (lowerStmt rs s).run fl = pure ((s, []), fl) := by
  rw [stmt_eq]
  cases s with
  | block b | unchecked b | checked _ b =>
    have hb := lowerList_loopFree rs b fl out (by simpa only [loopFreeStmt] using free)
    simp [LowerKernel.stmtStep, LowerKernel.stmtOutside, out, hb]
  | ite c t e =>
    simp only [loopFreeStmt, Bool.and_eq_true] at free
    have ht := lowerList_loopFree rs t fl out free.1
    have he := lowerList_loopFree rs e fl out free.2
    simp [LowerKernel.stmtStep, LowerKernel.stmtOutside, out, ht, he]
  | tryCall r g args rets ok err code pnc other =>
    simp only [loopFreeStmt, Bool.and_eq_true] at free
    have h1 := lowerList_loopFree rs ok fl out free.1.1.1
    have h2 := lowerList_loopFree rs err fl out free.1.1.2
    have h3 := lowerList_loopFree rs pnc fl out free.1.2
    have h4 := lowerList_loopFree rs other fl out free.2
    simp [LowerKernel.stmtStep, LowerKernel.stmtOutside, out, h1, h2, h3, h4]
  | whileLoop | forLoop | doWhile | loop | brk | cont => simp [loopFreeStmt] at free
  | _ => simp [LowerKernel.stmtStep, LowerKernel.stmtOutside, out]

/-- Outside every loop, `lowerList` returns a loop-free list unchanged, ends it
normally and keeps the loop flags. -/
theorem lowerList_loopFree (rs : Option (List String)) (ss : List RawStmt) (fl : LoopFlags)
    (out : fl.inLoop = false) (free : loopFree ss = true) :
    (lowerList rs ss).run fl = pure ((ss, []), fl) := by
  rw [list_eq]
  cases ss with
  | nil => rfl
  | cons s ss =>
    simp only [loopFree, Bool.and_eq_true] at free
    have hs := lowerStmt_loopFree rs s fl out free.1
    have hss := lowerList_loopFree rs ss fl out free.2
    simp [LowerKernel.listStep, hs, hss]

end

/-- **Loop lowering leaves a loop-free list unchanged**, as an elaborator
action: it reads no scope and touches no state. -/
theorem lowerLoops_loopFree (rs : Option (List String)) (ss : List RawStmt)
    (free : loopFree ss = true) : lowerLoops rs ss = pure ss := by
  simp [lowerLoops, StateT.run'_eq, lowerList_loopFree rs ss {} rfl free]

/-- `lowerLoops_loopFree` at every scope, locals and fresh counter, and memo. -/
theorem lowerLoops_loopFree_run (rs : Option (List String)) (ss : List RawStmt)
    (free : loopFree ss = true) (scope : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    lowerLoops rs ss scope st memo = .ok ((ss, st), memo) := by
  rw [lowerLoops_loopFree rs ss free]; rfl

/-- Lowering a loop-free list twice, at any two return-slot arguments, is
lowering it once. -/
theorem lowerLoops_loopFree_twice (rs rs' : Option (List String)) (ss : List RawStmt)
    (free : loopFree ss = true) :
    (do lowerLoops rs' (← lowerLoops rs ss)) = lowerLoops rs ss := by
  simp only [lowerLoops_loopFree rs ss free, pure_bind, lowerLoops_loopFree rs' ss free]

/-- A statement refused outside every loop refuses the list it stands in after
a loop-free prefix. -/
private theorem lowerList_refused (rs : Option (List String)) (s : RawStmt) (e : String)
    (bad : (lowerStmt rs s).run {} = throw e) (pre post : List RawStmt)
    (free : loopFree pre = true) :
    (lowerList rs (pre ++ s :: post)).run {} = throw e := by
  induction pre with
  | nil =>
    rw [List.nil_append, list_eq]
    simp only [LowerKernel.listStep, StateT.run_bind, bad]
    rfl
  | cons p pre ih =>
    simp only [loopFree, Bool.and_eq_true] at free
    rw [List.cons_append, list_eq]
    simp only [LowerKernel.listStep, StateT.run_bind, lowerStmt_loopFree rs p {} rfl free.1,
      pure_bind, List.isEmpty_nil, if_true, ih free.2]
    rfl

private theorem lowerLoops_refused (rs : Option (List String)) (s : RawStmt) (e : String)
    (bad : (lowerStmt rs s).run {} = throw e) (pre post : List RawStmt)
    (free : loopFree pre = true) (scope : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    lowerLoops rs (pre ++ s :: post) scope st memo = .error e := by
  simp only [lowerLoops, StateT.run'_eq, lowerList_refused rs s e bad pre post free]
  rfl

/-- A `break` after a loop-free prefix (`pre = []`: as the first statement) is
refused with the producer's error, whatever follows. -/
theorem lowerLoops_brk (rs : Option (List String)) (pre post : List RawStmt)
    (free : loopFree pre = true) (scope : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    lowerLoops rs (pre ++ .brk :: post) scope st memo = .error "`break` outside a loop" :=
  lowerLoops_refused rs .brk _ (by rw [stmt_eq]; rfl) pre post free scope st memo

/-- A `continue` after a loop-free prefix (`pre = []`: as the first statement)
is refused with the producer's error, whatever follows. -/
theorem lowerLoops_cont (rs : Option (List String)) (pre post : List RawStmt)
    (free : loopFree pre = true) (scope : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    lowerLoops rs (pre ++ .cont :: post) scope st memo = .error "`continue` outside a loop" :=
  lowerLoops_refused rs .cont _ (by rw [stmt_eq]; rfl) pre post free scope st memo

/-- info: 'Solidity.Correctness.Lowering.Loops.Identity.lowerLoops_loopFree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerLoops_loopFree

/-- info: 'Solidity.Correctness.Lowering.Loops.Identity.lowerLoops_loopFree_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerLoops_loopFree_run

/-- info: 'Solidity.Correctness.Lowering.Loops.Identity.lowerLoops_loopFree_twice' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerLoops_loopFree_twice

/-- info: 'Solidity.Correctness.Lowering.Loops.Identity.lowerLoops_brk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerLoops_brk

/-- info: 'Solidity.Correctness.Lowering.Loops.Identity.lowerLoops_cont' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerLoops_cont

end Solidity.Correctness.Lowering.Loops.Identity

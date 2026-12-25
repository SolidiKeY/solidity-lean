import Solidity.Semantics.RunFuel
import Solidity.Semantics.Surface.Lower

/-!
# Mutation kills: the surface loops and their lowering

Checked examples about the definitions of `Semantics/Surface/Run.lean` and `Surface/Lower.lean`
that fail under one-change mutants of them which the modules using those definitions accepted
(protocol of `docs/audits/direction-tools/mutation-run/`).

The programs have one local `x`, zero at the start, and `note d` is `x = x * 10 + d;`, so the
digits of the final `x` list the notes in the order they ran.  The Solidity documentation gives
`if`, `while`, `do`, `for`, `break`, `continue` and `return` "the usual semantics known from C or
JavaScript"; the first ten theorems each state one such rule on
one program, for its surface run (`surf`) and for the run of its lowering (`low`).  They are single
programs from one state, not a proof of `LowerLoopsCorrect`.
-/

namespace Solidity.MutationKillsSurfaceLoops

/-! ### Programs that record their order -/

/-- A contract without state variables. -/
def C0 : Contract := {vars := []}

/-- One local, `x`. -/
abbrev G : Ctx := [.val .uint]

/-- A `uint` literal. -/
def lit (n : Nat) (h : PrimTy.uint.inRange n = true := by decide) : Val C0 G .uint :=
  .simple (.lit n h)

/-- `x`. -/
def x : Val C0 G .uint := .simple (.local .here)

/-- `x < n`. -/
def below (n : Nat) (h : PrimTy.uint.inRange n = true := by decide) : Val C0 G .bool :=
  .binop .lt rfl rfl x (lit n h)

/-- `true`. -/
def yes : Val C0 G .bool := .simple (.bool true)

/-- `x = x * 10 + d;`, intrinsic. -/
def write (d : Nat) (h : PrimTy.uint.inRange d = true := by decide) : Stmt C0 G G :=
  .assignLocal .here (.binop .add rfl rfl (.binop .mul rfl rfl x (lit 10)) (lit d h))

/-- `x = x * 10 + d;` on the surface. -/
def note (d : Nat) (h : PrimTy.uint.inRange d = true := by decide) : XStmt C0 G G :=
  .stmt (write d h)

/-- `write d`, as an update or as the prefix of a condition. -/
def step (d : Nat) (h : PrimTy.uint.inRange d = true := by decide) : Prog C0 G G :=
  .cons (write d h) .nil

/-- The start: `x = 0`. -/
def start : State C0 G := (State.init C0).push (t := .val .uint) (PrimTy.ofLit .uint 0 rfl)

/-- The final `x`, none where the run halts. -/
def digits {H : HTy} : TRes (Out C0 H G) → Option Int
  | .ok o => some (TEnv.get .here o.st.env).1
  | .error _ => none

/-- The notes of the surface run. -/
noncomputable def surf (X : XProg C0 G G) : Option Int := digits (X.runTop start)

/-- The notes of the lowered body's run, none where the lowering refuses. -/
noncomputable def low (X : XProg C0 G G) : Option Int :=
  match X.lowerLoops with
  | .ok s => digits (s.run start)
  | .error _ => none

/-- `low` with at most `n` turns of each loop, which the kernel evaluates. -/
def lowF (n : Nat) (X : XProg C0 G G) : Option Int :=
  match X.lowerLoops with
  | .ok s => digits (s.runF n start)
  | .error _ => none

theorem low_of_fuel {X : XProg C0 G G} {v : Int} (n : Nat) (h : lowF n X = some v) :
    low X = some v := by
  unfold lowF at h
  unfold low
  split at h
  · rename_i s hs
    rw [(Stmt.runF_approx n s start).eq fun he => by rw [he] at h; cases h] at h
    simpa only [hs] using h
  · cases h

/-- A loop done within `n` turns runs as with that fuel. -/
theorem run_fuel {α : Type} {f : α → TRes α} {c : α → TRes Bool} {σ : α} (n : Nat)
    (h : (TLoop.iterN f c n σ).isRight = true) : TLoop.run f c σ = TLoop.runF f c n σ := by
  unfold TLoop.runF
  split
  · rename_i hr; exact TLoop.run_of_iterN hr
  · rename_i hl; rw [hl] at h; cases h

-- Only the kernel evaluates a run: a check that fails stops at once, without unfolding it.
attribute [local irreducible] digits lowF TLoop.iterN

local infixr:60 " ;; " => XProg.cons

/-! ### The rules -/

/-- `for (; x < 100; note 9) { note 1; note 2; break; note 3; }  note 4;` -/
def forBreak : XProg C0 G G :=
  .loop .auto .nil (below 100) (note 1 ;; note 2 ;; .brk ;; note 3 ;; .nil) (step 9) ;;
    note 4 ;; .nil

/-- `break` ends the loop at once: neither the rest of the body nor the update runs, what the body
did before it is kept, and the statement after the loop runs next. -/
theorem break_ends_for :
    surf forBreak = some 124 ∧ low forBreak = some 124 := by
  refine ⟨?_, low_of_fuel 2 (by decide +kernel)⟩
  simp only [surf, forBreak, XProg.runTop, XProg.run, XStmt.run, XRun.seq, XRun.loop]
  rw [run_fuel 3 (by decide +kernel)]
  decide +kernel

/-- `for (; x < 100; note 9) { note 1; note 2; continue; note 3; }  note 4;` -/
def forContinue : XProg C0 G G :=
  .loop .auto .nil (below 100) (note 1 ;; note 2 ;; .cont ;; note 3 ;; .nil) (step 9) ;;
    note 4 ;; .nil

/-- `continue` skips the rest of the body and goes on at the update, then the condition; the loop
then ends normally. -/
theorem continue_runs_update :
    surf forContinue = some 1294 ∧ low forContinue = some 1294 := by
  refine ⟨?_, low_of_fuel 3 (by decide +kernel)⟩
  simp only [surf, forContinue, XProg.runTop, XProg.run, XStmt.run, XRun.seq, XRun.loop]
  rw [run_fuel 3 (by decide +kernel)]
  decide +kernel

/-- `for (; x < 100; note 9) { note 1; note 2; return; note 3; }  note 4;` -/
def forReturn : XProg C0 G G :=
  .loop .auto .nil (below 100) (note 1 ;; note 2 ;; .ret ;; note 3 ;; .nil) (step 9) ;;
    note 4 ;; .nil

/-- `return` in a loop ends the whole body, not only the loop: neither the update nor the statement
after the loop runs, and what ran before it is kept. -/
theorem return_leaves_body :
    surf forReturn = some 12 ∧ low forReturn = some 12 := by
  refine ⟨?_, low_of_fuel 2 (by decide +kernel)⟩
  simp only [surf, forReturn, XProg.runTop, XProg.run, XStmt.run, XRun.seq, XRun.loop]
  rw [run_fuel 3 (by decide +kernel)]
  decide +kernel

/-- `for (; (note 5, x < 100); note 9) { note 1; }  note 4;` -/
def forPlain : XProg C0 G G :=
  .loop .auto (step 5) (below 100) (note 1 ;; .nil) (step 9) ;;
    note 4 ;; .nil

/-- Each turn of a `for` runs the condition, the body, then the update; the effects of a condition
that fails are kept. -/
theorem for_order :
    surf forPlain = some 51954 ∧ low forPlain = some 51954 := by
  refine ⟨?_, low_of_fuel 3 (by decide +kernel)⟩
  simp only [surf, forPlain, XProg.runTop, XProg.run, XStmt.run, XRun.seq, XRun.loop]
  rw [run_fuel 4 (by decide +kernel)]
  decide +kernel

/-- `for (; true;) { if (x < 1) { { note 1; break; } }  note 2; }  note 3;` -/
def nested : XProg C0 G G :=
  .loop .auto .nil yes (.ite (below 1) (.block (note 1 ;; .brk ;; .nil) ;; .nil) .nil ;;
      note 2 ;; .nil) .nil ;;
    note 3 ;; .nil

/-- `break` inside a block inside an `if` ends the innermost loop, not only the block. -/
theorem break_through_scopes :
    surf nested = some 13 ∧ low nested = some 13 := by
  refine ⟨?_, low_of_fuel 2 (by decide +kernel)⟩
  simp only [surf, nested, XProg.runTop, XProg.run, XStmt.run, XRun.seq, XRun.loop]
  rw [run_fuel 3 (by decide +kernel)]
  decide +kernel

/-- `if (x < 1) { note 1; } else { note 2; }  if (x < 1) { note 3; } else { note 4; }` -/
def branches : XProg C0 G G :=
  .ite (below 1) (note 1 ;; .nil) (note 2 ;; .nil) ;;
    .ite (below 1) (note 3 ;; .nil) (note 4 ;; .nil) ;; .nil

/-- An `if` runs its first branch where the condition holds and `else` where it does not. -/
theorem if_takes_its_branch :
    surf branches = some 14 ∧ low branches = some 14 := by
  exact ⟨by decide +kernel, low_of_fuel 0 (by decide +kernel)⟩

/-- `{ note 1; return; }  note 2;` -/
def blockReturn : XProg C0 G G :=
  .block (note 1 ;; .ret ;; .nil) ;; note 2 ;; .nil

/-- `return` in a block outside every loop ends the whole body. -/
theorem return_leaves_block :
    surf blockReturn = some 1 ∧ low blockReturn = some 1 := by
  exact ⟨by decide +kernel, low_of_fuel 0 (by decide +kernel)⟩

/-- `do { note 1; } while ((note 5, x < 100));  note 4;` -/
def doPlain : XProg C0 G G :=
  .doWhile .auto (note 1 ;; .nil) (step 5) (below 100) ;; note 4 ;; .nil

/-- `do … while` runs its body before the condition, each turn, so at least once. -/
theorem do_while_order :
    surf doPlain = some 15154 ∧ low doPlain = some 15154 := by
  refine ⟨?_, low_of_fuel 3 (by decide +kernel)⟩
  simp only [surf, doPlain, XProg.runTop, XProg.run, XStmt.run, XRun.seq, XRun.doWhile]
  rw [run_fuel 4 (by decide +kernel)]
  decide +kernel

/-- `do { note 1; break; note 2; } while ((note 5, x < 100));  note 4;` -/
def doBreak : XProg C0 G G :=
  .doWhile .auto (note 1 ;; .brk ;; note 2 ;; .nil) (step 5) (below 100) ;; note 4 ;; .nil

/-- `break` in a `do … while` does not evaluate the condition. -/
theorem break_skips_do_condition :
    surf doBreak = some 14 ∧ low doBreak = some 14 := by
  refine ⟨?_, low_of_fuel 2 (by decide +kernel)⟩
  simp only [surf, doBreak, XProg.runTop, XProg.run, XStmt.run, XRun.seq, XRun.doWhile]
  rw [run_fuel 3 (by decide +kernel)]
  decide +kernel

/-- `do { note 1; continue; note 2; } while ((note 5, x < 100));  note 4;` -/
def doContinue : XProg C0 G G :=
  .doWhile .auto (note 1 ;; .cont ;; note 2 ;; .nil) (step 5) (below 100) ;; note 4 ;; .nil

/-- `continue` in a `do … while` goes on at the condition. -/
theorem continue_tests_do_condition :
    surf doContinue = some 15154 ∧ low doContinue = some 15154 := by
  refine ⟨?_, low_of_fuel 3 (by decide +kernel)⟩
  simp only [surf, doContinue, XProg.runTop, XProg.run, XStmt.run, XRun.seq, XRun.doWhile]
  rw [run_fuel 4 (by decide +kernel)]
  decide +kernel

/-! ### Outside every loop, and without a jump -/

/-- A `break` outside every loop, which Solidity refuses, ends the surface body where it stands, as
`XProg.runTop` says; the lowering refuses it (`SurfaceChecks.stray_refused`). -/
theorem stray_break_ends_body : surf (note 1 ;; .brk ;; note 2 ;; .nil) = some 1 := by
  decide +kernel

/-- A `continue` is allowed only in a loop: the lowering refuses a stray one. -/
theorem stray_continue_refused :
    (.cont ;; .nil : XProg C0 G G).lowerLoops = .error "continue outside a loop" := rfl

/-- After a statement that sets no flag the rest is not guarded: the second assignment is lowered to
an assignment, not to an `if`. -/
theorem plain_unguarded : ∃ (d : Stmt C0 G (.val .bool :: G)) (a : Stmt C0 _ (.val .bool :: G))
    (i : Idx (.val .bool :: G) (.val .uint)) (r : Val C0 (.val .bool :: G) .uint),
    (note 1 ;; note 2 ;; .nil : XProg C0 G G).lowerLoops =
      .ok (.block (.cons d (.cons a (.cons (.assignLocal i r) .nil)))) :=
  ⟨_, _, _, _, rfl⟩

/-! ### Axioms -/

/-- info: 'Solidity.MutationKillsSurfaceLoops.low_of_fuel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms low_of_fuel
/-- info: 'Solidity.MutationKillsSurfaceLoops.run_fuel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms run_fuel
/-- info: 'Solidity.MutationKillsSurfaceLoops.break_ends_for' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms break_ends_for
/-- info: 'Solidity.MutationKillsSurfaceLoops.continue_runs_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms continue_runs_update
/-- info: 'Solidity.MutationKillsSurfaceLoops.return_leaves_body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms return_leaves_body
/-- info: 'Solidity.MutationKillsSurfaceLoops.for_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms for_order
/-- info: 'Solidity.MutationKillsSurfaceLoops.break_through_scopes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms break_through_scopes
/-- info: 'Solidity.MutationKillsSurfaceLoops.if_takes_its_branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms if_takes_its_branch
/-- info: 'Solidity.MutationKillsSurfaceLoops.return_leaves_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms return_leaves_block
/-- info: 'Solidity.MutationKillsSurfaceLoops.do_while_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms do_while_order
/-- info: 'Solidity.MutationKillsSurfaceLoops.break_skips_do_condition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms break_skips_do_condition
/-- info: 'Solidity.MutationKillsSurfaceLoops.continue_tests_do_condition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms continue_tests_do_condition
/-- info: 'Solidity.MutationKillsSurfaceLoops.stray_break_ends_body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms stray_break_ends_body
/-- info: 'Solidity.MutationKillsSurfaceLoops.stray_continue_refused' depends on axioms: [propext] -/
#guard_msgs in #print axioms stray_continue_refused
/-- info: 'Solidity.MutationKillsSurfaceLoops.plain_unguarded' depends on axioms: [propext]
 -/
#guard_msgs in #print axioms plain_unguarded

end Solidity.MutationKillsSurfaceLoops

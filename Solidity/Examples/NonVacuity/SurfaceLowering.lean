import Solidity.Semantics.Surface.Checks
import Solidity.Semantics.Surface.RunFuel

/-!
# `LowerLoopsCorrect` says something about every surface form

Closed programs (no free local) over one state variable `uint n`, run from a
fixed `n`.  `Checked X a r` says that `X` lowers, so the premise of
`LowerLoopsCorrect` holds, and that the source and the lowered block both end
in `r`, written out.  `every_form` has such a program for each constructor of
`XStmt`; `Form` and `XStmt.form` list the constructors.  `empty_refuted`: with
the lowered block replaced by the empty one the statement is false.
`stray_excluded`: a stray `break` has no lowering, though its source run ends.

These are fixed programs, run with fuel in the kernel and carried to the typed
runs (`XProg.runTop_of_runTopF`, `Stmt.runF_approx`); `LowerLoopsCorrect` is
neither proved nor assumed.
-/

namespace Solidity.SurfaceNonVacuity

/-! ## The forms -/

/-- The constructors of `XStmt`. -/
inductive Form where
  | stmt | ite | block | loop | doWhile | brk | cont | ret
  deriving DecidableEq, Repr

variable {C : Contract}

mutual

/-- The constructors a surface statement uses, its own first. -/
def stmtForms : {Γ Γ' : Ctx} → XStmt C Γ Γ' → List Form
  | _, _, .stmt _ => [.stmt]
  | _, _, .ite _ thn els => .ite :: (progForms thn ++ progForms els)
  | _, _, .block body => .block :: progForms body
  | _, _, .loop _ _ _ body _ => .loop :: progForms body
  | _, _, .doWhile _ body _ _ => .doWhile :: progForms body
  | _, _, .brk => [.brk]
  | _, _, .cont => [.cont]
  | _, _, .ret => [.ret]

/-- The constructors the statements of a surface sequence use. -/
def progForms : {Γ Γ' : Ctx} → XProg C Γ Γ' → List Form
  | _, _, .nil => []
  | _, _, .cons s P => stmtForms s ++ progForms P

end

/-! ## The contract, its states and the checked runs -/

/-- `contract { uint n; }` -/
def Counter : Contract := {vars := [("n", .prim .uint)]}

/-- The state with `n = a`, no local and no memory. -/
def st (a : Int) (h : PrimTy.uint.inRange a = true := by decide) : State Counter [] :=
  { storage := .cons (.prim ⟨a, h⟩) .nil, H := [], heap := Heap.empty, env := () }

/-- A run that ends normally with `n = a`. -/
def ends (a : Int) (h : PrimTy.uint.inRange a = true := by decide) :
    TRes (Out Counter [] []) := .ok ⟨st a h, List.prefix_refl _⟩

/-- `X` lowers, and from `σ` its source run and its lowered block end in `r`. -/
def Checked {Δ : Ctx} (X : XProg Counter [] Δ) (σ : State Counter [])
    (r : TRes (Out Counter σ.H [])) : Prop :=
  ∃ s, X.lowerLoops = .ok s ∧ X.runTop σ = r ∧ s.run σ = r

/-- Runs with fuel 8 that do not say `diverge` check a program. -/
theorem Checked.of_fuel {Δ : Ctx} {X : XProg Counter [] Δ} {σ : State Counter []}
    {r : TRes (Out Counter σ.H [])} {s : Stmt Counter [] []} (hs : X.lowerLoops = .ok s)
    (hX : X.runTopF 8 σ = r) (hs' : s.runF 8 σ = r) (hr : r ≠ .error .diverge) :
    Checked X σ r :=
  ⟨s, hs, XProg.runTop_of_runTopF hX hr, ((Stmt.runF_approx 8 s σ).eq (hs' ▸ hr)).symm.trans hs'⟩

open Lean Meta Elab Tactic in
/-- Closes `a = b` by `Eq.refl a`, checked by the kernel only: the
elaborator's `rfl` does not finish on these runs. -/
local elab "kernel_rfl" : tactic => do
  let g ← getMainGoal
  let some (_, a, _) := (← instantiateMVars (← g.getType)).eq? | throwError "not an equation"
  g.assign (← mkEqRefl a)

/-- A program checked by running it and its lowering in the kernel. -/
local macro "checked" : term =>
  `(Checked.of_fuel rfl (by kernel_rfl) (by kernel_rfl) nofun)

/-! ## The programs -/

section Build

variable {Γ : Ctx}

/-- A literal. -/
def lit (a : Int) (h : PrimTy.uint.inRange a = true := by decide) : Val Counter Γ .uint :=
  .simple (.lit a h)

/-- The state variable `n`, read. -/
def n : Val Counter Γ .uint := .read (.root "n" rfl)

/-- `n = v;` -/
def setN (v : Val Counter Γ .uint) : XStmt Counter Γ Γ := .stmt (.assign (.root "n" rfl) (.val v))

/-- `n++;` -/
def incN : XStmt Counter Γ Γ := .stmt (.incDec .postInc rfl (.root "n" rfl))

/-- `a < b` -/
def lt (a b : Val Counter Γ .uint) : Val Counter Γ .bool := .binop .lt rfl rfl a b

/-- `a == b` -/
def eq (a b : Val Counter Γ .uint) : Val Counter Γ .bool := .binop .eqB rfl rfl a b

/-- Statements that declare nothing, then `P`. -/
def seq {Δ : Ctx} (ss : List (XStmt Counter Γ Γ)) (P : XProg Counter Γ Δ) : XProg Counter Γ Δ :=
  ss.foldr .cons P

/-- `if (c) s` -/
def when (c : Val Counter Γ .bool) (s : XStmt Counter Γ Γ) : XStmt Counter Γ Γ :=
  .ite c (seq [s] .nil) .nil

/-- `while (true) { … }` -/
def forever (body : List (XStmt Counter Γ Γ)) : XStmt Counter Γ Γ :=
  .loop .auto .nil (.simple (.bool true)) (seq body .nil) .nil

/-- `uint i = 0; for (; i < b; i++) { … }`, where `i` is the innermost local. -/
def countTo (b : Val Counter (.val .uint :: Γ) .uint)
    (body : List (XStmt Counter (.val .uint :: Γ) (.val .uint :: Γ))) :
    XProg Counter Γ (.val .uint :: Γ) :=
  .cons (.stmt (.declLocal .uint (.user "i") (some (lit 0))))
    (seq [.loop .auto .nil (lt (.simple (.local .here)) b) (seq body .nil)
      (.cons (.incDec .postInc rfl (.local .here)) .nil)] .nil)

end Build

/-- `n++;` -/
def stmtProg : XProg Counter [] [] := seq [incN] .nil

theorem stmtProg_checked : Checked stmtProg (st 4) (ends 5) := checked

/-- `if (n < 5) n++; else revert();  n++;` -/
def iteProg : XProg Counter [] [] :=
  seq [.ite (lt n (lit 5)) (seq [incN] .nil) (seq [.stmt .revert] .nil), incN] .nil

/-- The first branch, then the rest. -/
theorem iteProg_checked : Checked iteProg (st 4) (ends 6) := checked

/-- The second branch reverts. -/
theorem iteProg_reverts : Checked iteProg (st 5) (.error .revert) := checked

/-- `{ uint i = 7; n = i; }  n++;`: the block's local is gone after it. -/
def blockProg : XProg Counter [] [] :=
  seq [.block (.cons (.stmt (.declLocal .uint (.user "i") (some (lit 7))))
    (seq [setN (.simple (.local .here))] .nil)), incN] .nil

theorem blockProg_checked : Checked blockProg (st 0) (ends 8) := checked

/-- `uint i = 0; for (; i < 3; i++) { n = i; }`: the last turn has `i = 2`. -/
def loopProg : XProg Counter [] [.val .uint] := countTo (lit 3) [setN (.simple (.local .here))]

theorem loopProg_checked : Checked loopProg (st 9) (ends 2) := checked

/-- `do { n++; } while (n < 3);` -/
def doProg : XProg Counter [] [] :=
  seq [.doWhile .auto (seq [incN] .nil) .nil (lt n (lit 3))] .nil

theorem doProg_checked : Checked doProg (st 0) (ends 3) := checked

/-- The body runs once although the condition is false from the start. -/
theorem doProg_once : Checked doProg (st 5) (ends 6) := checked

/-- `while (true) { n++; if (n == 2) break; }  n++;`: the `break` goes on after
the loop. -/
def brkProg : XProg Counter [] [] := seq [forever [incN, when (eq n (lit 2)) .brk], incN] .nil

theorem brkProg_checked : Checked brkProg (st 0) (ends 3) := checked

/-- `uint i = 0; for (; i < 4; i++) { if (i == 2) continue; n++; }`: one turn
skips `n++` but not `i++`. -/
def contProg : XProg Counter [] [.val .uint] :=
  countTo (lit 4) [when (eq (.simple (.local .here)) (lit 2)) .cont, incN]

theorem contProg_checked : Checked contProg (st 0) (ends 3) := checked

/-- `while (true) { while (true) { n++; if (n == 2) return; } }  n = 9;`: the
`return` leaves both loops and skips `n = 9`. -/
def retProg : XProg Counter [] [] :=
  seq [forever [forever [incN, when (eq n (lit 2)) .ret]], setN (lit 9)] .nil

theorem retProg_checked : Checked retProg (st 0) (ends 2) := checked

/-- `while (true) { n++; if (n == 2) revert(); }` -/
def revertProg : XProg Counter [] [] :=
  seq [forever [incN, when (eq n (lit 2)) (.stmt .revert)]] .nil

theorem revertProg_checked : Checked revertProg (st 0) (.error .revert) := checked

/-- **Every constructor of `XStmt` is used by a closed program that lowers**, and
whose source and lowered runs end normally from a concrete `n = a` with a
different `n = b`. -/
theorem every_form (f : Form) : ∃ (Δ : Ctx) (X : XProg Counter [] Δ) (a b : Int)
    (ha : PrimTy.uint.inRange a = true) (hb : PrimTy.uint.inRange b = true),
    f ∈ progForms X ∧ a ≠ b ∧ Checked X (st a ha) (ends b hb) :=
  match f with
  | .stmt => ⟨_, stmtProg, 4, 5, rfl, rfl, by decide, by decide, stmtProg_checked⟩
  | .ite => ⟨_, iteProg, 4, 6, rfl, rfl, by decide, by decide, iteProg_checked⟩
  | .block => ⟨_, blockProg, 0, 8, rfl, rfl, by decide, by decide, blockProg_checked⟩
  | .loop => ⟨_, loopProg, 9, 2, rfl, rfl, by decide, by decide, loopProg_checked⟩
  | .doWhile => ⟨_, doProg, 0, 3, rfl, rfl, by decide, by decide, doProg_checked⟩
  | .brk => ⟨_, brkProg, 0, 3, rfl, rfl, by decide, by decide, brkProg_checked⟩
  | .cont => ⟨_, contProg, 0, 3, rfl, rfl, by decide, by decide, contProg_checked⟩
  | .ret => ⟨_, retProg, 0, 2, rfl, rfl, by decide, by decide, retProg_checked⟩

/-! ## The statement is not trivially true -/

/-- The value of `n` where a run ends normally. -/
def finalN {Γ : Ctx} {H : HTy} : TRes (Out Counter H Γ) → Option Int
  | .ok o => match o.st.storage with
    | .cons (.prim v) _ => some v.1
  | .error _ => none

/-- `retProg` lowers, but with the empty block in place of its lowering the
equality of `LowerLoopsCorrect` fails. -/
theorem retProg_empty_ne : (∃ s, retProg.lowerLoops = .ok s) ∧
    (Stmt.block .nil : Stmt Counter [] []).run (st 0) ≠ retProg.runTop (st 0) := by
  obtain ⟨s, hs, hX, _⟩ := retProg_checked
  refine ⟨⟨s, hs⟩, fun h => ?_⟩
  have h0 : finalN ((Stmt.block .nil : Stmt Counter [] []).run (st 0)) = some 0 := rfl
  rw [h, hX] at h0
  exact absurd h0 (by decide)

/-- **`LowerLoopsCorrect` with every lowered block replaced by the empty one is
false.** -/
theorem empty_refuted : ¬ ∀ (C : Contract) (Γ Δ : Ctx) (X : XProg C Γ Δ) (s : Stmt C Γ Γ)
    (σ : State C Γ), X.lowerLoops = .ok s → (Stmt.block .nil).run σ = X.runTop σ := fun h =>
  let ⟨⟨s, hs⟩, hne⟩ := retProg_empty_ne
  hne (h _ _ _ retProg s (st 0) hs)

/-! ## A stray `break` is excluded by the premise -/

/-- `while (true) { break; }  if (n < 5) break;  n++;`: the second `break` is
outside every loop. -/
def strayProg : XProg Counter [] [] :=
  seq [forever [.brk], when (lt n (lit 5)) .brk, incN] .nil

/-- **A stray `break` is refused**, so no block meets the premise of
`LowerLoopsCorrect`, here and for the lone `break` of `Surface/Checks.lean`. -/
theorem stray_excluded : strayProg.lowerLoops = .error "break outside a loop" ∧
    (∀ s, strayProg.lowerLoops ≠ .ok s) ∧
    ∀ s, (XProg.cons .brk .nil : XProg SurfaceChecks.C0 SurfaceChecks.G _).lowerLoops ≠ .ok s :=
  have h : strayProg.lowerLoops = .error "break outside a loop" := rfl
  ⟨h, fun _ hs => by simp [h] at hs, fun _ hs => by simp [SurfaceChecks.stray_refused] at hs⟩

/-- Its source run does end, at the stray `break`, before `n++`: only the premise
keeps it out. -/
theorem strayProg_runs : strayProg.runTop (st 0) = ends 0 :=
  XProg.runTop_of_runTopF (n := 8) (by kernel_rfl) nofun

/-! ## Axioms -/

/-- info: 'Solidity.SurfaceNonVacuity.every_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms every_form

/-- info: 'Solidity.SurfaceNonVacuity.iteProg_reverts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms iteProg_reverts

/-- info: 'Solidity.SurfaceNonVacuity.doProg_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms doProg_once

/-- info: 'Solidity.SurfaceNonVacuity.revertProg_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms revertProg_checked

/-- info: 'Solidity.SurfaceNonVacuity.empty_refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms empty_refuted

/-- info: 'Solidity.SurfaceNonVacuity.stray_excluded' depends on axioms: [propext] -/
#guard_msgs in
#print axioms stray_excluded

/-- info: 'Solidity.SurfaceNonVacuity.strayProg_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms strayProg_runs

end Solidity.SurfaceNonVacuity

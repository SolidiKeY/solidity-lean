import Solidity.Semantics.Surface.LowerCorrect.DoWhileSource

/-!
# Surface runs: congruence of statements and programs

Two sub-programs with equal runs from every state may replace each other: the
surface run (`XStmt.run`, `XProg.run`, `XProg.runTop`) stays the same.

* The locals pushed need no premise.  Runs can be equal only between programs
  of one type `XProg C Γ Γ'`, and that type fixes the pushed locals:
  `progExt_eq`.
* One constructor at a time: `stmt`, `ite`, `block`, `loop` (condition
  prefix, body and update), `doWhile` (body and condition prefix), `cons`; and
  `runTop`.  The two loops may also differ in their annotation, which the run
  does not read.
* Any number of replacements at any depth of the surface syntax: `StmtSwap`
  and `ProgSwap` relate programs that differ by such replacements,
  `StmtSwap.run_eq` and `ProgSwap.run_eq` give the equal runs,
  `ProgSwap.runTop_eq` the equal whole runs.  An intrinsic part (a statement,
  a condition prefix, an update) is replaced as a whole.

The conditions `c` are the same on both sides.  Nothing here is about the
lowering or the run with fuel (`Surface/RunFuel.lean`).
-/

namespace Solidity.SurfaceCongr

variable {C : Contract} {Γ Γ' Γ₁ Γ₂ Γc Γu : Ctx}

/-- **The type of a surface program fixes the locals it pushes.** -/
theorem progExt_eq (P Q : XProg C Γ Γ') : P.ext = Q.ext := Subsingleton.elim _ _

/-! ## One constructor -/

/-- An intrinsic statement replaced. -/
theorem stmt {s t : Stmt C Γ Γ'} (h : ∀ σ, s.run σ = t.run σ) (σ : State C Γ) :
    (XStmt.stmt s).run σ = (XStmt.stmt t).run σ :=
  congrArg (Except.map XOut.normal) (h σ)

/-- The branches of an `if` replaced. -/
theorem ite (c : Val C Γ .bool) {P P' : XProg C Γ Γ₁} {Q Q' : XProg C Γ Γ₂}
    (hP : ∀ σ, P.run σ = P'.run σ) (hQ : ∀ σ, Q.run σ = Q'.run σ) (σ : State C Γ) :
    (XStmt.ite c P Q).run σ = (XStmt.ite c P' Q').run σ := by
  simp only [XStmt.run, funext hP, funext hQ, progExt_eq P P', progExt_eq Q Q']

/-- The body of a block replaced. -/
theorem block {P Q : XProg C Γ Γ₁} (h : ∀ σ, P.run σ = Q.run σ) (σ : State C Γ) :
    (XStmt.block P).run σ = (XStmt.block Q).run σ := by
  simp only [XStmt.run, funext h, progExt_eq P Q]

/-- The condition prefix, the body and the update of a `for`/`while` replaced. -/
theorem loop (a a' : LoopAnn C Γ) {pre pre' : Prog C Γ Γc} (c : Val C Γc .bool)
    {P Q : XProg C Γ Γ₁} {u u' : Prog C Γ Γu} (hpre : ∀ σ, pre.run σ = pre'.run σ)
    (h : ∀ σ, P.run σ = Q.run σ) (hu : ∀ σ, u.run σ = u'.run σ) (σ : State C Γ) :
    (XStmt.loop a pre c P u).run σ = (XStmt.loop a' pre' c Q u').run σ := by
  have ep : pre.runR = pre'.runR := funext hpre
  have eu : u.runR = u'.runR := funext hu
  simp only [XStmt.run, ep, eu, funext h, progExt_eq P Q,
    Subsingleton.elim pre.ext pre'.ext, Subsingleton.elim u.ext u'.ext]

/-- The body and the condition prefix of a `do … while` replaced. -/
theorem doWhile (a a' : LoopAnn C Γ) {P Q : XProg C Γ Γ₁} {pre pre' : Prog C Γ Γc}
    (c : Val C Γc .bool) (h : ∀ σ, P.run σ = Q.run σ) (hpre : ∀ σ, pre.run σ = pre'.run σ)
    (σ : State C Γ) :
    (XStmt.doWhile a P pre c).run σ = (XStmt.doWhile a' Q pre' c).run σ := by
  have ep : pre.runR = pre'.runR := funext hpre
  simp only [XStmt.run, XRun.doWhile_congr h, ep, progExt_eq P Q,
    Subsingleton.elim pre.ext pre'.ext]

/-- The first statement and the rest of a sequence replaced. -/
theorem cons {s t : XStmt C Γ Γ₁} {P Q : XProg C Γ₁ Γ₂} (hs : ∀ σ, s.run σ = t.run σ)
    (h : ∀ σ, P.run σ = Q.run σ) (σ : State C Γ) :
    (XProg.cons s P).run σ = (XProg.cons t Q).run σ := by
  simp only [XProg.run, funext hs, funext h, Subsingleton.elim s.ext t.ext]

/-- A program replaced as a whole body; its run from this one state is enough. -/
theorem runTop {P Q : XProg C Γ Γ'} {σ : State C Γ} (h : P.run σ = Q.run σ) :
    P.runTop σ = Q.runTop σ := by
  simp only [XProg.runTop, h, progExt_eq P Q]

/-! ## Any depth -/

mutual

/-- Two statements that differ by replacing parts with equal runs. -/
inductive StmtSwap : {Γ Γ' : Ctx} → XStmt C Γ Γ' → XStmt C Γ Γ' → Prop where
  | run {Γ Γ' : Ctx} {s t : XStmt C Γ Γ'} (h : ∀ σ, s.run σ = t.run σ) : StmtSwap s t
  | ite {Γ Γ₁ Γ₂ : Ctx} (c : Val C Γ .bool) {P P' : XProg C Γ Γ₁} {Q Q' : XProg C Γ Γ₂}
      (hP : ProgSwap P P') (hQ : ProgSwap Q Q') : StmtSwap (.ite c P Q) (.ite c P' Q')
  | block {Γ Γ₁ : Ctx} {P Q : XProg C Γ Γ₁} (h : ProgSwap P Q) :
      StmtSwap (.block P) (.block Q)
  | loop {Γ Γc Γ₁ Γu : Ctx} (a a' : LoopAnn C Γ) {pre pre' : Prog C Γ Γc} (c : Val C Γc .bool)
      {P Q : XProg C Γ Γ₁} {u u' : Prog C Γ Γu} (hpre : ∀ σ, pre.run σ = pre'.run σ)
      (h : ProgSwap P Q) (hu : ∀ σ, u.run σ = u'.run σ) :
      StmtSwap (.loop a pre c P u) (.loop a' pre' c Q u')
  | doWhile {Γ Γ₁ Γc : Ctx} (a a' : LoopAnn C Γ) {P Q : XProg C Γ Γ₁} {pre pre' : Prog C Γ Γc}
      (c : Val C Γc .bool) (h : ProgSwap P Q) (hpre : ∀ σ, pre.run σ = pre'.run σ) :
      StmtSwap (.doWhile a P pre c) (.doWhile a' Q pre' c)

/-- Two programs that differ by replacing parts with equal runs. -/
inductive ProgSwap : {Γ Γ' : Ctx} → XProg C Γ Γ' → XProg C Γ Γ' → Prop where
  | run {Γ Γ' : Ctx} {P Q : XProg C Γ Γ'} (h : ∀ σ, P.run σ = Q.run σ) : ProgSwap P Q
  | cons {Γ Γ₁ Γ₂ : Ctx} {s t : XStmt C Γ Γ₁} {P Q : XProg C Γ₁ Γ₂}
      (hs : StmtSwap s t) (h : ProgSwap P Q) : ProgSwap (.cons s P) (.cons t Q)

end

mutual

/-- **Statements that differ by replacements have equal runs.** -/
theorem StmtSwap.run_eq : {Γ Γ' : Ctx} → {s t : XStmt C Γ Γ'} → StmtSwap s t →
    ∀ σ, s.run σ = t.run σ
  | _, _, _, _, .run h => h
  | _, _, _, _, .ite c hP hQ => SurfaceCongr.ite c hP.run_eq hQ.run_eq
  | _, _, _, _, .block h => SurfaceCongr.block h.run_eq
  | _, _, _, _, .loop a a' c hpre h hu => SurfaceCongr.loop a a' c hpre h.run_eq hu
  | _, _, _, _, .doWhile a a' c h hpre => SurfaceCongr.doWhile a a' c h.run_eq hpre

/-- **Programs that differ by replacements have equal runs.** -/
theorem ProgSwap.run_eq : {Γ Γ' : Ctx} → {P Q : XProg C Γ Γ'} → ProgSwap P Q →
    ∀ σ, P.run σ = Q.run σ
  | _, _, _, _, .run h => h
  | _, _, _, _, .cons hs h => SurfaceCongr.cons hs.run_eq h.run_eq

end

/-- **Programs that differ by replacements have equal whole runs.** -/
theorem ProgSwap.runTop_eq {P Q : XProg C Γ Γ'} (h : ProgSwap P Q) (σ : State C Γ) :
    P.runTop σ = Q.runTop σ :=
  runTop (h.run_eq σ)

/-! ## A checked instance -/

namespace Check

def C0 : Contract := {vars := []}

/-- `if (true) { break; } else {}`. -/
def brkIf : XStmt C0 Γ Γ := .ite (.simple (.bool true)) (.cons .brk .nil) .nil

/-- `while (c) { { s } }`. -/
def nested (c : Val C0 Γ .bool) (s : XStmt C0 Γ Γ) : XProg C0 Γ Γ :=
  .cons (.loop .auto .nil c (.cons (.block (.cons s .nil)) .nil) .nil) .nil

/-- `brkIf` ends as `break` does, from every state. -/
theorem brkIf_run (σ : State C0 Γ) : brkIf.run σ = (XStmt.brk : XStmt C0 Γ Γ).run σ := rfl

/-- `break` for `brkIf` inside a block inside a loop. -/
theorem nested_swap (c : Val C0 Γ .bool) : ProgSwap (nested c brkIf) (nested c .brk) :=
  .cons (.loop _ _ _ (fun _ => rfl)
    (.cons (.block (.cons (.run brkIf_run) (.run fun _ => rfl))) (.run fun _ => rfl))
    fun _ => rfl) (.run fun _ => rfl)

/-- The whole runs are equal, for any condition `c`. -/
theorem nested_runTop (c : Val C0 Γ .bool) (σ : State C0 Γ) :
    (nested c brkIf).runTop σ = (nested c .brk).runTop σ :=
  (nested_swap c).runTop_eq σ

end Check

end Solidity.SurfaceCongr

/-! ## Axioms -/

/-- info: 'Solidity.SurfaceCongr.progExt_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.SurfaceCongr.progExt_eq
/-- info: 'Solidity.SurfaceCongr.stmt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.SurfaceCongr.stmt
/-- info: 'Solidity.SurfaceCongr.ite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.SurfaceCongr.ite
/-- info: 'Solidity.SurfaceCongr.block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.SurfaceCongr.block
/-- info: 'Solidity.SurfaceCongr.loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.SurfaceCongr.loop
/-- info: 'Solidity.SurfaceCongr.doWhile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.SurfaceCongr.doWhile
/-- info: 'Solidity.SurfaceCongr.cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.SurfaceCongr.cons
/-- info: 'Solidity.SurfaceCongr.runTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.SurfaceCongr.runTop
/-- info: 'Solidity.SurfaceCongr.StmtSwap.run_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.SurfaceCongr.StmtSwap.run_eq
/-- info: 'Solidity.SurfaceCongr.ProgSwap.run_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.SurfaceCongr.ProgSwap.run_eq
/-- info: 'Solidity.SurfaceCongr.ProgSwap.runTop_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.SurfaceCongr.ProgSwap.runTop_eq
/-- info: 'Solidity.SurfaceCongr.Check.nested_runTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.SurfaceCongr.Check.nested_runTop

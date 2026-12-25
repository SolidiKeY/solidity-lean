import Solidity.Semantics.Surface.LowerCorrect.Relation
import Solidity.Semantics.Surface.LowerCorrect.Thinning

/-!
# The mutual induction of the surface loop lowering, at a whole body

**Conditional on the case hypotheses `LowerCases C`; no case is proved here.**
Step `ss4e-surface-lower-assembly` discharges them; until then
`LowerLoopsCorrect` stays open.

`LowerCorrect/Relation.lean` states one case for each constructor, from
`StmtOk`/`ProgOk` of the constructor's direct sub-programs, and does the
induction (`LowerCases.stmtOk`, `LowerCases.progOk`).  The cases, by constructor:

| constructor | case in `LowerCases` | hypotheses | step |
|---|---|---|---|
| `XStmt.stmt` | `stmts.stmt` | none | ss4b |
| `XStmt.ite` | `stmts.ite` | `ProgOk thn`, `ProgOk els` | ss4b |
| `XStmt.block` | `stmts.block` | `ProgOk body` | ss4b |
| `XStmt.brk`, `cont`, `ret` | `stmts.brk`, `cont`, `ret` | none | ss4b |
| `XProg.nil` | `seqs.nil` | none | ss4s |
| `XProg.cons` | `seqs.cons` | `StmtOk s`, `ProgOk P` | ss4s |
| `XStmt.loop` | `forLoop` | `ProgOk body` | ss4c |
| `XStmt.doWhile` | `doWhile` | `ProgOk body` | ss4d |

This file reads the induction's result at a whole body, lowered past the
`return` flag (`.drop .refl`, the flag at `.here`, no loop):

* `ProgOk.body_sim`, `LowerCases.body_sim`: the runs are in `Sim`, from the
  flag declared `false`;
* `ProgOk.body_runTop`, `LowerCases.body_runTop`: the lowered body's run, its
  locals popped and the flag dropped, is `XProg.runTop`.
-/

namespace Solidity.XLower

variable {C : Contract} {Γ Δ Γb : Ctx}

/-- **A whole body, in the form of the interface**: lowered past the `return`
flag, outside every loop, and run from the flag declared `false`, it is in
`Sim` with the surface body. -/
theorem ProgOk.body_sim {X : XProg C Γ Δ} (hX : ProgOk X)
    {body' : Prog C (.val .bool :: Γ) Γb}
    (hl : X.lower (.drop .refl) ⟨.here, none⟩ = .ok ⟨Γb, body'⟩) (σ : State C Γ) :
    Sim (.drop .refl) ⟨.here, none⟩ (.drop .refl) .refl (σ.push (t := .val .bool) false)
      (XRun.scope X.ext (X.run σ))
      ((body'.run (σ.push (t := .val .bool) false)).map (Out.drop body'.ext)) :=
  hX _ _ body' Flags.ok_start hl _ (Flags.at_start σ)

/-- **A whole body as `XProg.runTop`**: the lowered body's run, its locals
popped and the `return` flag dropped, is the surface body's. -/
theorem ProgOk.body_runTop {X : XProg C Γ Δ} (hX : ProgOk X)
    {body' : Prog C (.val .bool :: Γ) Γb}
    (hl : X.lower (.drop .refl) ⟨.here, none⟩ = .ok ⟨Γb, body'⟩) (σ : State C Γ) :
    (body'.run (σ.push (t := .val .bool) false)).map
      (fun o => (o.drop body'.ext).thin (.drop .refl)) =
      X.runTop σ := by
  have hsim := hX.body_sim hl σ
  unfold XProg.runTop
  revert hsim
  rcases X.run σ with e | (a | ⟨j, a⟩) <;>
    rcases body'.run (σ.push (t := .val .bool) false) with e' | b <;> intro hsim
  · exact congrArg _ (show e = e' from hsim).symm
  all_goals first | exact hsim.elim | exact congrArg Except.ok hsim.1.symm

/-- `ProgOk.body_sim` from the case hypotheses, for every body. -/
theorem LowerCases.body_sim (h : LowerCases C) (X : XProg C Γ Δ)
    {body' : Prog C (.val .bool :: Γ) Γb}
    (hl : X.lower (.drop .refl) ⟨.here, none⟩ = .ok ⟨Γb, body'⟩) (σ : State C Γ) :
    Sim (.drop .refl) ⟨.here, none⟩ (.drop .refl) .refl (σ.push (t := .val .bool) false)
      (XRun.scope X.ext (X.run σ))
      ((body'.run (σ.push (t := .val .bool) false)).map (Out.drop body'.ext)) :=
  (h.progOk X).body_sim hl σ

/-- `ProgOk.body_runTop` from the case hypotheses, for every body. -/
theorem LowerCases.body_runTop (h : LowerCases C) (X : XProg C Γ Δ)
    {body' : Prog C (.val .bool :: Γ) Γb}
    (hl : X.lower (.drop .refl) ⟨.here, none⟩ = .ok ⟨Γb, body'⟩) (σ : State C Γ) :
    (body'.run (σ.push (t := .val .bool) false)).map
      (fun o => (o.drop body'.ext).thin (.drop .refl)) =
      X.runTop σ :=
  (h.progOk X).body_runTop hl σ

end Solidity.XLower

/-! ## Axioms -/

/-- info: 'Solidity.XLower.LowerCases.stmtOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.LowerCases.stmtOk
/-- info: 'Solidity.XLower.LowerCases.progOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.LowerCases.progOk
/-- info: 'Solidity.XLower.ProgOk.body_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.ProgOk.body_sim
/-- info: 'Solidity.XLower.ProgOk.body_runTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.ProgOk.body_runTop
/-- info: 'Solidity.XLower.LowerCases.body_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.LowerCases.body_sim
/-- info: 'Solidity.XLower.LowerCases.body_runTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.LowerCases.body_runTop

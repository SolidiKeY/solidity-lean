import Solidity.Semantics.Surface.Lower
import Solidity.Semantics.Surface.LowerCorrect.Thinning

/-!
# The top level of the loop lowering: the `return`-flag block

`XProg.lowerLoops` puts the lowered body in one block under a `return` flag.
This file has that block's shape and run, and what is left to prove
`LowerLoopsCorrect`; it does not prove `LowerLoopsCorrect`.

* Shape: `XLower.topFlags`, `topBlock`, and the inversion
  `XProg.lowerLoops_eq_ok_iff`.
* The block's run: `XLower.topStart` (the flag declared `false`), `topExt` (the
  scope of the flag and the body's locals), `topBlock_run`, `topBlock_run_ok`,
  and `topBlock_run_error_iff` (every halt, `diverge` included).
* Restriction along `.drop .refl`: `topStart_thin`, `Out.drop_topExt`.
* The reduction: the hypothesis `LowerTopCorrect`, `lowerLoopsCorrect_of_top`,
  and its converse in `lowerLoopsCorrect_iff_top`.
* Instances, `TopCheck`: a body without a jump and one with a `return`.
-/

namespace Solidity

variable {C : Contract} {Γ Δ Γb : Ctx}

namespace XLower

/-! ## Shape -/

/-- The flags of a whole body: `return` is the local just declared; no loop. -/
def topFlags : Flags (.val .bool :: Γ) := ⟨.here, none⟩

/-- The `return` flag declared `false` around a lowered body. -/
def topBlock (body : Prog C (.val .bool :: Γ) Γb) : Stmt C Γ Γ :=
  .block (.cons (.declLocal .bool (.user "ret") (some (.simple (.bool false)))) body)

end XLower

open XLower

/-- **The top level inverted**: `lowerLoops` succeeds exactly when the body
lowers past the `return` flag, and gives the flag's block around it. -/
theorem XProg.lowerLoops_eq_ok_iff (X : XProg C Γ Δ) (s : Stmt C Γ Γ) :
    X.lowerLoops = .ok s ↔
      ∃ (Γb : Ctx) (body' : Prog C (.val .bool :: Γ) Γb),
        X.lower (.drop .refl) topFlags = .ok ⟨Γb, body'⟩ ∧ s = topBlock body' := by
  unfold XProg.lowerLoops
  change (X.lower (.drop .refl) topFlags >>= _) = _ ↔ _
  cases X.lower (.drop .refl) topFlags with
  | error => exact ⟨nofun, fun ⟨_, _, h, _⟩ => nomatch h⟩
  | ok b =>
    constructor
    · intro h
      exact ⟨b.1, b.2, rfl, (Except.ok.inj h).symm⟩
    · rintro ⟨_, _, h, rfl⟩
      cases h
      rfl

namespace XLower

/-! ## The block's run -/

/-- `σ` with the `return` flag declared, unset. -/
def topStart (σ : State C Γ) : State C (.val .bool :: Γ) := σ.push (t := .val .bool) false

/-- The scope of the `return` flag and of the body's locals `h`. -/
def topExt (h : Ext (.val .bool :: Γ) Γb) : Ext Γ Γb := (Ext.push .refl).trans h

/-- **The run of the block**: the body from the declared flag, its locals and
the flag popped at the end. -/
theorem topBlock_run (body : Prog C (.val .bool :: Γ) Γb) (σ : State C Γ) :
    (topBlock body).run σ = (body.run (topStart σ)).map (Out.drop (topExt body.ext)) := by
  change (TRun.seq _ body.runR σ).map (Out.drop (topExt body.ext)) = _
  refine congrArg _ ?_
  change (body.runR (topStart σ)).map _ = body.runR (topStart σ)
  cases body.runR (topStart σ) <;> rfl

/-- Where the body ends, the block ends there, the locals popped. -/
theorem topBlock_run_ok {body : Prog C (.val .bool :: Γ) Γb} {σ : State C Γ}
    {o : Out C σ.H Γb} (h : body.run (topStart σ) = .ok o) :
    (topBlock body).run σ = .ok (o.drop (topExt body.ext)) := by
  rw [topBlock_run, h]
  rfl

/-- The block halts exactly as the body halts, `diverge` included. -/
theorem topBlock_run_error_iff (body : Prog C (.val .bool :: Γ) Γb) (σ : State C Γ) (e : THalt) :
    (topBlock body).run σ = .error e ↔ body.run (topStart σ) = .error e := by
  rw [topBlock_run]
  cases body.run (topStart σ) with
  | error => exact ⟨fun h => congrArg _ (Except.error.inj h),
      fun h => congrArg _ (Except.error.inj h)⟩
  | ok => exact ⟨nofun, nofun⟩

/-! ## Restriction along `.drop .refl` -/

/-- The state with the flag declared restricts to the state before. -/
theorem topStart_thin (σ : State C Γ) : (topStart σ).thin (.drop .refl) = σ := rfl

end XLower

/-- **Popping is restricting**: popping the body's locals and the flag is
dropping the body's locals, then restricting past the flag. -/
theorem Out.drop_topExt {H : HTy} (h : Ext (.val .bool :: Γ) Γb) (o : Out C H Γb) :
    o.drop (topExt h) = (o.drop h).thin (.drop .refl) := by
  simp only [Out.drop, Out.thin, State.drop, State.thin, topExt, TEnv.drop_trans]
  rfl

/-! ## The reduction -/

/-- **What is left of `LowerLoopsCorrect`**: wherever a body lowers past the
`return` flag, the lowered body run from the unset flag, popped to the source's
locals, is the surface body's run.  A hypothesis here, not proved. -/
def LowerTopCorrect : Prop :=
  ∀ (C : Contract) (Γ Δ : Ctx) (X : XProg C Γ Δ) (Γb : Ctx)
    (body' : Prog C (.val .bool :: Γ) Γb),
    X.lower (.drop .refl) topFlags = .ok ⟨Γb, body'⟩ →
      ∀ σ : State C Γ,
        (body'.run (topStart σ)).map (Out.drop (topExt body'.ext)) = X.runTop σ

/-- **The reduction**: `LowerLoopsCorrect` follows from `LowerTopCorrect`. -/
theorem lowerLoopsCorrect_of_top (h : LowerTopCorrect) : LowerLoopsCorrect := by
  intro C Γ Δ X s σ hs
  obtain ⟨Γb, body', hb, rfl⟩ := (X.lowerLoops_eq_ok_iff s).1 hs
  exact (topBlock_run body' σ).trans (h C Γ Δ X Γb body' hb σ)

/-- The hypothesis asks no more than the goal: the two are equivalent. -/
theorem lowerLoopsCorrect_iff_top : LowerLoopsCorrect ↔ LowerTopCorrect :=
  ⟨fun h C Γ Δ X Γb body' hb σ => (topBlock_run body' σ).symm.trans
    (h C Γ Δ X _ σ ((X.lowerLoops_eq_ok_iff _).2 ⟨Γb, body', hb, rfl⟩)), lowerLoopsCorrect_of_top⟩

/-! ## Instances: a body without a jump, and one with a `return` -/

namespace TopCheck

def C0 : Contract := {vars := []}
abbrev G : Ctx := [.val .uint]

/-- `x = 7; uint y = 1;`, with no jump. -/
def plain : XProg C0 G (.val .uint :: G) :=
  .cons (.stmt (.assignLocal .here (.simple (.lit 7 rfl))))
    (.cons (.stmt (.declLocal .uint (.user "y") (some (.simple (.lit 1 rfl))))) .nil)

/-- `plain` lowered: `x` read past the flag. -/
def plainBody : Prog C0 (.val .bool :: G) (.val .uint :: .val .bool :: G) :=
  .cons (.assignLocal (.there .here) (.simple (.lit 7 rfl)))
    (.cons (.declLocal .uint (.user "y") (some (.simple (.lit 1 rfl)))) .nil)

/-- `x = 7; return; x = 9;` -/
def early : XProg C0 G G :=
  .cons (.stmt (.assignLocal .here (.simple (.lit 7 rfl))))
    (.cons .ret (.cons (.stmt (.assignLocal .here (.simple (.lit 9 rfl)))) .nil))

/-- `early` lowered: the flag set, the rest guarded by it. -/
def earlyBody : Prog C0 (.val .bool :: G) (.val .bool :: G) :=
  .cons (.assignLocal (.there .here) (.simple (.lit 7 rfl)))
    (.cons (set .here true)
      (guard topFlags (one (.assignLocal (.there .here) (.simple (.lit 9 rfl))))))

/-- The inversion's right side holds of `plain`, so it lowers to its block. -/
theorem plain_lowers : plain.lowerLoops = .ok (topBlock plainBody) :=
  (plain.lowerLoops_eq_ok_iff _).2 ⟨_, plainBody, rfl, rfl⟩

theorem early_lowers : early.lowerLoops = .ok (topBlock earlyBody) :=
  (early.lowerLoops_eq_ok_iff _).2 ⟨_, earlyBody, rfl, rfl⟩

/-- The block of `plain` ends with `x` 7, `y` and the flag popped. -/
theorem plain_runs (σ : State C0 G) : (topBlock plainBody).run σ =
    .ok ⟨σ.setLocal .here (⟨7, rfl⟩ : PrimTy.uint.Denote), List.prefix_refl _⟩ :=
  topBlock_run_ok (body := plainBody) (σ := σ)
    (o := ⟨((topStart σ).setLocal (.there .here) (⟨7, rfl⟩ : PrimTy.uint.Denote)).push
      (t := .val .uint) (⟨1, rfl⟩ : PrimTy.uint.Denote), List.prefix_refl _⟩) rfl

/-- The block of `early` ends with `x` 7: the assignment after `return` is
skipped, and the flag, set by then, is popped. -/
theorem early_runs (σ : State C0 G) : (topBlock earlyBody).run σ =
    .ok ⟨σ.setLocal .here (⟨7, rfl⟩ : PrimTy.uint.Denote), List.prefix_refl _⟩ :=
  topBlock_run_ok (body := earlyBody) (σ := σ)
    (o := ⟨((topStart σ).setLocal (.there .here) (⟨7, rfl⟩ : PrimTy.uint.Denote)).setLocal
      .here true, List.prefix_refl _⟩) rfl

/-- On both bodies the block runs as the surface body. -/
example (σ : State C0 G) : (topBlock plainBody).run σ = plain.runTop σ ∧
    (topBlock earlyBody).run σ = early.runTop σ :=
  ⟨(plain_runs σ).trans rfl, (early_runs σ).trans rfl⟩

end TopCheck

end Solidity

/-! ## Axioms -/

/-- info: 'Solidity.XProg.lowerLoops_eq_ok_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XProg.lowerLoops_eq_ok_iff
/-- info: 'Solidity.XLower.topBlock_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.topBlock_run
/-- info: 'Solidity.XLower.topBlock_run_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.topBlock_run_ok
/-- info: 'Solidity.XLower.topBlock_run_error_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.topBlock_run_error_iff
/-- info: 'Solidity.XLower.topStart_thin' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XLower.topStart_thin
/-- info: 'Solidity.Out.drop_topExt' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.Out.drop_topExt
/-- info: 'Solidity.lowerLoopsCorrect_of_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.lowerLoopsCorrect_of_top
/-- info: 'Solidity.lowerLoopsCorrect_iff_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.lowerLoopsCorrect_iff_top
/-- info: 'Solidity.TopCheck.plain_lowers' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.TopCheck.plain_lowers
/-- info: 'Solidity.TopCheck.early_lowers' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.TopCheck.early_lowers
/-- info: 'Solidity.TopCheck.plain_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.TopCheck.plain_runs
/-- info: 'Solidity.TopCheck.early_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.TopCheck.early_runs

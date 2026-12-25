import Solidity.Semantics.Surface.LowerCorrect.Flags.Hidden
import Solidity.Semantics.Surface.LowerCorrect.Relation
import Solidity.Semantics.Surface.LowerCorrect.StraightShape

/-!
# The lowering simulates the loop-free surface statements

The cases `StmtCases` of `LowerCorrect/Relation.lean`, from the shapes and
runs of `LowerCorrect/StraightShape.lean`:

* an intrinsic statement: `stmtOk_stmt`, over `Left.of_hides` (a run that
  does not change the hidden locals does not change the flags);
* the jumps: `stmtOk_brk`, `stmtOk_cont`, `stmtOk_ret`, each `StmtOkAt.jump`
  at the flag it sets;
* `if` and block, from the hypotheses `ProgOk` of their sub-programs:
  `stmtOk_ite`, `stmtOk_block`;
* bundled: `stmtCases`.

Sequences and loops are not here.
-/

namespace Solidity.XLower

variable {C : Contract} {Γ Γt : Ctx} {th : Thin Γ Γt} {f : Flags Γt} {σt : State C Γt}

/-! ## An intrinsic statement -/

/-- **A run that does not change the locals `th` drops does not change the
flags**, nor any other hidden Boolean local, read after the locals the run
pushed are popped. -/
theorem Left.of_hides (hf : f.Ok th) {c : Option Jump} (h : f.At c σt) {Γ' Γt' : Ctx}
    {e : Ext Γ Γ'} {e' : Ext Γt Γt'} {th' : Thin Γ' Γt'} (ho : Thin.Over e th e' th')
    {b : Out C σt.H Γt'} (hb : b.Hides th' (TEnv.off th σt.env)) :
    Left th f σt c (b.st.drop e') := by
  have hg : ∀ i, Hidden th i →
      (TEnv.get i (b.st.drop e').env : PrimTy.bool.Denote) = TEnv.get i σt.env :=
    fun i hi => (TEnv.get_ext_drop ..).symm.trans (hb.get_bool ho hi)
  exact
    { flags :=
        { ret := (hg _ (hf.hidden _ (.inl rfl))).trans h.ret
          loop := fun p hp =>
            ⟨(hg _ (hf.hidden _ (.inr ⟨p, hp, .inl rfl⟩))).trans (h.loop p hp).1,
              (hg _ (hf.hidden _ (.inr ⟨p, hp, .inr rfl⟩))).trans (h.loop p hp).2⟩
          top := h.top }
      keep := fun i hi _ => hg i hi }

/-- An intrinsic statement. -/
theorem stmtOk_stmt {Γ' : Ctx} (s : Stmt C Γ Γ') : StmtOk (.stmt s) := by
  intro Γt Γt' th f th' s' may hf hl
  cases Straight.lower_stmt.1 hl
  refine ⟨Stmt.wk_over th s, fun _ σ j o h => ?_, fun σt h => ?_⟩
  · cases hr : s.run σ with
    | error => rw [Straight.src_stmt_error hr] at h; cases h
    | ok => rw [Straight.src_stmt_ok hr] at h; cases h
  · obtain ⟨hrun, hhid⟩ := Stmt.run_thin s th σt
    rw [one_run]
    cases hr : (s.wk th).2.2.run σt with
    | error x =>
      simp only [Stmt.run] at hr
      rw [hr] at hrun
      rw [Straight.src_stmt_error (s := s) hrun.symm]
      exact .error x
    | ok b =>
      simp only [Stmt.run] at hr
      rw [hr] at hrun
      rw [Straight.src_stmt_ok (s := s) hrun.symm]
      exact .normal b (.of_hides hf h (Stmt.wk_over th s) (hhid b hr))

/-! ## The jumps -/

/-- **Setting the flag `i` simulates a jump**: the source pushes no local and
jumps with its state unchanged, and with `i` set the flags name the jump. -/
theorem StmtOkAt.jump (hf : f.Ok th) {s : XStmt C Γ Γ} {j : Jump} (hs : s.ext = .refl)
    (hrun : ∀ σ, s.run σ = .ok (.jump j ⟨σ, List.prefix_refl _⟩)) {i : Idx Γt (.val .bool)}
    (hi : f.Has i)
    (hj : ∀ σt : State C Γt, f.At none σt → f.At (some j) (σt.setLocal (t := .val .bool) i true)) :
    StmtOkAt s th f th (one (set i true)) true := by
  refine ⟨hs ▸ .refl th, nofun, fun σt h => ?_⟩
  obtain ⟨ht, _, hne⟩ := set_thin (hf.hidden i hi) true σt
  rw [hrun, Straight.set_run]
  refine ⟨?_, hj σt h, fun k _ hk => hne k fun e => hk (e ▸ hi)⟩
  show (⟨σt.thin th, _⟩ : Out C σt.H Γ) = ⟨(σt.setLocal (t := .val .bool) i true).thin th, _⟩
  simp only [ht]

/-- `break`. -/
theorem stmtOk_brk : StmtOk (.brk : XStmt C Γ Γ) := by
  intro Γt Γt' th f th' s' may hf hl
  obtain ⟨b, k, hp, hr⟩ := Straight.lower_brk.1 hl
  cases hr
  refine .jump hf rfl Straight.src_brk (.inr ⟨_, hp, .inl rfl⟩) fun σt h => ?_
  obtain ⟨hb, hne⟩ := get_set_flag b true σt
  refine ⟨(hne _ (hf.brk_ne_ret _ hp).symm).trans h.ret, fun p hp' => ?_, fun hn => ?_⟩
  · cases hp.symm.trans hp'
    exact ⟨hb, (hne _ (hf.brk_ne_cont _ hp).symm).trans (h.loop _ hp).2⟩
  · cases hp.symm.trans hn

/-- `continue`. -/
theorem stmtOk_cont : StmtOk (.cont : XStmt C Γ Γ) := by
  intro Γt Γt' th f th' s' may hf hl
  obtain ⟨b, k, hp, hr⟩ := Straight.lower_cont.1 hl
  cases hr
  refine .jump hf rfl Straight.src_cont (.inr ⟨_, hp, .inr rfl⟩) fun σt h => ?_
  obtain ⟨hk, hne⟩ := get_set_flag k true σt
  refine ⟨(hne _ (hf.cont_ne_ret _ hp).symm).trans h.ret, fun p hp' => ?_, fun hn => ?_⟩
  · cases hp.symm.trans hp'
    exact ⟨(hne _ (hf.brk_ne_cont _ hp)).trans (h.loop _ hp).1, hk⟩
  · cases hp.symm.trans hn

/-- `return`. -/
theorem stmtOk_ret : StmtOk (.ret : XStmt C Γ Γ) := by
  intro Γt Γt' th f th' s' may hf hl
  cases Straight.lower_ret.1 hl
  refine .jump hf rfl Straight.src_ret (.inl rfl) fun σt h => ?_
  obtain ⟨hr, hne⟩ := get_set_flag f.ret true σt
  exact ⟨hr, fun p hp => ⟨(hne _ (hf.brk_ne_ret _ hp)).trans (h.loop _ hp).1,
    (hne _ (hf.cont_ne_ret _ hp)).trans (h.loop _ hp).2⟩, fun _ => ⟨nofun, nofun⟩⟩

/-! ## Branches and blocks -/

/-- `if`, from its branches. -/
theorem stmtOk_ite {Γ₁ Γ₂ : Ctx} (c : Val C Γ .bool) (thn : XProg C Γ Γ₁) (els : XProg C Γ Γ₂)
    (ht : ProgOk thn) (he : ProgOk els) : StmtOk (.ite c thn els) := by
  intro Γt Γt' th f th' s' may hf hl
  obtain ⟨_, _, t, e, hlt, hle, hr⟩ := Straight.lower_ite.1 hl
  cases hr
  refine ⟨.refl th, nofun, fun σt h => ?_⟩
  have hc := Val.evalT_of_thin (σt := σt) (h := th) rfl c
  cases hv : c.evalT (σt.thin th) with
  | error x =>
    rw [Straight.src_ite_cond_error hv, Straight.ite_run_cond_error (hc.trans hv)]
    exact .error x
  | ok v =>
    rw [Straight.ite_run (hc.trans hv)]
    cases hb : boolT v with
    | true => rw [Straight.src_ite_thn hv hb]; exact ht th f t hf hlt σt h
    | false => rw [Straight.src_ite_els hv hb]; exact he th f e hf hle σt h

/-- A block, from its body. -/
theorem stmtOk_block {Γ₁ : Ctx} (body : XProg C Γ Γ₁) (hB : ProgOk body) :
    StmtOk (.block body) := by
  intro Γt Γt' th f th' s' may hf hl
  obtain ⟨_, B, hlB, hr⟩ := Straight.lower_block.1 hl
  cases hr
  refine ⟨.refl th, nofun, fun σt h => ?_⟩
  rw [Straight.src_block, Straight.block_run]
  exact hB th f B hf hlB σt h

/-- **The statements that are no loop.** -/
theorem stmtCases (C : Contract) : StmtCases C where
  stmt := stmtOk_stmt
  ite := stmtOk_ite
  block := stmtOk_block
  brk := @stmtOk_brk C
  cont := @stmtOk_cont C
  ret := @stmtOk_ret C

end Solidity.XLower

/-- info: 'Solidity.XLower.Left.of_hides' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XLower.Left.of_hides
/-- info: 'Solidity.XLower.StmtOkAt.jump' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.StmtOkAt.jump
/-- info: 'Solidity.XLower.stmtOk_stmt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.stmtOk_stmt
/-- info: 'Solidity.XLower.stmtOk_brk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.stmtOk_brk
/-- info: 'Solidity.XLower.stmtOk_cont' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.stmtOk_cont
/-- info: 'Solidity.XLower.stmtOk_ret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.stmtOk_ret
/-- info: 'Solidity.XLower.stmtOk_ite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.stmtOk_ite
/-- info: 'Solidity.XLower.stmtOk_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.stmtOk_block
/-- info: 'Solidity.XLower.stmtCases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.stmtCases

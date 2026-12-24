import Solidity.Semantics.Surface.LowerCorrect.Flags
import Solidity.Semantics.Surface.LowerCorrect.Thinning

/-!
# The hidden flags of a lowered loop

Flags that a thinning drops, all different (`XLower.Flags.Hidden`): the
outermost `return` (`Flags.hidden_top`), a loop's (`Hidden.inner`,
`go_hidden`), and past pushed locals (`Hidden.over`, `Hidden.ofExt`,
`Hidden.ofExt_ofExt`).  Setting one leaves the thinned state (`set_thin`);
weakened syntax leaves each of them (`Flags.Hidden.get_run`).
-/

namespace Solidity

variable {C : Contract}

/-- Dropped locals that agree along a grown heap read alike. -/
theorem TEnv.get_of_off {H H' : HTy} (e : H <+: H') {t : LTy} : {Γ Δ : Ctx} → (h : Thin Γ Δ) →
    (i : Idx Δ t) → h.Drops i → {d' : TEnv C H' Δ} → {d : TEnv C H Δ} →
    TEnv.off h d' = offWk e (TEnv.off h d) →
    TEnv.get i d' = LTy.TDenote.wk e t (TEnv.get i d)
  | _, _, .refl, i, hi, _, _, _ => absurd (Idx.wk_refl i) (hi i)
  | _, _, .keep _, .here, hi, _, _, _ => absurd rfl (hi .here)
  | _, _, .keep h, .there i, hi, _, _, ho =>
    get_of_off e h i (fun j hj => hi j.there (congrArg _ hj)) ho
  | _, _, .drop _, .here, _, _, _, ho => eq_of_heq (Sigma.mk.inj (List.cons.inj ho).1).2
  | _, _, .drop h, .there i, hi, _, _, ho =>
    get_of_off e h i (fun j hj => hi j (congrArg _ hj)) (List.cons.inj ho).2

/-- **A run that hides a Boolean local leaves it**, read past the locals the
run pushed. -/
theorem Out.Hides.get_bool {Γ Γ' Δ Δ' : Ctx} {e : Ext Γ Γ'} {h : Thin Γ Δ} {e' : Ext Δ Δ'}
    {h' : Thin Γ' Δ'} (ho : Thin.Over e h e' h') {i : Idx Δ (.val .bool)} (hi : h.Drops i)
    {σ : State C Δ} {b : Out C σ.H Δ'} (hb : b.Hides h' (TEnv.off h σ.env)) :
    TEnv.get (i.ext e') b.st.env = TEnv.get i σ.env := by
  rw [TEnv.get_ext_drop]
  exact TEnv.get_of_off b.ext h i hi (hb.drop ho)

theorem Thin.Drops.trans_ofExt {Γ Δ : Ctx} {h : Thin Γ Δ} {t : LTy} {i : Idx Δ t}
    (hi : h.Drops i) {Δ' : Ctx} (e : Ext Δ Δ') : (h.trans (Thin.ofExt e)).Drops (i.ext e) := by
  induction e with
  | refl => rw [Thin.ofExt, Thin.trans]; exact hi
  | push _ ih => rw [Thin.ofExt, Thin.trans]; exact ih.drop

namespace XLower

variable {Γ Δ : Ctx}

/-- **A hidden flag set**: it reads as set, and the thinned state and every
other flag are unchanged. -/
theorem set_thin {th : Thin Γ Δ} {i : Idx Δ (.val .bool)} (hi : th.Drops i) (b : Bool)
    (σ : State C Δ) :
    (σ.setLocal (t := .val .bool) i b).thin th = σ.thin th ∧
      TEnv.get i (σ.setLocal (t := .val .bool) i b).env = b ∧
      ∀ j : Idx Δ (.val .bool), j ≠ i →
        TEnv.get j (σ.setLocal (t := .val .bool) i b).env = TEnv.get j σ.env :=
  ⟨State.thin_setLocal hi σ b, get_set_flag i b σ⟩

/-- The flags of `f` are locals `th` drops, all different. -/
structure Flags.Hidden (th : Thin Γ Δ) (f : Flags Δ) : Prop where
  drops : ∀ i ∈ f.all, th.Drops i
  nodup : f.all.Nodup

/-- The `return` flag of `XProg.lowerLoops`. -/
theorem Flags.hidden_top : Flags.Hidden (.drop (.refl (Γ := Γ))) ⟨.here, none⟩ :=
  ⟨fun i hi => by cases List.mem_singleton.1 hi; exact .here _, by simp [Flags.all]⟩

namespace Flags.Hidden

variable {th : Thin Γ Δ} {f : Flags Δ}

private theorem ext_of (hf : f.Hidden th) {Γ' Δ' : Ctx} {th' : Thin Γ' Δ'} (e : Ext Δ Δ')
    (h : ∀ i : Idx Δ (.val .bool), th.Drops i → th'.Drops (i.ext e)) : (f.ext e).Hidden th' := by
  constructor
  · intro i hi
    rw [Flags.all_ext, List.mem_map] at hi
    obtain ⟨j, hj, rfl⟩ := hi
    exact h j (hf.drops j hj)
  · rw [Flags.all_ext]
    exact List.pairwise_map.2 (hf.nodup.imp fun hij => ext_ne hij e)

/-- After a weakened statement, whose scope both sides push. -/
theorem over (hf : f.Hidden th) {Γ' Δ' : Ctx} {e : Ext Γ Γ'} {e' : Ext Δ Δ'} {th' : Thin Γ' Δ'}
    (ho : Thin.Over e th e' th') : (f.ext e').Hidden th' :=
  hf.ext_of e' fun _ hi => hi.over ho

/-- Past locals only the target holds, as in a loop's body. -/
theorem ofExt (hf : f.Hidden th) {Δ' : Ctx} (e : Ext Δ Δ') :
    (f.ext e).Hidden (th.trans (Thin.ofExt e)) :=
  hf.ext_of e fun _ hi => hi.trans_ofExt e

/-- Past two such scopes, thinned at once: where a `for`'s update runs. -/
theorem ofExt_ofExt (hf : f.Hidden th) {Δ₁ Δ₂ : Ctx} (a : Ext Δ Δ₁) (b : Ext Δ₁ Δ₂) :
    ((f.ext a).ext b).Hidden (th.trans (Thin.ofExt (a.trans b))) :=
  Flags.ext_trans f a b ▸ hf.ofExt (a.trans b)

/-- A loop's own flags differ from the `return` flag. -/
theorem loop_ne (hf : f.Hidden th) {b k : Idx Δ (.val .bool)} (h : f.loop = some (b, k)) :
    b ≠ f.ret ∧ k ≠ f.ret ∧ b ≠ k := by
  have hn := hf.nodup
  simp only [Flags.all, h, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hn
  exact ⟨fun e => hn.1.1 e.symm, fun e => hn.1.2 e.symm, hn.2.1⟩

/-- The flags of a loop's body, given the enclosing `return`. -/
theorem inner (hf : f.Hidden th) : (inner f).Hidden (past th) := by
  constructor
  · intro i hi
    simp only [XLower.inner, Flags.all, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · exact (hf.drops _ (List.mem_cons_self ..)).drop.drop.drop
    · exact (Thin.Drops.here th).drop.drop
    · exact (Thin.Drops.here _).drop
  · simp [XLower.inner, Flags.all]

/-- **Weakened syntax leaves each flag**: after any run that hides what `th`
drops (`Stmt.run_thin`, `Prog.run_thin`), every flag holds what it held. -/
theorem get_run (hf : f.Hidden th) {Γ' Δ' : Ctx} {e : Ext Γ Γ'} {e' : Ext Δ Δ'} {th' : Thin Γ' Δ'}
    (ho : Thin.Over e th e' th') {σ : State C Δ} {b : Out C σ.H Δ'}
    (hb : b.Hides th' (TEnv.off th σ.env)) :
    ∀ j ∈ f.all, TEnv.get (j.ext e') b.st.env = TEnv.get j σ.env :=
  fun j hj => hb.get_bool ho (hf.drops j hj)

/-- So whether a flag is set is as before. -/
theorem up_run (hf : f.Hidden th) {Γ' Δ' : Ctx} {e : Ext Γ Γ'} {e' : Ext Δ Δ'} {th' : Thin Γ' Δ'}
    (ho : Thin.Over e th e' th') {σ : State C Δ} {b : Out C σ.H Δ'}
    (hb : b.Hides th' (TEnv.off th σ.env)) : (f.ext e').up b.st.env = f.up σ.env := by
  rw [Flags.up_ext]
  exact Flags.up_congr fun j hj => (TEnv.get_ext_drop ..).symm.trans (hf.get_run ho hb j hj)

end Flags.Hidden

/-- The `go` flag of a loop is hidden, and none of its body's flags. -/
theorem go_hidden (th : Thin Γ Δ) (f : Flags Δ) :
    (past th).Drops (go (Γ := Δ)) ∧ go ∉ (inner f).all :=
  ⟨.here _, by simp [XLower.inner, Flags.all, go]⟩

/-! ## An instance: the jumps of a loop's body -/

section Jumps

variable {th : Thin Γ Δ} {f : Flags Δ}

/-- `break;` in a loop's body, then its guarded rest: the rest is skipped,
whatever it is, the source's state is left, and `return` is as before. -/
example (hf : f.Hidden th) {Δ' : Ctx} (P : Prog C (loopCtx Δ) Δ') (σ : State C (loopCtx Δ)) :
    let b : Idx (loopCtx Δ) (.val .bool) := Idx.here.there.there
    let τ := σ.setLocal (t := .val .bool) b true
    ((one (set b true)).join (guard (inner f) P)).run σ = .ok ⟨τ, List.prefix_refl _⟩ ∧
      τ.thin (past th) = σ.thin (past th) ∧
      TEnv.get (inner f).ret τ.env = TEnv.get (inner f).ret σ.env := by
  intro b τ
  have hb : b ∈ (inner f).all := (Flags.loop_mem rfl).1
  have hs := set_thin (hf.inner.drops b hb) true σ
  refine ⟨?_, hs.1, hs.2.2 _ (by simp [XLower.inner, b])⟩
  rw [join_guard_run _ _ ((one_run _ σ).trans (set_run b true σ)), up_set hb]
  rfl

/-- An inner loop's `break;` leaves the enclosing loop's flags. -/
example (hf : f.Hidden th) {b k : Idx Δ (.val .bool)} (h : f.loop = some (b, k))
    (σ : State C (loopCtx Δ)) :
    let τ := σ.setLocal (t := .val .bool) Idx.here.there.there true
    TEnv.get b.there.there.there τ.env = TEnv.get b.there.there.there σ.env ∧
      TEnv.get k.there.there.there τ.env = TEnv.get k.there.there.there σ.env :=
  have hi : Idx.here.there.there ∈ (inner f).all := (Flags.loop_mem rfl).1
  have hs := (set_thin (hf.inner.drops _ hi) true σ).2.2
  have hn := hf.loop_ne h
  ⟨hs _ fun e => not_mem_inner hn.1 (e ▸ hi), hs _ fun e => not_mem_inner hn.2.1 (e ▸ hi)⟩

end Jumps

end XLower

end Solidity

/-- info: 'Solidity.Out.Hides.get_bool' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.Out.Hides.get_bool
/-- info: 'Solidity.XLower.set_thin' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XLower.set_thin
/-- info: 'Solidity.XLower.Flags.hidden_top' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XLower.Flags.hidden_top
/-- info: 'Solidity.XLower.Flags.Hidden.inner' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XLower.Flags.Hidden.inner
/-- info: 'Solidity.XLower.Flags.Hidden.over' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.Flags.Hidden.over
/-- info: 'Solidity.XLower.Flags.Hidden.ofExt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.Flags.Hidden.ofExt
/-- info: 'Solidity.XLower.Flags.Hidden.up_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.Flags.Hidden.up_run
/-- info: 'Solidity.XLower.go_hidden' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XLower.go_hidden
/-- info: 'Solidity.XLower.Flags.Hidden.ofExt_ofExt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.Flags.Hidden.ofExt_ofExt
/-- info: 'Solidity.XLower.Flags.Hidden.loop_ne' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XLower.Flags.Hidden.loop_ne
/-- info: 'Solidity.XLower.Flags.Hidden.get_run' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XLower.Flags.Hidden.get_run

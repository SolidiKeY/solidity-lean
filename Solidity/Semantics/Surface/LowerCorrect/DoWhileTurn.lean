import Solidity.Semantics.Surface.LowerCorrect.DoWhileTarget
import Solidity.Semantics.Surface.LowerCorrect.Flags.Hidden
import Solidity.Semantics.Surface.LowerCorrect.TurnMatch

/-!
# One turn of a lowered `do … while`: thinned state and flags

What an iteration of the lowered loop (`DoWhile.weakIter`: `DoWhile.iter`
around an arbitrary lowered body, with the source's prefix and condition
weakened) does to the thinned state and to the flags, once its body has ended.
The outcome of the body is a hypothesis; the surface run of the body and of
the loop is not treated here.

* **After the body.**  `goes_eval`, `goes_true`, `goes_false`: the condition
  `goes` at the state `resume`.  Clearing `continue` leaves the thinned state
  (`resume_thin`) and every other flag (`resume_get`).  `thin_body`: the
  thinning past the body's locals is that of the state with them popped.
* **Neither flag set.**  `turn_again_rel`: the turn is `XRun.cond`, the
  source's prefix and condition, from the thinned state of the body's end:
  the same halts, else `go` its value and the flags clear.
* **`break` or `return` set.**  `turn_stop_rel`: `go` is cleared, the thinned
  state is that of the body's end, and both flags are kept.
* **The first state.**  `enter_thin`, `enter_up`, `enter_get`, beside
  `enter_flags` of `DoWhileTarget.lean`.

`TurnEnd` is what the two turn lemmas share; its `keep` covers every hidden
flag but `go` and `continue`, those of enclosing loops included.  The turn
lemmas carry the heap grown since the loop started and are stated with
`TRes.Rel`, as the body hypothesis of `TLoop.run_rel`.  The last section uses
`turn_again_rel` there for a loop with an empty body, and `turn_stop_rel` for
one turn of `do { break; } while (c)`.
-/

namespace Solidity.XLower.DoWhile

variable {C : Contract} {Γs Γc Γ Γ₁ : Ctx} {H : HTy}

/-- The loop's `break` flag. -/
abbrev brk : Idx (loopCtx Γ) (.val .bool) := .there (.there .here)

/-- The loop's `continue` flag. -/
abbrev cnt : Idx (loopCtx Γ) (.val .bool) := .there .here

/-- The thinning past the flags and the body's locals `hb`. -/
abbrev pastBody (th : Thin Γs Γ) (hb : Ext (loopCtx Γ) Γ₁) : Thin Γs Γ₁ :=
  (past th).trans (Thin.ofExt hb)

/-- The iteration of `lowered`: the source's prefix and condition weakened
past the flags and the body's locals. -/
abbrev weakIter (th : Thin Γs Γ) (f : Flags Γ) (body : Prog C (loopCtx Γ) Γ₁)
    (pre : Prog C Γs Γc) (c : Val C Γc .bool) : Prog C (loopCtx Γ) Γ₁ :=
  iter f body (pre.wk (pastBody th body.ext)).2.2 (c.wk (pre.wk (pastBody th body.ext)).2.1)

/-! ## After the body -/

section AfterBody

variable (f : Flags Γ) (hb : Ext (loopCtx Γ) Γ₁) (τ : State C Γ₁)

/-- Clearing `continue`: it reads as clear, and every other flag as before. -/
theorem resume_get :
    TEnv.get (cnt.ext hb) (resume hb τ).env = false ∧
      ∀ i : Idx (loopCtx Γ) (.val .bool), i ≠ cnt →
        TEnv.get (i.ext hb) (resume hb τ).env = TEnv.get (i.ext hb) τ.env :=
  have h := get_set_flag (cnt.ext hb) false τ
  ⟨h.1, fun _ hi => h.2 _ (ext_ne hi hb)⟩

/-- **Clearing `continue` leaves the thinned state.** -/
theorem resume_thin (th : Thin Γs Γ) :
    (resume hb τ).thin (pastBody th hb) = τ.thin (pastBody th hb) :=
  State.thin_setLocal (((Thin.Drops.here _).drop : (past th).Drops cnt).trans_ofExt hb) τ _

/-- **The condition `goes` after the body**, `continue` cleared: neither
`return` nor `break` is set.  It never halts. -/
theorem goes_eval : (goes f hb).evalT (resume hb τ) =
    .ok (!boolT (TEnv.get ((inner f).ret.ext hb) τ.env) &&
      !boolT (TEnv.get (brk.ext hb) τ.env)) := by
  have h := (resume_get hb τ).2
  rw [goOn_eval, h _ (by simp [XLower.inner]), h _ (by simp)]

variable {f hb τ}

theorem goes_true (hr : TEnv.get ((inner f).ret.ext hb) τ.env = false)
    (hk : TEnv.get (brk.ext hb) τ.env = false) :
    (goes f hb).evalT (resume hb τ) = .ok true := by
  rw [goes_eval, hr, hk]
  rfl

theorem goes_false (h : TEnv.get ((inner f).ret.ext hb) τ.env = true ∨
      TEnv.get (brk.ext hb) τ.env = true) :
    (goes f hb).evalT (resume hb τ) = .ok false := by
  rw [goes_eval]
  rcases h with h | h <;> rw [h]
  · rfl
  · exact congrArg _ (Bool.and_false _)

end AfterBody

/-- The body's end, thinned past its locals, is its thinned state with them
popped. -/
theorem thin_body (th : Thin Γs Γ) (hb : Ext (loopCtx Γ) Γ₁) (o : Out C H Γ₁) :
    o.thin (pastBody th hb) = (o.drop hb).thin (past th) := by
  simp only [Out.thin, Out.drop, State.thin_trans_ofExt]

/-! ## The end of a turn -/

/-- How a turn ends in `r` when its body, with locals `hb`, ended in `τ`: the
thinned outcome and `go` are `x`, `continue` is clear, and every other hidden
flag holds what it held in `τ`. -/
structure TurnEnd (th : Thin Γs Γ) (hb : Ext (loopCtx Γ) Γ₁) (τ : State C Γ₁)
    (x : Out C H Γs × Bool) (r : Out C H (loopCtx Γ)) : Prop where
  thin : r.thin (past th) = x.1
  go : TEnv.get go r.st.env = x.2
  cnt : TEnv.get cnt r.st.env = false
  keep : ∀ i : Idx (loopCtx Γ) (.val .bool), (past th).Drops i → i ≠ XLower.go → i ≠ DoWhile.cnt →
    TEnv.get i r.st.env = TEnv.get (i.ext hb) τ.env

namespace TurnEnd

variable {th : Thin Γs Γ} {f : Flags Γ} {hb : Ext (loopCtx Γ) Γ₁} {τ : State C Γ₁}
  {x : Out C H Γs × Bool} {r : Out C H (loopCtx Γ)}

/-- `return` and `break` hold what they held after the body. -/
theorem kept (h : TurnEnd th hb τ x r) (hf : f.Hidden th) :
    TEnv.get (inner f).ret r.st.env = TEnv.get ((inner f).ret.ext hb) τ.env ∧
      TEnv.get brk r.st.env = TEnv.get (brk.ext hb) τ.env :=
  ⟨h.keep _ (hf.inner.drops _ (Flags.ret_mem _)) (by simp [XLower.inner, XLower.go])
      (by simp [XLower.inner]),
    h.keep _ (hf.inner.drops _ (Flags.loop_mem rfl).1) (by simp [XLower.go]) (by simp)⟩

/-- No flag of the loop is set, when the body left `return` and `break` clear. -/
theorem up (h : TurnEnd th hb τ x r) (hf : f.Hidden th)
    (hr : TEnv.get ((inner f).ret.ext hb) τ.env = false)
    (hk : TEnv.get (brk.ext hb) τ.env = false) : (inner f).up r.st.env = false := by
  have hx := h.kept hf
  simp only [Flags.up, Flags.all, XLower.inner, List.any, Bool.or_false, Bool.or_eq_false_iff]
  exact ⟨hx.1.trans hr, hx.2.trans hk, h.cnt⟩

end TurnEnd

private theorem mk_congr {σ σ' : State C Γs} (h : σ = σ') (e : H <+: σ.H) (e' : H <+: σ'.H) :
    (⟨σ, e⟩ : Out C H Γs) = ⟨σ', e'⟩ := by
  subst h
  rfl

/-- The end of a turn, from the state `υ` before `go` is set: it holds the
flags `resume` left and thins to `x`. -/
private theorem turnEnd_of {th : Thin Γs Γ} {hb : Ext (loopCtx Γ) Γ₁} {τ : State C Γ₁}
    {a : Out C H Γs} (v : Bool) (υ : State C (loopCtx Γ)) (e : H <+: υ.H)
    (ht : Out.thin (past th) ⟨υ, e⟩ = a)
    (hg : ∀ i : Idx (loopCtx Γ) (.val .bool), (past th).Drops i →
      TEnv.get i υ.env = TEnv.get (i.ext hb) (resume hb τ).env) :
    TurnEnd th hb τ (a, v) ⟨υ.setLocal (t := .val .bool) go v, e⟩ := by
  have hs := set_thin (Thin.Drops.here (th.drop.drop) : (past th).Drops go) v υ
  have hr := resume_get hb τ
  refine ⟨(mk_congr hs.1 _ _).trans ht, hs.2.1, ?_, fun i hi hg' hc => ?_⟩
  · exact (hs.2.2 _ (by simp)).trans ((hg _ (Thin.Drops.here _).drop).trans hr.1)
  · exact (hs.2.2 _ hg').trans ((hg _ hi).trans (hr.2 _ hc))

section Turn

variable {th : Thin Γs Γ} {f : Flags Γ} {body : Prog C (loopCtx Γ) Γ₁} {b : Out C H (loopCtx Γ)}
  {o : Out C b.st.H Γ₁} {a : Out C H Γs}

/-- `XRun.cond` with the heap growth taken before the condition. -/
private theorem cond_cat (hc : Ext Γs Γc) (P : TStep C Γs Γc) (c : Val C Γc .bool)
    (a : Out C H Γs) : XRun.cond hc P c a =
      ((P a.st).map (Out.cat a)) >>= fun q => (c.evalT q.st).map fun v => (q.drop hc, boolT v) := by
  simp only [XRun.cond, bind, Except.bind]
  cases P a.st with
  | error => rfl
  | ok q =>
    simp only [Except.map, Out.cat]
    cases c.evalT q.st <;> rfl

/-- **A turn whose body leaves `return` and `break` clear** (`continue` may
be set), its body's end thinned being `a`: it halts as the source's prefix and
condition halt from `a`; else `go` is the condition's value, the flags are
clear, and the thinned state is the source's after the prefix, all locals
popped. -/
theorem turn_again_rel (hf : f.Hidden th) (pre : Prog C Γs Γc) (c : Val C Γc .bool)
    (h : body.run b.st = .ok o) (ha : (b.cat o).thin (pastBody th body.ext) = a)
    (hr : TEnv.get ((inner f).ret.ext body.ext) o.st.env = false)
    (hk : TEnv.get (brk.ext body.ext) o.st.env = false) :
    TRes.Rel (fun x r => TurnEnd th body.ext o.st x r ∧ (inner f).up r.st.env = false)
      (XRun.cond pre.ext pre.runR c a)
      ((turn (weakIter th f body pre c) b.st).map (Out.cat b)) := by
  have hg := goes_true hr hk
  have hw := Prog.run_thin pre (pastBody th body.ext)
  have ho := Prog.wk_over pre (pastBody th body.ext)
  have hq := hw.cat (b := (⟨resume body.ext o.st, (b.cat o).ext⟩ : Out C H Γ₁)) (a := a)
    (by rw [← ha]; simp only [Out.thin, resume_thin]; rfl)
  rw [cond_cat]
  erw [← hq]
  cases hp : (pre.wk (pastBody th body.ext)).2.2.run (resume body.ext o.st) with
  | error e =>
    rw [turn_pre_error h hg hp]
    simp only [Prog.run] at hp
    rw [hp]
    rfl
  | ok o' =>
    have hv := Val.evalT_of_thin (h := (pre.wk (pastBody th body.ext)).2.1) (σt := o'.st) rfl c
    have hh := (hw (resume body.ext o.st)).2 o' hp
    cases hc : (c.wk (pre.wk (pastBody th body.ext)).2.1).evalT o'.st with
    | error e =>
      rw [turn_cond_error h hg hp hc]
      simp only [Prog.run] at hp
      rw [hp]
      show TRes.Rel _ (Except.map _ (c.evalT (o'.st.thin _))) _
      rw [← hv, hc]
      rfl
    | ok w =>
      rw [turn_again h hg hp hc]
      simp only [Prog.run] at hp
      rw [hp]
      show TRes.Rel _ (Except.map _ (c.evalT (o'.st.thin _))) _
      rw [← hv, hc]
      have ht : TurnEnd th body.ext o.st _ _ :=
        turnEnd_of (th := th) (hb := body.ext) (τ := o.st) (H := H) w
          ((o'.st.drop (pre.wk (pastBody th body.ext)).2.2.ext).drop body.ext)
          ((b.cat o).ext.trans o'.ext) rfl fun i hi => by
            refine (TEnv.get_ext_drop ..).symm.trans ((TEnv.get_ext_drop ..).symm.trans ?_)
            exact hh.get_bool ho (hi.trans_ofExt body.ext)
      refine ⟨⟨ht.thin.trans ?_, ht.go, ht.cnt, ht.keep⟩, ht.up hf hr hk⟩
      show Out.thin (past th) ⟨State.drop _ (State.drop _ o'.st), _⟩ = _
      simp only [Out.thin, ← State.thin_trans_ofExt, State.thin_drop ho]
      rfl

/-- **A turn whose body leaves `return` or `break` set** ends there: neither
the prefix nor the condition runs, `go` and `continue` are cleared, `return`
and `break` are kept, and the thinned state is that of the body's end, its
locals popped. -/
theorem turn_stop_rel (hf : f.Hidden th) (pre : Prog C Γs Γc) (c : Val C Γc .bool)
    (h : body.run b.st = .ok o) (ha : (b.cat o).thin (pastBody th body.ext) = a)
    (hs : TEnv.get ((inner f).ret.ext body.ext) o.st.env = true ∨
      TEnv.get (brk.ext body.ext) o.st.env = true) :
    TRes.Rel (fun x r => TurnEnd th body.ext o.st x r ∧
        TEnv.get (inner f).ret r.st.env = TEnv.get ((inner f).ret.ext body.ext) o.st.env ∧
        TEnv.get brk r.st.env = TEnv.get (brk.ext body.ext) o.st.env)
      (.ok (a, false)) ((turn (weakIter th f body pre c) b.st).map (Out.cat b)) := by
  rw [turn_stop h (goes_false hs)]
  have ht : TurnEnd th body.ext o.st (a, false) _ :=
    turnEnd_of false ((resume body.ext o.st).drop body.ext) (b.cat o).ext
      (by
        rw [← ha]
        simp only [Out.thin, ← State.thin_trans_ofExt, resume_thin]
        rfl)
      fun i _ => (TEnv.get_ext_drop ..).symm
  exact ⟨ht, ht.kept hf⟩

end Turn

/-! ## The first state -/

section Enter

variable (th : Thin Γs Γ) (f : Flags Γ) (σ : State C Γ)

/-- The declared flags are hidden: the loop starts in the thinned state, the
heap grown so far carried. -/
theorem enter_thin (e : H <+: σ.H) :
    Out.thin (past th) (⟨enter σ, e⟩ : Out C H (loopCtx Γ)) = Out.thin th ⟨σ, e⟩ := rfl

/-- At the start a flag of the loop is set exactly when `return` is
(`enter_flags`: `break` and `continue` are clear). -/
theorem enter_up : (inner f).up (enter σ).env = boolT (TEnv.get f.ret σ.env) := by
  simp only [Flags.up, Flags.all, XLower.inner, List.any]
  exact Bool.or_false _

/-- `go` is set, and the enclosing flags are as before. -/
theorem enter_get : TEnv.get go (enter σ).env = true ∧
    ∀ i : Idx Γ (.val .bool), TEnv.get i.there.there.there (enter σ).env = TEnv.get i σ.env :=
  ⟨rfl, fun _ => rfl⟩

end Enter

/-! ## Instances -/

variable {th : Thin Γs Γ} {f : Flags Γ}

private theorem rel_mono {α β : Type} {S S' : α → β → Prop} (h : ∀ a b, S a b → S' a b) :
    {x : TRes α} → {y : TRes β} → TRes.Rel S x y → TRes.Rel S' x y
  | .ok _, .ok _, hs => h _ _ hs
  | .error _, .error _, hs => hs

/-- `turn_again_rel` in `TLoop.run_rel`: with an empty body and the `return`
flag clear at the start, the lowered loop halts as the source's prefix and condition repeated, `diverge` included, or
ends in its state, thinned, with the flags clear. -/
example (hf : f.Hidden th) (pre : Prog C Γs Γc) (c : Val C Γc .bool) (σ : State C Γ)
    (h : TEnv.get f.ret σ.env = false) :
    TRes.Rel (fun x r => r.thin (past th) = x.1 ∧ (inner f).up r.st.env = false)
      (TLoop.run (fun x : Out C σ.H Γs × Bool => XRun.cond pre.ext pre.runR c x.1)
        (fun x => .ok x.2) (⟨σ.thin th, List.prefix_refl _⟩, true))
      (loopRun (weakIter th f .nil pre c) σ) := by
  refine TLoop.run_rel (R := fun x r => r.thin (past th) = x.1 ∧ TEnv.get go r.st.env = x.2 ∧
    (inner f).up r.st.env = false) (fun _ _ hR => congrArg Except.ok hR.2.1.symm)
    (fun x b hR _ => ?_) (fun _ _ hR _ => ⟨hR.1, hR.2.2⟩) ⟨rfl, rfl, (enter_up f σ).trans h⟩
  have hu := hR.2.2
  simp only [Flags.up, Flags.all, XLower.inner, List.any, Bool.or_false,
    Bool.or_eq_false_iff] at hu
  exact rel_mono (fun _ _ ht => ⟨ht.1.thin, ht.1.go, ht.2⟩)
    (turn_again_rel (body := .nil) (b := b) (o := ⟨b.st, List.prefix_refl _⟩) hf pre c rfl
      hR.1 hu.1 hu.2.1)

/-- `do { break; } while (c)`: whatever the prefix and condition, a turn ends,
with `go` cleared, `break` set and the source's state left. -/
example (hf : f.Hidden th) (pre : Prog C Γs Γc) (c : Val C Γc .bool) (τ : State C (loopCtx Γ)) :
    ∃ r, turn (weakIter th f (one (set brk true)) pre c) τ = .ok r ∧
      r.thin (past th) = ⟨τ.thin (past th), List.prefix_refl _⟩ ∧
      TEnv.get go r.st.env = false ∧ TEnv.get brk r.st.env = true := by
  have hs := set_thin (hf.inner.drops _ (Flags.loop_mem rfl).1) true τ
  have ht := turn_stop_rel (b := ⟨τ, List.prefix_refl _⟩) hf pre c
    ((one_run _ τ).trans (set_run brk true τ)) rfl (.inr hs.2.1)
  cases hr : turn (weakIter th f (one (set brk true)) pre c) τ with
  | error => rw [hr] at ht; exact ht.elim
  | ok r =>
    rw [hr] at ht
    refine ⟨r, rfl, ht.1.thin.trans ((thin_body th _ _).trans ?_), ht.1.go,
      ht.2.2.trans hs.2.1⟩
    exact mk_congr hs.1 _ _

end Solidity.XLower.DoWhile

/-- info: 'Solidity.XLower.DoWhile.resume_get' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XLower.DoWhile.resume_get
/-- info: 'Solidity.XLower.DoWhile.resume_thin' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XLower.DoWhile.resume_thin
/-- info: 'Solidity.XLower.DoWhile.goes_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.DoWhile.goes_eval
/-- info: 'Solidity.XLower.DoWhile.goes_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.DoWhile.goes_true
/-- info: 'Solidity.XLower.DoWhile.goes_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.DoWhile.goes_false
/-- info: 'Solidity.XLower.DoWhile.thin_body' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XLower.DoWhile.thin_body
/-- info: 'Solidity.XLower.DoWhile.TurnEnd.kept' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XLower.DoWhile.TurnEnd.kept
/-- info: 'Solidity.XLower.DoWhile.TurnEnd.up' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XLower.DoWhile.TurnEnd.up
/-- info: 'Solidity.XLower.DoWhile.turn_again_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.DoWhile.turn_again_rel
/-- info: 'Solidity.XLower.DoWhile.turn_stop_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.DoWhile.turn_stop_rel
/-- info: 'Solidity.XLower.DoWhile.enter_thin' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XLower.DoWhile.enter_thin
/-- info: 'Solidity.XLower.DoWhile.enter_up' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XLower.DoWhile.enter_up
/-- info: 'Solidity.XLower.DoWhile.enter_get' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XLower.DoWhile.enter_get

import Solidity.Semantics.Surface.LowerCorrect.DoWhileSource
import Solidity.Semantics.Surface.LowerCorrect.DoWhileTurn
import Solidity.Semantics.Surface.LowerCorrect.Relation

/-!
# The lowered `do … while` loop simulates the surface one

The case `DoWhileCase` of `LowerCorrect/Relation.lean`: `doWhileCase`, from
the hypothesis `ProgOk` of the loop's body.

* `DoWhile.LoopRel`: the relation of the two loops' states between turns.  The
  source outcome is the target's thinned, `go` says that the source goes on,
  `return` that it returned; every other hidden local of the enclosing scope
  holds what it held before the loop.  While the source goes on, `break` and
  `continue` are clear.
* `DoWhile.turn_rel`: one turn of each from related states, the body's
  hypothesis at `inner f`: the same halt, of the body, the prefix or the
  condition, or related states.  A body that ends normally or by `continue`
  reaches the prefix and the condition; one that breaks or returns does not.
* `DoWhile.loop_rel`: the loops from the start, by `TLoop.run_rel`: the same
  halt, `diverge` included, or related states where the source stopped.
* `DoWhile.leave_sim`: from there, the declared flags popped, the results
  are in `Sim`.
-/

namespace Solidity.XLower

variable {C : Contract}

/-- Hidden, distinct flags, in the form of `Flags/Hidden.lean`. -/
theorem Flags.Ok.toHidden {Γ Γt : Ctx} {th : Thin Γ Γt} {f : Flags Γt} (hf : f.Ok th) :
    f.Hidden th := by
  obtain ⟨r, _ | ⟨b, k⟩⟩ := f
  · exact ⟨fun i hi => by cases List.mem_singleton.1 hi; exact hf.hidden _ (.inl rfl),
      by simp [Flags.all]⟩
  · refine ⟨fun i hi => ?_, ?_⟩
    · simp only [Flags.all, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact hf.hidden _ (.inl rfl)
      · exact hf.hidden _ (.inr ⟨_, rfl, .inl rfl⟩)
      · exact hf.hidden _ (.inr ⟨_, rfl, .inr rfl⟩)
    · have h₁ := (hf.brk_ne_ret _ rfl).symm
      have h₂ := (hf.cont_ne_ret _ rfl).symm
      have h₃ := hf.brk_ne_cont _ rfl
      simp only [Flags.all, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨h₁, h₂⟩, h₃⟩

namespace DoWhile

variable {Γ Γt Γ₁ Γc Γb : Ctx} {H : HTy}

/-- The flags of a `do … while` body are hidden and distinct. -/
theorem inner_ok {th : Thin Γ Γt} {f : Flags Γt} (hf : f.Ok th) : (inner f).Ok (past th) where
  hidden := by
    have hd := hf.toHidden.inner.drops
    rintro i (rfl | ⟨p, hp, rfl | rfl⟩)
    · exact hd _ (Flags.ret_mem _)
    · exact hd _ (Flags.loop_mem hp).1
    · exact hd _ (Flags.loop_mem hp).2
  brk_ne_ret p hp := (hf.toHidden.inner.loop_ne hp).1
  cont_ne_ret p hp := (hf.toHidden.inner.loop_ne hp).2.1
  brk_ne_cont p hp := (hf.toHidden.inner.loop_ne hp).2.2

/-! ## The relation between turns -/

/-- **The loops' states between two turns**, the target loop entered from
`σt`: the source outcome is the target's thinned; `go` is set where the source
goes on and `return` where it returned; every other local of `Γt` the source
does not see is as in `σt`; `break` and `continue` are clear while the source
goes on. -/
structure LoopRel (th : Thin Γ Γt) (f : Flags Γt) (σt : State C Γt)
    (x : Out C σt.H Γ × Stop) (r : Out C σt.H (loopCtx Γt)) : Prop where
  thin : r.thin (past th) = x.1
  go : TEnv.get XLower.go r.st.env = (x.2 == .go)
  ret : TEnv.get (inner f).ret r.st.env = (x.2 == .ret)
  keep : ∀ i : Idx Γt (.val .bool), th.Drops i → i ≠ f.ret →
    (TEnv.get i.there.there.there r.st.env : PrimTy.bool.Denote) = TEnv.get i σt.env
  up : x.2 = .go → TEnv.get brk r.st.env = false ∧ TEnv.get cnt r.st.env = false

variable {th : Thin Γ Γt} {f : Flags Γt} {σt : State C Γt}

/-- While the source goes on, no flag of the loop is set. -/
theorem LoopRel.at {x : Out C σt.H Γ × Stop} {r : Out C σt.H (loopCtx Γt)}
    (h : LoopRel th f σt x r) (hx : x.2 = .go) : (inner f).At none r.st where
  ret := h.ret.trans (by rw [hx]; rfl)
  loop p hp := by
    cases hp
    exact h.up hx
  top hn := nomatch hn

/-- The loops start related. -/
theorem LoopRel.start (h : f.At none σt) :
    LoopRel th f σt (⟨σt.thin th, List.prefix_refl _⟩, .go) ⟨enter σt, List.prefix_refl _⟩ where
  thin := rfl
  go := rfl
  ret := h.ret
  keep _ _ _ := rfl
  up _ := ⟨rfl, rfl⟩

/-- A turn's end is related again, once the body ended with its flags at `c`:
`k` says whether the source goes on, and is `ret` exactly for a `return`. -/
theorem LoopRel.next {x : Out C σt.H Γ × Stop} {r : Out C σt.H (loopCtx Γt)}
    (h : LoopRel th f σt x r) (hf : f.Ok th) {hb : Ext (loopCtx Γt) Γ₁}
    {o : Out C r.st.H Γ₁} {c : Option Jump}
    (hl : Left (past th) (inner f) r.st c (o.st.drop hb)) {a : Out C σt.H Γ} {b : Bool}
    {r' : Out C σt.H (loopCtx Γt)} (ht : TurnEnd th hb o.st (a, b) r') {k : Stop}
    (hk : b = (k == .go)) (hr : (c == some .ret) = (k == .ret)) (hc : k = .go → c ≠ some .brk) :
    LoopRel th f σt (a, k) r' := by
  have hret := (ht.kept hf.toHidden).1.trans ((TEnv.get_ext_drop ..).trans hl.flags.ret)
  have hbrk := (ht.kept hf.toHidden).2.trans
    ((TEnv.get_ext_drop ..).trans (hl.flags.loop _ rfl).1)
  refine ⟨ht.thin, ht.go.trans hk, hret.trans hr, fun i hi hne => ?_, fun hg => ⟨?_, ht.cnt⟩⟩
  · refine (ht.keep i.there.there.there hi.drop.drop.drop nofun nofun).trans
      ((TEnv.get_ext_drop ..).trans ((hl.keep _ hi.drop.drop.drop ?_).trans (h.keep i hi hne)))
    rintro (e | ⟨p, hp, e⟩)
    · exact hne (Idx.there.inj (Idx.there.inj (Idx.there.inj e)))
    · cases hp
      rcases e with e | e <;> cases e
  · exact hbrk.trans (beq_eq_false_iff_ne.2 (hc hg))

/-! ## One turn -/

/-- Outcomes related by `S` are related by `S'` with the first one mapped. -/
private theorem rel_map {α α' β : Type} {S : α → β → Prop} {S' : α' → β → Prop} {g : α → α'}
    (h : ∀ a b, S a b → S' (g a) b) :
    {x : TRes α} → {y : TRes β} → TRes.Rel S x y → TRes.Rel S' (x.map g) y
  | .ok _, .ok _, hs => h _ _ hs
  | .error _, .error _, hs => hs

/-- **One turn of each loop** from related states, where the source goes on:
the same halt, or related states. -/
theorem turn_rel (hf : f.Ok th) {body : XProg C Γ Γb} (hB : ProgOk body)
    {body' : Prog C (loopCtx Γt) Γ₁}
    (hl : body.lower (past th) (inner f) = .ok ⟨Γ₁, body'⟩) (pre : Prog C Γ Γc)
    (c : Val C Γc .bool) {x : Out C σt.H Γ × Stop} {r : Out C σt.H (loopCtx Γt)}
    (h : LoopRel th f σt x r) (hx : x.2 = .go) :
    TRes.Rel (LoopRel th f σt)
      (XRun.doWhileTurn body.ext body.run pre.ext pre.runR c x)
      ((turn (weakIter th f body' pre c) r.st).map (Out.cat r)) := by
  obtain ⟨x, k⟩ := x
  obtain rfl : r.thin (past th) = x := h.thin
  have hs := hB (past th) (inner f) body' (inner_ok hf) hl r.st (h.at hx)
  -- the condition reached: the prefix and the condition run in both
  have again : ∀ (j : Option Jump) (o : Out C r.st.H Γ₁) (a : Out C σt.H Γ),
      j ≠ some .brk → j ≠ some .ret → body'.run r.st = .ok o →
      Left (past th) (inner f) r.st j (o.st.drop body'.ext) →
      a = ((r.cat o).drop body'.ext).thin (past th) →
      XRun.DoWhileReaches body.ext body.run (r.thin (past th)) a →
      TRes.Rel (LoopRel th f σt)
        (XRun.doWhileTurn body.ext body.run pre.ext pre.runR c (r.thin (past th), k))
        ((turn (weakIter th f body' pre c) r.st).map (Out.cat r)) := by
    intro j o a hj hj' ho hleft ha hreach
    rw [XRun.doWhileTurn_reaches (x := (r.thin (past th), k)) hreach]
    refine rel_map (fun q r' ht => ?_) (turn_again_rel hf.toHidden pre c ho
      ((thin_body th _ _).trans ha.symm)
      ((TEnv.get_ext_drop ..).trans (hleft.flags.ret.trans (beq_eq_false_iff_ne.2 hj')))
      ((TEnv.get_ext_drop ..).trans ((hleft.flags.loop _ rfl).1.trans
        (beq_eq_false_iff_ne.2 hj))))
    obtain ⟨q, b⟩ := q
    refine h.next hf hleft ht.1 ?_ ?_ fun _ => hj
    · cases b <;> rfl
    · rw [beq_eq_false_iff_ne.2 hj']
      cases b <;> rfl
  -- the loop stopped by the body: neither runs
  have stop : ∀ (j : Jump) (o : Out C r.st.H Γ₁) (a : Out C σt.H Γ) (k' : Stop),
      (j = .brk ∧ k' = .done ∨ j = .ret ∧ k' = .ret) → body'.run r.st = .ok o →
      Left (past th) (inner f) r.st (some j) (o.st.drop body'.ext) →
      a = ((r.cat o).drop body'.ext).thin (past th) →
      XRun.doWhileTurn body.ext body.run pre.ext pre.runR c (r.thin (past th), k) = .ok (a, k') →
      TRes.Rel (LoopRel th f σt)
        (XRun.doWhileTurn body.ext body.run pre.ext pre.runR c (r.thin (past th), k))
        ((turn (weakIter th f body' pre c) r.st).map (Out.cat r)) := by
    intro j o a k' hj ho hleft ha hsrc
    rw [hsrc]
    have ht := turn_stop_rel hf.toHidden pre c ho ((thin_body th _ _).trans ha.symm) (by
      rcases hj with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact .inr ((TEnv.get_ext_drop ..).trans (hleft.flags.loop _ rfl).1)
      · exact .inl ((TEnv.get_ext_drop ..).trans hleft.flags.ret))
    revert ht
    cases (turn (weakIter th f body' pre c) r.st).map (Out.cat r) with
    | error => exact fun ht => ht.elim
    | ok r' =>
      intro ht
      rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h.next hf hleft ht.1 rfl rfl nofun
      · exact h.next hf hleft ht.1 rfl rfl nofun
  revert hs
  cases hsb : body.run (r.st.thin (past th)) with
  | error e =>
    cases htb : body'.run r.st with
    | error e' =>
      intro hs
      cases (show e = e' from hs)
      rw [XRun.doWhileTurn_body_error (x := (r.thin (past th), k)) hsb, turn_body_error htb]
      rfl
    | ok o => exact fun hs => hs.elim
  | ok q =>
    cases htb : body'.run r.st with
    | error e' => rcases q with a | ⟨j, a⟩ <;> exact fun hs => hs.elim
    | ok o =>
      rcases q with a | ⟨j, a⟩
      · rintro ⟨ha, hleft⟩
        refine again none o _ nofun nofun htb hleft ?_ (.normal hsb)
        exact congrArg (Out.cat (r.thin (past th))) ha
      · rintro ⟨ha, hleft⟩
        have ha := congrArg (Out.cat (r.thin (past th))) ha
        cases j with
        | brk =>
          exact stop .brk o _ .done (.inl ⟨rfl, rfl⟩) htb hleft ha
            (XRun.doWhileTurn_brk (x := (r.thin (past th), k)) hsb)
        | ret =>
          exact stop .ret o _ .ret (.inr ⟨rfl, rfl⟩) htb hleft ha
            (XRun.doWhileTurn_ret (x := (r.thin (past th), k)) hsb)
        | cont => exact again (some .cont) o _ nofun nofun htb hleft ha (.cont hsb)

/-! ## The loops -/

/-- **The two loops from their starts**: the same halt, `diverge` included,
or related states, where the source stopped. -/
theorem loop_rel (hf : f.Ok th) {body : XProg C Γ Γb} (hB : ProgOk body)
    {body' : Prog C (loopCtx Γt) Γ₁}
    (hl : body.lower (past th) (inner f) = .ok ⟨Γ₁, body'⟩) (pre : Prog C Γ Γc)
    (c : Val C Γc .bool) (h : f.At none σt) :
    TRes.Rel (fun x r => LoopRel th f σt x r ∧ x.2 ≠ .go)
      (XRun.doWhileRun body.ext body.run pre.ext pre.runR c
        (⟨σt.thin th, List.prefix_refl _⟩, .go))
      (loopRun (weakIter th f body' pre c) σt) :=
  TLoop.run_rel (R := LoopRel th f σt)
    (fun _ _ hR => (congrArg Except.ok hR.go).symm)
    (fun _ _ hR hc => turn_rel hf hB hl pre c hR (eq_of_beq (Except.ok.inj hc)))
    (fun _ _ hR hc => ⟨hR, fun hg => by
      have hc := Except.ok.inj hc
      rw [hg] at hc
      cases hc⟩)
    (.start h)

/-- Where the source stopped, the declared flags popped, the loop's results
are in `Sim`: a `return` passed on with its flag set, else a normal end. -/
theorem leave_sim (h : f.At none σt) (hf : f.Ok th) {x : TRes (Out C σt.H Γ × Stop)}
    {r : TRes (Out C σt.H (loopCtx Γt))}
    (hr : TRes.Rel (fun x r => LoopRel th f σt x r ∧ x.2 ≠ .go) x r) :
    Sim th f th .refl σt (XRun.leave x) (r.map (Out.drop flagsExt)) := by
  rcases x with e | ⟨x, k⟩ <;> rcases r with e' | r
  · exact hr
  · exact hr.elim
  · exact hr.elim
  · obtain ⟨hR, hk⟩ := hr
    have left : ∀ j : Option Jump, (k == .ret) = (j == some .ret) → j ≠ some .brk →
        j ≠ some .cont → Left th f σt j (r.st.drop flagsExt) := by
      intro j hj hb hc
      refine ⟨⟨hR.ret.trans hj, fun p hp => ?_, fun _ => ⟨hb, hc⟩⟩, fun i hi hn => ?_⟩
      · have h₀ := h.loop p hp
        have h₁ := hR.keep p.1 (hf.hidden _ (.inr ⟨p, hp, .inl rfl⟩)) (hf.brk_ne_ret p hp)
        have h₂ := hR.keep p.2 (hf.hidden _ (.inr ⟨p, hp, .inr rfl⟩)) (hf.cont_ne_ret p hp)
        exact ⟨h₁.trans (h₀.1.trans (beq_eq_false_iff_ne.2 hb).symm),
          h₂.trans (h₀.2.trans (beq_eq_false_iff_ne.2 hc).symm)⟩
      · exact hR.keep i hi fun e => hn (.inl e)
    cases k with
    | go => exact absurd rfl hk
    | done => exact ⟨hR.thin.symm, left none rfl nofun nofun⟩
    | ret => exact ⟨hR.thin.symm, left (some .ret) rfl nofun nofun⟩

end DoWhile

/-- **`do … while`**: its lowering simulates it, from the hypothesis for its
body. -/
theorem doWhileCase (C : Contract) : DoWhileCase C := by
  intro Γ Γ₁ Γc a body pre c hB Γt Γt' th f th' s' may hf hl
  obtain ⟨_, body', hb, hr⟩ := (DoWhile.lower_ok_iff ..).1 hl
  cases hr
  refine ⟨.refl th, nofun, fun σt h => ?_⟩
  show Sim th f th .refl σt (XRun.doWhile body.ext body.run pre.ext pre.runR c (σt.thin th)) _
  rw [one_run, DoWhile.lowered_run, XRun.doWhile_eq_leave]
  exact DoWhile.leave_sim h hf (DoWhile.loop_rel hf hB hb pre c h)

end Solidity.XLower

/-! ## Axioms -/

/-- info: 'Solidity.XLower.Flags.Ok.toHidden' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XLower.Flags.Ok.toHidden
/-- info: 'Solidity.XLower.DoWhile.inner_ok' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XLower.DoWhile.inner_ok
/-- info: 'Solidity.XLower.DoWhile.LoopRel.next' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XLower.DoWhile.LoopRel.next
/-- info: 'Solidity.XLower.DoWhile.turn_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.DoWhile.turn_rel
/-- info: 'Solidity.XLower.DoWhile.loop_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.DoWhile.loop_rel
/-- info: 'Solidity.XLower.DoWhile.leave_sim' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XLower.DoWhile.leave_sim
/-- info: 'Solidity.XLower.doWhileCase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.doWhileCase

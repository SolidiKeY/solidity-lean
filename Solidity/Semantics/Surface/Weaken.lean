import Solidity.Semantics.Surface.Run
import Solidity.Semantics.Surface.LowerCorrect.Thinned

/-!
# Surface programs weakened along a thinning

`XStmt.wk` and `XProg.wk` place a surface program under more locals, as
`Stmt.wk` and `Prog.wk` do an intrinsic one: they return the target context,
the thinning there and the weakened syntax.

* Syntax: the embedding commutes with it (`Prog.surface_wk`), and a weakened
  program pops what it popped (`XStmt.wk_over`, `XProg.wk_over`).
* Runs: from a lifted state the weakened program ends as the original does
  (`XStmt.run_wk`, `XProg.run_wk`), in the relation `SurfaceWk.XWkRel`: the
  same halt, the same jump, or both normally, the states lifted and the
  dropped locals kept.  `XProg.run_wk_normal`, `XProg.run_wk_jump` and
  `XProg.run_wk_halt` read it off one end at a time.
* A body run as a whole: `XProg.runTop_wk`, an equation.

Loops go through `TLoop.run_map`: each turn from a lifted head is the lifted
turn (`SurfaceWk.turn_wk`, `cond_wk`, `upd_wk`).
-/

namespace Solidity

variable {C : Contract}

/-! ## The syntax -/

mutual

/-- A surface statement weakened: the output context is computed, with the
thinning that relates it to the old one. -/
def XStmt.wk {Γ Δ : Ctx} (h : Thin Γ Δ) : {Γ' : Ctx} → XStmt C Γ Γ' →
    (Δ' : Ctx) × Thin Γ' Δ' × XStmt C Δ Δ'
  | _, .stmt s =>
    let ⟨Δ', h', s'⟩ := s.wk h
    ⟨Δ', h', .stmt s'⟩
  | _, .ite c thn els => ⟨Δ, h, .ite (c.wk h) (thn.wk h).2.2 (els.wk h).2.2⟩
  | _, .block body => ⟨Δ, h, .block (body.wk h).2.2⟩
  | _, .loop a pre c body u =>
    ⟨Δ, h, .loop (a.wk h) (pre.wk h).2.2 (c.wk (pre.wk h).2.1) (body.wk h).2.2 (u.wk h).2.2⟩
  | _, .doWhile a body pre c =>
    ⟨Δ, h, .doWhile (a.wk h) (body.wk h).2.2 (pre.wk h).2.2 (c.wk (pre.wk h).2.1)⟩
  | _, .brk => ⟨Δ, h, .brk⟩
  | _, .cont => ⟨Δ, h, .cont⟩
  | _, .ret => ⟨Δ, h, .ret⟩

/-- A surface sequence weakened. -/
def XProg.wk {Γ Δ : Ctx} (h : Thin Γ Δ) : {Γ' : Ctx} → XProg C Γ Γ' →
    (Δ' : Ctx) × Thin Γ' Δ' × XProg C Δ Δ'
  | _, .nil => ⟨Δ, h, .nil⟩
  | _, .cons s P =>
    let ⟨_, h₁, s'⟩ := s.wk h
    let ⟨Δ₂, h₂, P'⟩ := P.wk h₁
    ⟨Δ₂, h₂, .cons s' P'⟩

end

/-- **Weakening commutes with the embedding** of intrinsic sequences. -/
theorem Prog.surface_wk : {Γ Γ' : Ctx} → (P : Prog C Γ Γ') → ∀ {Δ : Ctx} (h : Thin Γ Δ),
    P.surface.wk h = ⟨(P.wk h).1, (P.wk h).2.1, (P.wk h).2.2.surface⟩
  | _, _, .nil, _, _ => rfl
  | _, _, .cons s P, _, h => by
    simp only [Prog.surface, XProg.wk, XStmt.wk, Prog.wk]
    rw [Prog.surface_wk P (s.wk h).2.1]

theorem XStmt.wk_over {Γ Γ' Δ : Ctx} (h : Thin Γ Δ) (s : XStmt C Γ Γ') :
    Thin.Over s.ext h (s.wk h).2.2.ext (s.wk h).2.1 := by
  cases s with
  | stmt s => exact Stmt.wk_over h s
  | _ => exact .refl h

theorem XProg.wk_over : {Γ Γ' : Ctx} → (P : XProg C Γ Γ') → ∀ {Δ : Ctx} (h : Thin Γ Δ),
    Thin.Over P.ext h (P.wk h).2.2.ext (P.wk h).2.1
  | _, _, .nil, _, h => .refl h
  | _, _, .cons s P, _, h => (XStmt.wk_over h s).trans (XProg.wk_over P (s.wk h).2.1)

/-! ## The surface combinators, weakened -/

namespace SurfaceWk

variable {Γ Γ' Δ Δ' : Ctx} {H : HTy}

/-- Two surface outcomes, the second the first's run weakened: the same halt,
both normal with the outcomes related over the statement's own thinning
`h'`, or the same jump with them related over `h` (`TWkRel`). -/
def XWkRel (h : Thin Γ Δ) (h' : Thin Γ' Δ') (o : List ((t : LTy) × t.TDenote C H)) :
    TRes (XOut C H Γ Γ') → TRes (XOut C H Δ Δ') → Prop
  | .ok (.normal a), .ok (.normal b) => TWkRel h' o (.ok a) (.ok b)
  | .ok (.jump j a), .ok (.jump j' b) => j = j' ∧ TWkRel h o (.ok a) (.ok b)
  | .error e, .error e' => e = e'
  | _, _ => False

variable {h : Thin Γ Δ} {h' : Thin Γ' Δ'} {o : List ((t : LTy) × t.TDenote C H)}

/-- Related surface outcomes are the same halt, two normal ends or one jump. -/
theorem XWkRel.ends {r₀ : TRes (XOut C H Γ Γ')} {r : TRes (XOut C H Δ Δ')}
    (hr : XWkRel h h' o r₀ r) :
    (∃ e, r₀ = .error e ∧ r = .error e) ∨
      (∃ a b, r₀ = .ok (.normal a) ∧ r = .ok (.normal b) ∧ TWkRel h' o (.ok a) (.ok b)) ∨
      ∃ j a b, r₀ = .ok (.jump j a) ∧ r = .ok (.jump j b) ∧ TWkRel h o (.ok a) (.ok b) := by
  rcases r₀ with e | (a | ⟨j, a⟩) <;> rcases r with e' | (b | ⟨j', b⟩) <;> try exact hr.elim
  · exact .inl ⟨e, rfl, congrArg _ (Eq.symm hr)⟩
  · exact .inr (.inl ⟨a, b, rfl, rfl, hr⟩)
  · obtain ⟨rfl, hr⟩ := hr
    exact .inr (.inr ⟨j, a, b, rfl, rfl, hr⟩)

theorem XWkRel.normal {r₀ : TRes (Out C H Γ')} {r : TRes (Out C H Δ')} (hr : TWkRel h' o r₀ r) :
    XWkRel h h' o (r₀.map .normal) (r.map .normal) := by
  cases r₀ <;> cases r <;> exact hr

/-- A scope's end on both sides. -/
theorem scope_wk {e : Ext Γ Γ'} {e' : Ext Δ Δ'} (ho : Thin.Over e h e' h')
    {r₀ : TRes (XOut C H Γ Γ')} {r : TRes (XOut C H Δ Δ')} (hr : XWkRel h h' o r₀ r) :
    XWkRel h h o (XRun.scope e r₀) (XRun.scope e' r) :=
  match hr.ends with
  | .inl ⟨_, he, he'⟩ => he ▸ he' ▸ rfl
  | .inr (.inl ⟨_, _, ha, hb, hab⟩) => ha ▸ hb ▸ TWkRel.drop ho hab
  | .inr (.inr ⟨_, _, _, ha, hb, hab⟩) => ha ▸ hb ▸ ⟨rfl, hab⟩

/-- A sequence's two halves related, a jump of either included. -/
theorem seq_wk {Γ₁ Δ₁ Γ₂ Δ₂ : Ctx} {h₁ : Thin Γ₁ Δ₁} {h₂ : Thin Γ₂ Δ₂} {e : Ext Γ Γ₁}
    {e' : Ext Δ Δ₁} (ho : Thin.Over e h e' h₁) {τ : State C Γ} {d : TEnv C τ.H Δ}
    {F : XStep C Γ Γ₁} {G : XStep C Δ Δ₁} {f : XStep C Γ₁ Γ₂} {g : XStep C Δ₁ Δ₂}
    (hr : XWkRel h h₁ (TEnv.off h d) (F τ) (G (τ.lift h d)))
    (hfg : ∀ (a : State C Γ₁) (d' : TEnv C a.H Δ₁),
      XWkRel h₁ h₂ (TEnv.off h₁ d') (f a) (g (a.lift h₁ d'))) :
    XWkRel h h₂ (TEnv.off h d) (XRun.seq e F f τ) (XRun.seq e' G g (τ.lift h d)) := by
  unfold XRun.seq
  generalize F τ = r₀ at hr ⊢
  generalize G (τ.lift h d) = r at hr ⊢
  rcases hr.ends with ⟨_, rfl, rfl⟩ | ⟨a, _, rfl, rfl, d', hd, rfl⟩ | ⟨_, _, _, rfl, rfl, hab⟩
  · rfl
  · have h2 := hfg a.st d'
    dsimp only
    revert h2
    generalize f a.st = s₀
    generalize g (a.st.lift h₁ d') = s
    intro h2
    rcases h2.ends with ⟨_, rfl, rfl⟩ | ⟨_, _, rfl, rfl, hxy⟩ | ⟨_, _, _, rfl, rfl, hxy⟩
    · rfl
    · exact TWkRel.cat a d' hd hxy
    · exact ⟨rfl, TWkRel.drop ho (TWkRel.cat a d' hd hxy)⟩
  · exact ⟨rfl, hab⟩

/-! ### Loops -/

/-- A loop head lifted, the flag kept. -/
def liftHead {α : Type} (h : Thin Γ Δ) (d : TEnv C H Δ) (x : Out C H Γ × α) : Out C H Δ × α :=
  (Out.lift h d x.1, x.2)

/-- An outcome in a scope after a lifted head, the scope ended. -/
theorem dropCat_lift {e : Ext Γ Γ'} {e' : Ext Δ Δ'} (ho : Thin.Over e h e' h') (d : TEnv C H Δ)
    (a : Out C H Γ) {x : Out C a.st.H Γ'} {y : Out C a.st.H Δ'}
    (hr : TWkRel h' (TEnv.off h (TEnv.wk a.ext Δ d)) (.ok x) (.ok y)) :
    Out.drop e' (Out.cat (Out.lift h d a) y) = Out.lift h d (Out.drop e (a.cat x)) := by
  have hy : Out.drop e' y = Out.lift h (TEnv.wk a.ext Δ d) (Out.drop e x) :=
    Except.ok.inj (TWkRel.drop ho hr).eq_lifted
  exact (congrArg (Out.cat (Out.lift h d a)) hy).trans (Out.lift_cat h d a (Out.drop e x)).symm

/-- A loop's body from a lifted head. -/
theorem turn_wk {e : Ext Γ Γ'} {e' : Ext Δ Δ'} (ho : Thin.Over e h e' h')
    {F : XStep C Γ Γ'} {G : XStep C Δ Δ'}
    (hb : ∀ (τ : State C Γ) (d : TEnv C τ.H Δ),
      XWkRel h h' (TEnv.off h d) (F τ) (G (τ.lift h d)))
    (d : TEnv C H Δ) (a : Out C H Γ) :
    XRun.turn e' G (Out.lift h d a) = (XRun.turn e F a).map (liftHead h d) := by
  have hr := hb a.st (TEnv.wk a.ext Δ d)
  unfold XRun.turn
  revert hr
  change XWkRel h h' _ _ (G (Out.lift h d a).st) → _
  generalize F a.st = X
  generalize G (Out.lift h d a).st = Y
  intro hr
  rcases hr.ends with ⟨_, rfl, rfl⟩ | ⟨x, y, rfl, rfl, hxy⟩ | ⟨j, x, y, rfl, rfl, hxy⟩
  · rfl
  · exact congrArg (fun z => Except.ok (z, Stop.go)) (dropCat_lift ho d a hxy)
  · have hy : Out.cat (Out.lift h d a) y = Out.lift h d (a.cat x) :=
      dropCat_lift (.refl h) d a hxy
    cases j <;> exact congrArg (fun z => Except.ok (z, _)) hy

/-- A loop's condition from a lifted head. -/
theorem cond_wk {e : Ext Γ Γ'} {e' : Ext Δ Δ'} (ho : Thin.Over e h e' h')
    {F : TStep C Γ Γ'} {G : TStep C Δ Δ'}
    (hp : ∀ (τ : State C Γ) (d : TEnv C τ.H Δ), TWkRel h' (TEnv.off h d) (F τ) (G (τ.lift h d)))
    (c : Val C Γ' .bool) (d : TEnv C H Δ) (a : Out C H Γ) :
    XRun.cond e' G (c.wk h') (Out.lift h d a) = (XRun.cond e F c a).map (liftHead h d) := by
  have hr := hp a.st (TEnv.wk a.ext Δ d)
  show (Bind.bind (m := TRes) (G (a.st.lift h (TEnv.wk a.ext Δ d))) fun oc => _) =
    (Bind.bind (F a.st) fun oc => _).map _
  revert hr
  generalize F a.st = X
  generalize G (a.st.lift h (TEnv.wk a.ext Δ d)) = Y
  intro hr
  cases X with
  | error => cases Y with
    | error => cases hr; rfl
    | ok => cases hr
  | ok x => cases Y with
    | error => cases hr
    | ok y =>
      have hy := dropCat_lift ho d a hr
      obtain ⟨d', -, rfl⟩ := hr
      simp only [bind, Except.bind, Val.evalT_wk]
      cases c.evalT x.st with
      | error => rfl
      | ok v => exact congrArg (fun z => Except.ok (z, boolT v)) hy

/-- A loop's update from a lifted head. -/
theorem upd_wk {e : Ext Γ Γ'} {e' : Ext Δ Δ'} (ho : Thin.Over e h e' h')
    {F : TStep C Γ Γ'} {G : TStep C Δ Δ'}
    (hu : ∀ (τ : State C Γ) (d : TEnv C τ.H Δ), TWkRel h' (TEnv.off h d) (F τ) (G (τ.lift h d)))
    (d : TEnv C H Δ) (a : Out C H Γ) :
    XRun.upd e' G (Out.lift h d a) = (XRun.upd e F a).map (Out.lift h d) :=
  loopTurn_lift d a (TWkRel.drop ho (hu a.st (TEnv.wk a.ext Δ d))).eq_lifted

/-- A loop whose turns are lifted, from its first head to how it ends. -/
theorem loop_wk {τ : State C Γ} (d : TEnv C τ.H Δ)
    {B : Out C τ.H Γ × Stop → TRes (Out C τ.H Γ × Stop)}
    {B' : Out C τ.H Δ × Stop → TRes (Out C τ.H Δ × Stop)}
    (hB : ∀ x, B' (liftHead h d x) = (B x).map (liftHead h d)) :
    XWkRel h h (TEnv.off h d)
      (XRun.leave (TLoop.run B (fun x => .ok (x.2 == .go)) (⟨τ, List.prefix_refl _⟩, .go)))
      (XRun.leave (TLoop.run B' (fun x => .ok (x.2 == .go))
        (⟨τ.lift h d, List.prefix_refl _⟩, .go))) := by
  rw [← Out.lift_refl h τ d]
  have hrun := TLoop.run_map (liftHead h d) (c := fun x => .ok (x.2 == Stop.go))
    (c' := fun x => .ok (x.2 == Stop.go)) (fun _ => rfl) hB (⟨τ, List.prefix_refl _⟩, .go)
  simp only [liftHead] at hrun
  rw [hrun]
  generalize TLoop.run B _ _ = r
  cases r with
  | error => rfl
  | ok x =>
    obtain ⟨a, k⟩ := x
    have ha : TWkRel h (TEnv.off h d) (.ok a) (.ok (Out.lift h d a)) := TWkRel.of_eq rfl
    cases k
    · exact ha
    · exact ha
    · exact ⟨rfl, ha⟩

end SurfaceWk

/-! ## The run -/

open SurfaceWk

mutual

/-- **A weakened surface statement runs as the statement**: from a lifted
state it halts as the statement does, or ends as it does (normally, or by
the same jump), its state lifted and the dropped locals kept. -/
theorem XStmt.run_wk : {Γ Γ' : Ctx} → (s : XStmt C Γ Γ') → ∀ {Δ : Ctx} (h : Thin Γ Δ)
    (τ : State C Γ) (d : TEnv C τ.H Δ),
    XWkRel h (s.wk h).2.1 (TEnv.off h d) (s.run τ) ((s.wk h).2.2.run (τ.lift h d))
  | _, _, .stmt s, _, h, τ, d => .normal (Stmt.run_wk s h τ d)
  | _, _, .ite c thn els, _, h, τ, d => by
    show XWkRel h h _ (XRun.ite c thn.ext thn.run els.ext els.run τ)
      (XRun.ite (c.wk h) (thn.wk h).2.2.ext (thn.wk h).2.2.run (els.wk h).2.2.ext
        (els.wk h).2.2.run (τ.lift h d))
    unfold XRun.ite
    rw [Val.evalT_wk]
    cases c.evalT τ with
    | error => rfl
    | ok v =>
      simp only [bind, Except.bind]
      cases boolT v
      · exact scope_wk (XProg.wk_over els h) (XProg.run_wk els h τ d)
      · exact scope_wk (XProg.wk_over thn h) (XProg.run_wk thn h τ d)
  | _, _, .block body, _, h, τ, d => scope_wk (XProg.wk_over body h) (XProg.run_wk body h τ d)
  | _, _, .loop _ pre c body u, _, h, τ, d => by
    refine loop_wk d fun x => ?_
    simp only [liftHead]
    rw [cond_wk (Prog.wk_over pre h) (Prog.run_wk pre h) c d x.1]
    cases XRun.cond pre.ext pre.runR c x.1 with
    | error => rfl
    | ok ob =>
      obtain ⟨a, b⟩ := ob
      cases b with
      | false => rfl
      | true =>
        simp only [Except.map, bind, Except.bind, liftHead, if_true]
        rw [turn_wk (XProg.wk_over body h) (XProg.run_wk body h) d a]
        cases XRun.turn body.ext body.run a with
        | error => rfl
        | ok ok =>
          obtain ⟨a', k⟩ := ok
          cases k with
          | done => rfl
          | ret => rfl
          | go =>
            simp only [Except.map, liftHead]
            rw [upd_wk (Prog.wk_over u h) (Prog.run_wk u h) d a']
            cases XRun.upd u.ext u.runR a' <;> rfl
  | _, _, .doWhile _ body pre c, _, h, τ, d => by
    refine loop_wk d fun x => ?_
    simp only [liftHead]
    rw [turn_wk (XProg.wk_over body h) (XProg.run_wk body h) d x.1]
    cases XRun.turn body.ext body.run x.1 with
    | error => rfl
    | ok ok =>
      obtain ⟨a', k⟩ := ok
      cases k with
      | done => rfl
      | ret => rfl
      | go =>
        simp only [Except.map, bind, Except.bind, liftHead]
        rw [cond_wk (Prog.wk_over pre h) (Prog.run_wk pre h) c d a']
        cases XRun.cond pre.ext pre.runR c a' <;> rfl
  | _, _, .brk, _, _, _, d => ⟨rfl, d, (offWk_self _ _).symm, rfl⟩
  | _, _, .cont, _, _, _, d => ⟨rfl, d, (offWk_self _ _).symm, rfl⟩
  | _, _, .ret, _, _, _, d => ⟨rfl, d, (offWk_self _ _).symm, rfl⟩

/-- **A weakened surface sequence runs as the sequence.** -/
theorem XProg.run_wk : {Γ Γ' : Ctx} → (P : XProg C Γ Γ') → ∀ {Δ : Ctx} (h : Thin Γ Δ)
    (τ : State C Γ) (d : TEnv C τ.H Δ),
    XWkRel h (P.wk h).2.1 (TEnv.off h d) (P.run τ) ((P.wk h).2.2.run (τ.lift h d))
  | _, _, .nil, _, _, _, d => ⟨d, (offWk_self _ _).symm, rfl⟩
  | _, _, .cons s P, _, h, τ, d =>
    seq_wk (XStmt.wk_over h s) (XStmt.run_wk s h τ d) fun a d' => XProg.run_wk P _ a d'

end

section Ends

variable {Γ Γ' Δ : Ctx} (P : XProg C Γ Γ') (h : Thin Γ Δ) {τ : State C Γ} (d : TEnv C τ.H Δ)

/-- A normal end, weakened: the end state lifted over locals whose dropped
ones are the start's. -/
theorem XProg.run_wk_normal {a : Out C τ.H Γ'} (hr : P.run τ = .ok (.normal a)) :
    ∃ d' : TEnv C a.st.H (P.wk h).1,
      TEnv.off (P.wk h).2.1 d' = offWk a.ext (TEnv.off h d) ∧
      (P.wk h).2.2.run (τ.lift h d) = .ok (.normal ⟨a.st.lift (P.wk h).2.1 d', a.ext⟩) := by
  rcases (XProg.run_wk P h τ d).ends with ⟨_, h₀, _⟩ | ⟨_, _, h₀, h₁, d', hd, rfl⟩ |
    ⟨_, _, _, h₀, _⟩
  all_goals cases hr.symm.trans h₀
  exact ⟨d', hd, h₁⟩

/-- A jump, weakened: the same jump, its state lifted. -/
theorem XProg.run_wk_jump {j : Jump} {a : Out C τ.H Γ} (hr : P.run τ = .ok (.jump j a)) :
    (P.wk h).2.2.run (τ.lift h d) = .ok (.jump j (Out.lift h d a)) := by
  rcases (XProg.run_wk P h τ d).ends with ⟨_, h₀, _⟩ | ⟨_, _, h₀, _⟩ | ⟨_, _, _, h₀, h₁, hab⟩
  all_goals cases hr.symm.trans h₀
  exact h₁.trans (congrArg (fun b => Except.ok (XOut.jump j b)) (Except.ok.inj hab.eq_lifted))

/-- A halt, weakened: the same halt. -/
theorem XProg.run_wk_halt {e : THalt} (hr : P.run τ = .error e) :
    (P.wk h).2.2.run (τ.lift h d) = .error e := by
  rcases (XProg.run_wk P h τ d).ends with ⟨_, h₀, h₁⟩ | ⟨_, _, h₀, _⟩ | ⟨_, _, _, h₀, _⟩
  all_goals cases hr.symm.trans h₀
  exact h₁

/-- **A weakened surface body, run as a whole, is the lifted run of the
body.** -/
theorem XProg.runTop_wk (τ : State C Γ) (d : TEnv C τ.H Δ) :
    (P.wk h).2.2.runTop (τ.lift h d) = liftedT h d (P.runTop τ) := by
  apply TWkRel.eq_lifted
  unfold XProg.runTop
  have hr := XProg.run_wk P h τ d
  revert hr
  generalize P.run τ = r₀
  generalize (P.wk h).2.2.run (τ.lift h d) = r
  intro hr
  rcases hr.ends with ⟨_, rfl, rfl⟩ | ⟨_, _, rfl, rfl, hab⟩ | ⟨_, _, _, rfl, rfl, hab⟩
  · rfl
  · exact TWkRel.drop (XProg.wk_over P h) hab
  · exact hab

end Ends

/-! ## An instance: a hidden flag -/

namespace SurfaceWk

/-- `x = 7; return; x = 9;` over one `uint`. -/
def early (C : Contract) : XProg C [.val .uint] [.val .uint] :=
  .cons (.stmt (.assignLocal .here (.simple (.lit 7 rfl))))
    (.cons .ret (.cons (.stmt (.assignLocal .here (.simple (.lit 9 rfl)))) .nil))

/-- Computed under a flag on top: the `return` ends the body at `x = 7`, the
flag kept. -/
example : (((early C).wk (.drop (t := .val .bool) .refl)).2.2.runTop
    ((State.init C).withEnv (Δ := [.val .bool, .val .uint]) (true, ⟨1, rfl⟩, ()))).map (·.st.env) =
      .ok (true, ⟨7, rfl⟩, ()) := rfl

/-- Any loop with jumps in its body, under a flag. -/
example {Γ Γc Γ₁ Γu : Ctx} (a : LoopAnn C Γ) (pre : Prog C Γ Γc) (c : Val C Γc .bool)
    (body : XProg C Γ Γ₁) (u : Prog C Γ Γu) (τ : State C Γ)
    (d : TEnv C τ.H (.val .bool :: Γ)) :
    ((XProg.cons (.loop a pre c body u) .nil).wk (.drop .refl)).2.2.runTop
        (τ.lift (.drop .refl) d) =
      liftedT (.drop .refl) d ((XProg.cons (.loop a pre c body u) .nil).runTop τ) :=
  XProg.runTop_wk _ _ τ d

end SurfaceWk

end Solidity

/-- info: 'Solidity.Prog.surface_wk' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.Prog.surface_wk
/-- info: 'Solidity.XStmt.wk_over' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XStmt.wk_over
/-- info: 'Solidity.XProg.wk_over' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XProg.wk_over
/-- info: 'Solidity.XStmt.run_wk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XStmt.run_wk
/-- info: 'Solidity.XProg.run_wk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XProg.run_wk
/-- info: 'Solidity.XProg.run_wk_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XProg.run_wk_normal
/-- info: 'Solidity.XProg.run_wk_jump' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XProg.run_wk_jump
/-- info: 'Solidity.XProg.run_wk_halt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XProg.run_wk_halt
/-- info: 'Solidity.XProg.runTop_wk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XProg.runTop_wk

import Solidity.Semantics.RunFrame
import Solidity.Semantics.Surface.LoopInvariant

/-!
# What a surface run leaves unchanged

`Semantics/RunFrame.lean` proves two frame theorems of an intrinsic run that
succeeds.  Both compare the state it starts in with the state it ends in:

* `Prog.run_frame`, for a program within a mutability: the global parts are
  related by `TGFrame`, and of the locals of the starting context those at least
  `d` deep have their starting values at the end, but where `Prog.writesAt d`
  lists them (`TLocAgree d`).  It says nothing of the locals less than `d` deep
  or of those the program itself declares, which `Prog.writesAt` does not list.
* `Prog.run_keeps`, for every program: where `Prog.storeAt` is `some L`, the
  final storage is framed by the roots `L`, the ledger and the balance are kept;
  where it is `none`, nothing is said (`FrameKeeps`).

Here both are proved for the surface run directly, by induction on the surface
syntax, at a normal end and at every jump, the two ways a surface run succeeds.
Of a run that fails (a revert, a panic, exhaustion) or diverges nothing is
claimed.  Nothing here uses the loop lowering or its correctness.

* `XProg.within`, `XProg.writesAt`, `XProg.storeAt` (and those of `XStmt`):
  the intrinsic premise and write sets, joined over a surface statement's
  parts.  On an embedded program they are the intrinsic ones
  (`surface_within`, `surface_writesAt`, `surface_storeAt`).
* `XProg.run_frame`, `XProg.run_frame_jump`, `XProg.runTop_frame`; and
  `XProg.run_keeps`, `XProg.run_keeps_jump`, `XProg.runTop_keeps`; both by one
  set of lemmas on the steps of `XRun` (`XFrames`), loops by the partial rules
  of `Semantics/Surface/LoopInvariant.lean`.
-/

namespace Solidity.SurfaceFrame

variable {C : Contract}

/-! ## The premise and the write sets -/

mutual

/-- `Stmt.within` on the surface: every part that runs within `μ`, each condition
readable in `μ`; a jump always is.  A loop's annotation is not a part that runs. -/
def XStmt.within (μ : Mutability) {Γ Γ' : Ctx} : XStmt C Γ Γ' → Bool
  | .stmt s => s.within μ
  | .ite c thn els => c.readsIn μ && XProg.within μ thn && XProg.within μ els
  | .block body => XProg.within μ body
  | .loop _ pre c body u => pre.within μ && c.readsIn μ && XProg.within μ body && u.within μ
  | .doWhile _ body pre c => XProg.within μ body && pre.within μ && c.readsIn μ
  | .brk | .cont | .ret => true

/-- `Prog.within` on the surface. -/
def XProg.within (μ : Mutability) {Γ Γ' : Ctx} : XProg C Γ Γ' → Bool
  | .nil => true
  | .cons s X => XStmt.within μ s && XProg.within μ X

end

mutual

/-- `Stmt.writesAt` on the surface: the locals of the context `d` locals below
the statement's that one of its parts may write.  Locals its parts declare are
not listed. -/
def XStmt.writesAt (d : Nat) {Γ Γ' : Ctx} : XStmt C Γ Γ' → List (LTy × Nat)
  | .stmt s => s.writesAt d
  | .ite _ thn els => XProg.writesAt d thn ++ XProg.writesAt d els
  | .block body => XProg.writesAt d body
  | .loop _ pre _ body u => pre.writesAt d ++ XProg.writesAt d body ++ u.writesAt d
  | .doWhile _ body pre _ => XProg.writesAt d body ++ pre.writesAt d
  | .brk | .cont | .ret => []

/-- `Prog.writesAt` on the surface.  Locals the sequence declares are not listed. -/
def XProg.writesAt (d : Nat) {Γ Γ' : Ctx} : XProg C Γ Γ' → List (LTy × Nat)
  | .nil => []
  | .cons s X => XStmt.writesAt d s ++ XProg.writesAt (d + s.ext.depth) X

end

mutual

/-- `Stmt.storeAt` on the surface: the roots one of the statement's parts may
write, or `none` where a part may change more of the global part. -/
def XStmt.storeAt {Γ Γ' : Ctx} : XStmt C Γ Γ' → Option (List Name)
  | .stmt s => s.storeAt
  | .ite _ thn els => Locs.union (XProg.storeAt thn) (XProg.storeAt els)
  | .block body => XProg.storeAt body
  | .loop _ pre _ body u => Locs.union (Locs.union pre.storeAt (XProg.storeAt body)) u.storeAt
  | .doWhile _ body pre _ => Locs.union (XProg.storeAt body) pre.storeAt
  | .brk | .cont | .ret => some []

/-- `Prog.storeAt` on the surface. -/
def XProg.storeAt {Γ Γ' : Ctx} : XProg C Γ Γ' → Option (List Name)
  | .nil => some []
  | .cons s X => Locs.union (XStmt.storeAt s) (XProg.storeAt X)

end

/-! ### On embedded programs they are the intrinsic ones -/

theorem surface_within (μ : Mutability) : {Γ Γ' : Ctx} → (P : Prog C Γ Γ') →
    XProg.within μ P.surface = P.within μ
  | _, _, .nil => rfl
  | _, _, .cons s P => congrArg (s.within μ && ·) (surface_within μ P)

theorem surface_writesAt (d : Nat) : {Γ Γ' : Ctx} → (P : Prog C Γ Γ') →
    XProg.writesAt d P.surface = P.writesAt d
  | _, _, .nil => rfl
  | _, _, .cons s P => congrArg (s.writesAt d ++ ·) (surface_writesAt (d + s.ext.depth) P)

theorem surface_storeAt : {Γ Γ' : Ctx} → (P : Prog C Γ Γ') →
    XProg.storeAt P.surface = P.storeAt
  | _, _, .nil => rfl
  | _, _, .cons s P => congrArg (Locs.union s.storeAt) (surface_storeAt P)

/-! ## Steps that end in a relation to their start -/

/-- A relation between a state and one it steps to, in one context. -/
abbrev StRel (C : Contract) (Γ : Ctx) : Type := State C Γ → State C Γ → Prop

/-- The state an outcome ends in satisfies `P`: a normal end with its own
locals popped, a jump as it is. -/
def EndsIn {H : HTy} {Γ Γ' : Ctx} (x : Ext Γ Γ') (P : State C Γ → Prop) :
    XOut C H Γ Γ' → Prop
  | .normal o => P (o.st.drop x)
  | .jump _ o => P o.st

/-- An intrinsic step that succeeds ends `R`-related to its start, its locals
popped. -/
def TFrames {Γ Γ' : Ctx} (R : StRel C Γ) (x : Ext Γ Γ') (s : TStep C Γ Γ') : Prop :=
  ∀ (σ : State C Γ) (o : Out C σ.H Γ'), s σ = .ok o → R σ (o.st.drop x)

/-- A surface step that succeeds, normally or by a jump, ends `R`-related to its
start. -/
def XFrames {Γ Γ' : Ctx} (R : StRel C Γ) (x : Ext Γ Γ') (s : XStep C Γ Γ') : Prop :=
  ∀ (σ : State C Γ) (r : XOut C σ.H Γ Γ'), s σ = .ok r → EndsIn x (R σ) r

section Steps

variable {Γ : Ctx} {R R' : StRel C Γ}

theorem TFrames.mono {Γ' : Ctx} {x : Ext Γ Γ'} {s : TStep C Γ Γ'}
    (hR : ∀ {σ τ}, R σ τ → R' σ τ) (h : TFrames R x s) : TFrames R' x s :=
  fun σ o ho => hR (h σ o ho)

theorem XFrames.mono {Γ' : Ctx} {x : Ext Γ Γ'} {s : XStep C Γ Γ'}
    (hR : ∀ {σ τ}, R σ τ → R' σ τ) (h : XFrames R x s) : XFrames R' x s := by
  intro σ r hr
  cases r <;> exact hR (h σ _ hr)

theorem TFrames.stmt {Γ' : Ctx} {x : Ext Γ Γ'} {s : TStep C Γ Γ'} (h : TFrames R x s) :
    XFrames R x (XRun.stmt s) := by
  intro σ r hr
  obtain ⟨o, ho, rfl⟩ := tmap_ok_inv hr
  exact h σ o ho

theorem xframes_jump (hr : ∀ σ, R σ σ) (j : Jump) :
    XFrames R .refl (XRun.jump j : XStep C Γ Γ) := by
  intro σ r h
  cases h
  exact hr σ

/-- A sequence: the rest's relation, read below the first step's locals. -/
theorem XFrames.seq {Γ₁ Γ₂ : Ctx} {R₁ : StRel C Γ₁} {x : Ext Γ Γ₁} {y : Ext Γ₁ Γ₂}
    {s : XStep C Γ Γ₁} {P : XStep C Γ₁ Γ₂} (ht : ∀ {σ τ υ}, R σ τ → R τ υ → R σ υ)
    (hd : ∀ {σ τ}, R₁ σ τ → R (σ.drop x) (τ.drop x))
    (hs : XFrames R x s) (hP : XFrames R₁ y P) : XFrames R (x.trans y) (XRun.seq x s P) := by
  intro σ r h
  unfold XRun.seq at h
  split at h
  · cases h
  · rename_i j o ho
    cases h
    exact hs σ _ ho
  · rename_i o ho
    have h₁ : R σ (o.st.drop x) := hs σ _ ho
    split at h
    · cases h
    · rename_i o' ho'
      cases h
      have h₂ : R (o.st.drop x) ((o'.st.drop y).drop x) := hd (hP o.st _ ho')
      have he := congrArg o'.st.withEnv (TEnv.drop_trans x y o'.st.env)
      exact (congrArg (R σ) he).mpr (ht h₁ h₂)
    · rename_i j o' ho'
      cases h
      exact ht h₁ (hd (hP o.st _ ho'))

theorem endsIn_scope {H : HTy} {Γ₁ : Ctx} {x : Ext Γ Γ₁} {P : State C Γ → Prop}
    {t : TRes (XOut C H Γ Γ₁)} (ht : ∀ r, t = .ok r → EndsIn x P r) {r : XOut C H Γ Γ}
    (h : XRun.scope x t = .ok r) : EndsIn .refl P r := by
  obtain ⟨r₁, h₁, rfl⟩ := tmap_ok_inv h
  cases r₁ <;> exact ht _ h₁

theorem XFrames.block {Γ₁ : Ctx} {x : Ext Γ Γ₁} {body : XStep C Γ Γ₁} (hb : XFrames R x body) :
    XFrames R .refl (XRun.block x body) :=
  fun σ _ h => endsIn_scope (hb σ) h

theorem XFrames.ite {Γ₁ Γ₂ : Ctx} (c : Val C Γ .bool) {x₁ : Ext Γ Γ₁} {thn : XStep C Γ Γ₁}
    {x₂ : Ext Γ Γ₂} {els : XStep C Γ Γ₂} (ht : XFrames R x₁ thn) (he : XFrames R x₂ els) :
    XFrames R .refl (XRun.ite c x₁ thn x₂ els) := by
  intro σ r h
  obtain ⟨v, _, h⟩ := tbind_ok_inv h
  split at h
  · exact endsIn_scope (ht σ) h
  · exact endsIn_scope (he σ) h

/-! ### Loops: `R σ` is the invariant and both postconditions of the partial rules -/

theorem TFrames.post (ht : ∀ {σ τ υ}, R σ τ → R τ υ → R σ υ) {Γ' : Ctx} {x : Ext Γ Γ'}
    {s : TStep C Γ Γ'} (h : TFrames R x s) {σ τ : State C Γ} (hτ : R σ τ) :
    SurfaceLoop.Post (fun _ => True) (s τ) fun o => R σ (o.st.drop x) := by
  cases hs : s τ with
  | error => trivial
  | ok o => exact ht hτ (h τ o hs)

theorem TFrames.condPost (ht : ∀ {σ τ υ}, R σ τ → R τ υ → R σ υ) {Γc : Ctx} {xc : Ext Γ Γc}
    {pre : TStep C Γ Γc} (hp : TFrames R xc pre) (c : Val C Γc .bool) {σ τ : State C Γ}
    (hτ : R σ τ) : SurfaceLoop.CondPost (fun _ => True) xc pre c (R σ) (R σ) τ := by
  unfold SurfaceLoop.CondPost
  cases h : pre τ with
  | error => trivial
  | ok oc =>
    have hoc := ht hτ (hp τ oc h)
    show SurfaceLoop.Post _ (c.evalT oc.st) _
    cases c.evalT oc.st with
    | error => trivial
    | ok v => exact (ite_self (c := boolT v) (R σ (oc.st.drop xc))).mpr hoc

theorem XFrames.bodyPost (ht : ∀ {σ τ υ}, R σ τ → R τ υ → R σ υ) {Γ₁ : Ctx} {x₁ : Ext Γ Γ₁}
    {body : XStep C Γ Γ₁} (hb : XFrames R x₁ body) {σ τ : State C Γ} (hτ : R σ τ) :
    SurfaceLoop.Post (fun _ => True) (body τ) (SurfaceLoop.BodyPost x₁ (R σ) (R σ) (R σ)) := by
  cases h : body τ with
  | error => trivial
  | ok r => rcases r with o | ⟨_ | _ | _, o⟩ <;> exact ht hτ (hb τ _ h)

theorem endsIn_loopPost {H : HTy} {P : State C Γ → Prop} {r : XOut C H Γ Γ}
    (h : SurfaceLoop.LoopPost P P r) : EndsIn .refl P r := by
  rcases r with o | ⟨_ | _ | _, o⟩ <;> first | exact h | exact h.elim

theorem XFrames.loop (hr : ∀ σ, R σ σ) (ht : ∀ {σ τ υ}, R σ τ → R τ υ → R σ υ)
    {Γc Γ₁ Γu : Ctx} {xc : Ext Γ Γc} {pre : TStep C Γ Γc} (c : Val C Γc .bool)
    {x₁ : Ext Γ Γ₁} {body : XStep C Γ Γ₁} {xu : Ext Γ Γu} {u : TStep C Γ Γu}
    (hp : TFrames R xc pre) (hb : XFrames R x₁ body) (hu : TFrames R xu u) :
    XFrames R .refl (XRun.loop xc pre c x₁ body xu u) := fun σ _ h =>
  endsIn_loopPost (SurfaceLoop.loop_partial (I := R σ) (B := R σ) (K := R σ) (Q := R σ) (R := R σ)
    (fun _ hτ => hp.condPost (R := R) ht c hτ) (fun _ hτ => hb.bodyPost (R := R) ht hτ)
    (fun _ hτ => hu.post (R := R) ht hτ) (hr σ) h)

theorem XFrames.doWhile (hr : ∀ σ, R σ σ) (ht : ∀ {σ τ υ}, R σ τ → R τ υ → R σ υ)
    {Γ₁ Γc : Ctx} {x₁ : Ext Γ Γ₁} {body : XStep C Γ Γ₁} {xc : Ext Γ Γc} {pre : TStep C Γ Γc}
    (c : Val C Γc .bool) (hb : XFrames R x₁ body) (hp : TFrames R xc pre) :
    XFrames R .refl (XRun.doWhile x₁ body xc pre c) := fun σ _ h =>
  endsIn_loopPost (SurfaceLoop.doWhile_partial (I := R σ) (K := R σ) (Q := R σ) (R := R σ)
    (fun _ hτ => hb.bodyPost (R := R) ht hτ) (fun _ hτ => hp.condPost (R := R) ht c hτ) (hr σ) h)

/-- A whole body: its locals popped, a jump out of it ends it. -/
theorem XFrames.runTop {Δ : Ctx} {X : XProg C Γ Δ} (hX : XFrames R X.ext X.run) {σ : State C Γ}
    {o : Out C σ.H Γ} (h : X.runTop σ = .ok o) : R σ o.st := by
  obtain ⟨r, hr, rfl⟩ := tmap_ok_inv h
  cases r <;> exact hX σ _ hr

end Steps

/-! ## The frame of a mutability -/

section Within

variable {μ : Mutability} {Γ : Ctx} {d : Nat} {W W' : List (LTy × Nat)}

/-- The relation `Prog.run_frame` gives, between states of one context: the
global parts related by `TGFrame`, and the locals at least `d` deep alike but
where `W` lists them. -/
def InFrame (μ : Mutability) (d : Nat) (W : List (LTy × Nat)) : StRel C Γ := fun σ τ =>
  TGFrame μ σ τ ∧ TLocAgree d W σ.env τ.env

theorem InFrame.refl (σ : State C Γ) : InFrame μ d W σ σ := ⟨TGFrame.refl σ, TLocAgree.refl _⟩

theorem InFrame.trans {σ τ υ : State C Γ} (h₁ : InFrame μ d W σ τ) (h₂ : InFrame μ d W τ υ) :
    InFrame μ d W σ υ := ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩

theorem InFrame.left {σ τ : State C Γ} (h : InFrame μ d W σ τ) : InFrame μ d (W ++ W') σ τ :=
  ⟨h.1, h.2.left⟩

theorem InFrame.right {σ τ : State C Γ} (h : InFrame μ d W' σ τ) : InFrame μ d (W ++ W') σ τ :=
  ⟨h.1, h.2.right⟩

theorem InFrame.drop {Γ₁ : Ctx} (x : Ext Γ Γ₁) {σ τ : State C Γ₁}
    (h : InFrame μ (d + x.depth) W σ τ) : InFrame μ d W (σ.drop x) (τ.drop x) :=
  ⟨⟨h.1.H, h.1.heap, h.1.selfBalance, h.1.tx, h.1.keeps⟩, TLocAgree.drop x h.2⟩

theorem tframes_prog {Γ' : Ctx} (P : Prog C Γ Γ') (hw : P.within μ = true) (d : Nat) :
    TFrames (InFrame μ d (P.writesAt d)) P.ext P.runR := fun _ _ h =>
  (Prog.run_frame P hw d h).imp_left (·.withEnv _)

mutual

/-- **A surface statement within `μ` that succeeds ends in `InFrame` of its
start**, at a normal end (its own locals popped) and at every jump: the global
parts related by `TGFrame`, and the locals of the starting context at least `d`
deep alike but where `XStmt.writesAt d` lists them. -/
theorem XStmt.frames : {Γ Γ' : Ctx} → (s : XStmt C Γ Γ') → XStmt.within μ s = true → (d : Nat) →
    XFrames (InFrame μ d (XStmt.writesAt d s)) s.ext s.run
  | _, _, .stmt s, hw, d => TFrames.stmt fun _ _ h =>
    (Stmt.run_frame s hw d h).imp_left (·.withEnv _)
  | _, _, .ite c thn els, hw, d => by
    simp only [XStmt.within, Bool.and_eq_true] at hw
    exact ((XProg.frames thn hw.1.2 d).mono .left).ite c ((XProg.frames els hw.2 d).mono .right)
  | _, _, .block body, hw, d => (XProg.frames body hw d).block
  | _, _, .loop _ pre c body u, hw, d => by
    simp only [XStmt.within, Bool.and_eq_true] at hw
    exact XFrames.loop .refl .trans c ((tframes_prog pre hw.1.1.1 d).mono (·.left.left))
      ((XProg.frames body hw.1.2 d).mono (·.right.left)) ((tframes_prog u hw.2 d).mono .right)
  | _, _, .doWhile _ body pre c, hw, d => by
    simp only [XStmt.within, Bool.and_eq_true] at hw
    exact XFrames.doWhile .refl .trans c ((XProg.frames body hw.1.1 d).mono .left)
      ((tframes_prog pre hw.1.2 d).mono .right)
  | _, _, .brk, _, _ => xframes_jump .refl .brk
  | _, _, .cont, _, _ => xframes_jump .refl .cont
  | _, _, .ret, _, _ => xframes_jump .refl .ret

/-- A surface sequence within `μ` that succeeds ends in `InFrame` of its start. -/
theorem XProg.frames : {Γ Γ' : Ctx} → (X : XProg C Γ Γ') → XProg.within μ X = true → (d : Nat) →
    XFrames (InFrame μ d (XProg.writesAt d X)) X.ext X.run
  | _, _, .nil, _, _ => fun σ _ h => by cases h; exact InFrame.refl σ
  | _, _, .cons s X, hw, d => by
    simp only [XProg.within, Bool.and_eq_true] at hw
    exact XFrames.seq .trans (fun h => (InFrame.drop s.ext h).right)
      ((XStmt.frames s hw.1 d).mono .left) (XProg.frames X hw.2 (d + s.ext.depth))

end

variable {Γ' : Ctx} {σ : State C Γ}

/-- `Stmt.run_frame` for a surface statement that ends normally, its own locals
popped. -/
theorem XStmt.run_frame (s : XStmt C Γ Γ') (hw : XStmt.within μ s = true) (d : Nat)
    {o : Out C σ.H Γ'} (h : s.run σ = .ok (.normal o)) :
    TGFrame μ σ o.st ∧ TLocAgree d (XStmt.writesAt d s) σ.env (TEnv.drop s.ext o.st.env) :=
  (XStmt.frames s hw d σ _ h).imp_left (·.withEnv o.st.env)

/-- The same frame for one that jumps, whose own locals are popped. -/
theorem XStmt.run_frame_jump (s : XStmt C Γ Γ') (hw : XStmt.within μ s = true) (d : Nat)
    {j : Jump} {o : Out C σ.H Γ} (h : s.run σ = .ok (.jump j o)) :
    TGFrame μ σ o.st ∧ TLocAgree d (XStmt.writesAt d s) σ.env o.st.env :=
  XStmt.frames s hw d σ _ h

/-- **`Prog.run_frame` for a surface sequence that ends normally**, its own locals
popped. -/
theorem XProg.run_frame (X : XProg C Γ Γ') (hw : XProg.within μ X = true) (d : Nat)
    {o : Out C σ.H Γ'} (h : X.run σ = .ok (.normal o)) :
    TGFrame μ σ o.st ∧ TLocAgree d (XProg.writesAt d X) σ.env (TEnv.drop X.ext o.st.env) :=
  (XProg.frames X hw d σ _ h).imp_left (·.withEnv o.st.env)

/-- **The same frame for one that jumps**, whose own locals are popped. -/
theorem XProg.run_frame_jump (X : XProg C Γ Γ') (hw : XProg.within μ X = true) (d : Nat)
    {j : Jump} {o : Out C σ.H Γ} (h : X.run σ = .ok (.jump j o)) :
    TGFrame μ σ o.st ∧ TLocAgree d (XProg.writesAt d X) σ.env o.st.env :=
  XProg.frames X hw d σ _ h

/-- **`Prog.run_frame` for a whole surface body that succeeds**, a `return` out of
it included: the locals are those of its starting context at least `d` deep, but
where `XProg.writesAt d` lists them. -/
theorem XProg.runTop_frame (X : XProg C Γ Γ') (hw : XProg.within μ X = true) (d : Nat)
    {o : Out C σ.H Γ} (h : X.runTop σ = .ok o) :
    TGFrame μ σ o.st ∧ TLocAgree d (XProg.writesAt d X) σ.env o.st.env :=
  (XProg.frames X hw d).runTop h

end Within

/-! ## The modifies set -/

section Keeps

variable {Γ : Ctx}

theorem keeps_drop {Γ₁ : Ctx} {hv : Option (List Name)} (x : Ext Γ Γ₁) {σ τ : State C Γ₁}
    (h : FrameKeeps hv σ τ) : FrameKeeps hv (σ.drop x) (τ.drop x) :=
  (FrameKeeps.envL (σ := σ.drop x) σ.env h).withEnv _

theorem tframes_keeps {Γ' : Ctx} (P : Prog C Γ Γ') :
    TFrames (FrameKeeps P.storeAt) P.ext P.runR := fun _ _ h =>
  (Prog.run_keeps P h).withEnv _

mutual

/-- **A surface statement that succeeds ends in a storage framed by its modifies
set**, at a normal end and at every jump; as in `FrameKeeps`, a set `none` says
nothing. -/
theorem XStmt.keeps : {Γ Γ' : Ctx} → (s : XStmt C Γ Γ') →
    XFrames (FrameKeeps (XStmt.storeAt s)) s.ext s.run
  | _, _, .stmt s => TFrames.stmt fun _ _ h => (Stmt.run_keeps s h).withEnv _
  | _, _, .ite c thn els => ((XProg.keeps thn).mono .unionL).ite c ((XProg.keeps els).mono .unionR)
  | _, _, .block body => (XProg.keeps body).block
  | _, _, .loop _ pre c body u =>
    XFrames.loop (.refl _) .trans c ((tframes_keeps pre).mono (·.unionL.unionL))
      ((XProg.keeps body).mono (·.unionR.unionL)) ((tframes_keeps u).mono .unionR)
  | _, _, .doWhile _ body pre c =>
    XFrames.doWhile (.refl _) .trans c ((XProg.keeps body).mono .unionL)
      ((tframes_keeps pre).mono .unionR)
  | _, _, .brk => xframes_jump (.refl _) .brk
  | _, _, .cont => xframes_jump (.refl _) .cont
  | _, _, .ret => xframes_jump (.refl _) .ret

/-- A surface sequence that succeeds ends in a storage framed by its modifies
set; a set `none` says nothing. -/
theorem XProg.keeps : {Γ Γ' : Ctx} → (X : XProg C Γ Γ') →
    XFrames (FrameKeeps (XProg.storeAt X)) X.ext X.run
  | _, _, .nil => fun σ _ h => by cases h; exact FrameKeeps.refl (some []) σ
  | _, _, .cons s X =>
    XFrames.seq .trans (fun h => (keeps_drop s.ext h).unionR)
      ((XStmt.keeps s).mono .unionL) (XProg.keeps X)

end

variable {Γ' : Ctx} {σ : State C Γ}

/-- `Stmt.run_keeps` for a surface statement that ends normally. -/
theorem XStmt.run_keeps (s : XStmt C Γ Γ') {o : Out C σ.H Γ'} (h : s.run σ = .ok (.normal o)) :
    FrameKeeps (XStmt.storeAt s) σ o.st :=
  (XStmt.keeps s σ _ h).withEnv o.st.env

/-- The same for one that jumps. -/
theorem XStmt.run_keeps_jump (s : XStmt C Γ Γ') {j : Jump} {o : Out C σ.H Γ}
    (h : s.run σ = .ok (.jump j o)) : FrameKeeps (XStmt.storeAt s) σ o.st :=
  XStmt.keeps s σ _ h

/-- **`Prog.run_keeps` for a surface sequence that ends normally.** -/
theorem XProg.run_keeps (X : XProg C Γ Γ') {o : Out C σ.H Γ'} (h : X.run σ = .ok (.normal o)) :
    FrameKeeps (XProg.storeAt X) σ o.st :=
  (XProg.keeps X σ _ h).withEnv o.st.env

/-- **The same for one that jumps.** -/
theorem XProg.run_keeps_jump (X : XProg C Γ Γ') {j : Jump} {o : Out C σ.H Γ}
    (h : X.run σ = .ok (.jump j o)) : FrameKeeps (XProg.storeAt X) σ o.st :=
  XProg.keeps X σ _ h

/-- **A whole surface body that succeeds ends in a storage framed by its modifies
set**, a `return` out of it included; a set `none` says nothing. -/
theorem XProg.runTop_keeps (X : XProg C Γ Γ') {o : Out C σ.H Γ} (h : X.runTop σ = .ok o) :
    FrameKeeps (XProg.storeAt X) σ o.st :=
  (XProg.keeps X).runTop h

end Keeps

/-! ## Axioms -/

/-- info: 'Solidity.SurfaceFrame.surface_within' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Solidity.SurfaceFrame.surface_within
/-- info: 'Solidity.SurfaceFrame.surface_writesAt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Solidity.SurfaceFrame.surface_writesAt
/-- info: 'Solidity.SurfaceFrame.surface_storeAt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Solidity.SurfaceFrame.surface_storeAt
/-- info: 'Solidity.SurfaceFrame.XStmt.run_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.SurfaceFrame.XStmt.run_frame
/-- info: 'Solidity.SurfaceFrame.XStmt.run_frame_jump' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.SurfaceFrame.XStmt.run_frame_jump
/-- info: 'Solidity.SurfaceFrame.XProg.run_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.SurfaceFrame.XProg.run_frame
/-- info: 'Solidity.SurfaceFrame.XProg.run_frame_jump' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.SurfaceFrame.XProg.run_frame_jump
/-- info: 'Solidity.SurfaceFrame.XProg.runTop_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.SurfaceFrame.XProg.runTop_frame
/-- info: 'Solidity.SurfaceFrame.XStmt.run_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.SurfaceFrame.XStmt.run_keeps
/-- info: 'Solidity.SurfaceFrame.XStmt.run_keeps_jump' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.SurfaceFrame.XStmt.run_keeps_jump
/-- info: 'Solidity.SurfaceFrame.XProg.run_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.SurfaceFrame.XProg.run_keeps
/-- info: 'Solidity.SurfaceFrame.XProg.run_keeps_jump' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.SurfaceFrame.XProg.run_keeps_jump
/-- info: 'Solidity.SurfaceFrame.XProg.runTop_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.SurfaceFrame.XProg.runTop_keeps

end Solidity.SurfaceFrame

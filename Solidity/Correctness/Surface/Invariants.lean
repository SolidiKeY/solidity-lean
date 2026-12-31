import Solidity.Semantics.NoPanic
import Solidity.Semantics.Surface.Run
import Solidity.Typing.Fits

/-!
# Surface runs keep the storage invariants, and only an `assert` panics

`Typing/HeredRun.lean` proves that an intrinsic run keeps every storage
invariant `heredInv C P` with `HeredRun P G`, `G` holding at every storage
reference's type; `Semantics/NoPanic.lean` that one with `Prog.asserts` false
does not panic.  Here both are proved for the surface
run (`Semantics/Surface/Run.lean`) directly, by induction on the surface
syntax: nothing here uses the loop lowering or its correctness.

* `RunInv.XKeeps`: a surface step keeps an invariant when the state of a
  normal end and the state of every jump satisfy it if the start state does.
* `XStmt.keeps_all`, `XProg.keeps_all`: every surface statement and sequence
  keeps what `Stmt.keeps_all` covers, under its hypotheses; `XProg.runTop_all`
  concludes it for a whole body, and `XProg.runTop_canon`,
  `XProg.runTop_tight`, `XProg.runTop_bnd` are its three instances.
* `XProg.asserts`: `Prog.asserts` on the surface, a loop's condition prefix and
  update included; as there, a recursive call counts as an `assert` and a
  `try`'s callee body is not looked at.  `XProg.runTop_noPanic`: when it is
  false no run ends in `panic`.
-/

namespace Solidity

variable {C : Contract}

/-! ## Keeping an invariant -/

/-- The state a surface statement ends in, normally or by a jump, satisfies
the invariant. -/
def XOut.Holds (I : RunInv C) {H : HTy} {Γ Γ' : Ctx} : XOut C H Γ Γ' → Prop
  | .normal o => I.HoldsT o.st
  | .jump _ o => I.HoldsT o.st

namespace RunInv

/-- A surface step keeps an invariant: from a state that satisfies it, the
state of a normal end and the state of every jump satisfy it. -/
def XKeeps {Γ Γ' : Ctx} (I : RunInv C) (s : XStep C Γ Γ') : Prop :=
  ∀ (σ : State C Γ) (r : XOut C σ.H Γ Γ'), I.HoldsT σ → s σ = .ok r → r.Holds I

variable {I : RunInv C} {Γ : Ctx}

theorem xkeeps_stmt {Γ' : Ctx} {s : TStep C Γ Γ'} (hs : I.TKeeps s) :
    I.XKeeps (XRun.stmt s) := by
  intro σ r hσ h
  obtain ⟨o, ho, rfl⟩ := tmap_ok_inv h
  exact hs σ o hσ ho

theorem xkeeps_jump {Γ' : Ctx} (j : Jump) : I.XKeeps (XRun.jump j : XStep C Γ Γ') := by
  intro σ r hσ h
  cases h
  exact hσ

theorem xkeeps_nil : I.XKeeps (fun σ : State C Γ => .ok (.normal ⟨σ, List.prefix_refl _⟩)) := by
  intro σ r hσ h
  cases h
  exact hσ

theorem xkeeps_seq {Γ₁ Γ₂ : Ctx} (x : Ext Γ Γ₁) {s : XStep C Γ Γ₁} {P : XStep C Γ₁ Γ₂}
    (hs : I.XKeeps s) (hP : I.XKeeps P) : I.XKeeps (XRun.seq x s P) := by
  intro σ r hσ h
  unfold XRun.seq at h
  split at h
  · cases h
  · rename_i j o ho
    cases h
    exact hs σ _ hσ ho
  · rename_i o ho
    have h₁ : I.HoldsT o.st := hs σ _ hσ ho
    split at h
    · cases h
    · rename_i o' ho'
      cases h
      exact hP o.st _ h₁ ho'
    · rename_i j o' ho'
      cases h
      exact HoldsT.drop (hP o.st _ h₁ ho') x

theorem holds_scope {H : HTy} {Γ₁ : Ctx} (x : Ext Γ Γ₁) {t : TRes (XOut C H Γ Γ₁)}
    (ht : ∀ r, t = .ok r → r.Holds I) {r : XOut C H Γ Γ} (h : XRun.scope x t = .ok r) :
    r.Holds I := by
  obtain ⟨r₁, h₁, rfl⟩ := tmap_ok_inv h
  cases r₁ with
  | normal o => exact HoldsT.drop (ht _ h₁) x
  | jump j o => exact ht _ h₁

theorem xkeeps_block {Γ₁ : Ctx} (x : Ext Γ Γ₁) {body : XStep C Γ Γ₁} (hb : I.XKeeps body) :
    I.XKeeps (XRun.block x body) :=
  fun σ _ hσ h => holds_scope x (hb σ · hσ) h

theorem xkeeps_ite {Γ₁ Γ₂ : Ctx} (c : Val C Γ .bool) (x₁ : Ext Γ Γ₁) {thn : XStep C Γ Γ₁}
    (x₂ : Ext Γ Γ₂) {els : XStep C Γ Γ₂} (ht : I.XKeeps thn) (he : I.XKeeps els) :
    I.XKeeps (XRun.ite c x₁ thn x₂ els) := by
  intro σ r hσ h
  obtain ⟨v, _, h⟩ := tbind_ok_inv h
  split at h
  · exact holds_scope x₁ (ht σ · hσ) h
  · exact holds_scope x₂ (he σ · hσ) h

/-! ### The parts of a turn -/

theorem holds_cond {H : HTy} {Γc : Ctx} (x : Ext Γ Γc) {pre : TStep C Γ Γc}
    (hp : I.TKeeps pre) (c : Val C Γc .bool) {o : Out C H Γ} (ho : I.HoldsT o.st)
    {r : Out C H Γ × Bool} (h : XRun.cond x pre c o = .ok r) : I.HoldsT r.1.st := by
  obtain ⟨oc, hoc, h⟩ := tbind_ok_inv h
  obtain ⟨v, _, h⟩ := tbind_ok_inv h
  cases h
  exact HoldsT.drop (hp o.st oc ho hoc) x

theorem holds_turn {H : HTy} {Γ₁ : Ctx} (x : Ext Γ Γ₁) {body : XStep C Γ Γ₁}
    (hb : I.XKeeps body) {o : Out C H Γ} (ho : I.HoldsT o.st) {r : Out C H Γ × Stop}
    (h : XRun.turn x body o = .ok r) : I.HoldsT r.1.st := by
  obtain ⟨r₁, h₁, rfl⟩ := tmap_ok_inv h
  have hr := hb o.st r₁ ho h₁
  cases r₁ with
  | normal o' => exact HoldsT.drop hr x
  | jump j o' => cases j <;> exact hr

theorem holds_upd {H : HTy} {Γu : Ctx} (x : Ext Γ Γu) {u : TStep C Γ Γu} (hu : I.TKeeps u)
    {o r : Out C H Γ} (ho : I.HoldsT o.st) (h : XRun.upd x u o = .ok r) : I.HoldsT r.st := by
  obtain ⟨o', ho', rfl⟩ := tmap_ok_inv h
  exact HoldsT.drop (hu o.st o' ho ho') x

/-- A loop whose turn keeps the invariant ends in a state that satisfies it,
by the induction principle of `TLoop.run`. -/
theorem holds_leave {H : HTy} {step : Out C H Γ × Stop → TRes (Out C H Γ × Stop)}
    {c : Out C H Γ × Stop → Bool}
    (hstep : ∀ x y, I.HoldsT x.1.st → step x = .ok y → I.HoldsT y.1.st)
    {x : Out C H Γ × Stop} (hx : I.HoldsT x.1.st) {r : XOut C H Γ Γ}
    (h : XRun.leave (TLoop.run step (fun x => .ok (c x)) x) = .ok r) : r.Holds I := by
  obtain ⟨y, hy, rfl⟩ := tmap_ok_inv h
  have key : I.HoldsT y.1.st := by
    refine TLoop.run_induct (P := fun x : Out C H Γ × Stop => I.HoldsT x.1.st)
      (Q := fun t => ∀ y, t = .ok y → I.HoldsT y.1.st) hx (fun z hz => ?_)
      (fun _ h => nomatch h) y hy
    simp only [TLoop.step]
    cases c z with
    | false => exact fun _ h => by cases h; exact hz
    | true =>
      dsimp only
      cases hs : step z with
      | error => exact fun _ h => nomatch h
      | ok z' => exact hstep z z' hz hs
  obtain ⟨o, k⟩ := y
  cases k <;> exact key

theorem xkeeps_loop {Γc Γ₁ Γu : Ctx} (xc : Ext Γ Γc) {pre : TStep C Γ Γc} (c : Val C Γc .bool)
    (x₁ : Ext Γ Γ₁) {body : XStep C Γ Γ₁} (xu : Ext Γ Γu) {u : TStep C Γ Γu}
    (hp : I.TKeeps pre) (hb : I.XKeeps body) (hu : I.TKeeps u) :
    I.XKeeps (XRun.loop xc pre c x₁ body xu u) := by
  intro σ r hσ h
  refine holds_leave (fun x y hx hy => ?_) hσ h
  obtain ⟨⟨o, b⟩, ho, hy⟩ := tbind_ok_inv hy
  have h₁ := holds_cond xc hp c hx ho
  cases b with
  | false => cases hy; exact h₁
  | true =>
    obtain ⟨⟨o', k⟩, ho', hy⟩ := tbind_ok_inv hy
    have h₂ := holds_turn x₁ hb h₁ ho'
    cases k with
    | go =>
      obtain ⟨o'', ho'', hy⟩ := tbind_ok_inv hy
      cases hy
      exact holds_upd xu hu h₂ ho''
    | done => cases hy; exact h₂
    | ret => cases hy; exact h₂

theorem xkeeps_doWhile {Γ₁ Γc : Ctx} (x₁ : Ext Γ Γ₁) {body : XStep C Γ Γ₁} (xc : Ext Γ Γc)
    {pre : TStep C Γ Γc} (c : Val C Γc .bool) (hb : I.XKeeps body) (hp : I.TKeeps pre) :
    I.XKeeps (XRun.doWhile x₁ body xc pre c) := by
  intro σ r hσ h
  refine holds_leave (fun x y hx hy => ?_) hσ h
  obtain ⟨⟨o', k⟩, ho', hy⟩ := tbind_ok_inv hy
  have h₁ := holds_turn x₁ hb hx ho'
  cases k with
  | go =>
    obtain ⟨⟨o'', b⟩, ho'', hy⟩ := tbind_ok_inv hy
    cases hy
    exact holds_cond xc hp c h₁ ho''
  | done => cases hy; exact h₁
  | ret => cases hy; exact h₁

end RunInv

/-! ## Every surface run keeps the storage invariants -/

section Run

variable {P : Hered} {G : Ty → Prop}

mutual

/-- **A surface statement keeps every invariant `Stmt.keeps_all` covers**,
under the same hypotheses. -/
theorem XStmt.keeps_all (hP : HeredRun P G) (hG : ∀ {U : Ty}, SRef C U → G U) :
    {Γ Γ' : Ctx} → (s : XStmt C Γ Γ') → (heredInv C P).XKeeps s.run
  | _, _, .stmt s => RunInv.xkeeps_stmt (Stmt.keeps_all hP hG s)
  | _, _, .ite c thn els =>
    RunInv.xkeeps_ite c thn.ext els.ext (XProg.keeps_all hP hG thn) (XProg.keeps_all hP hG els)
  | _, _, .block body => RunInv.xkeeps_block body.ext (XProg.keeps_all hP hG body)
  | _, _, .loop _ pre c body u =>
    RunInv.xkeeps_loop pre.ext c body.ext u.ext (Prog.keeps_all hP hG pre)
      (XProg.keeps_all hP hG body) (Prog.keeps_all hP hG u)
  | _, _, .doWhile _ body pre c =>
    RunInv.xkeeps_doWhile body.ext pre.ext c (XProg.keeps_all hP hG body)
      (Prog.keeps_all hP hG pre)
  | _, _, .brk => RunInv.xkeeps_jump .brk
  | _, _, .cont => RunInv.xkeeps_jump .cont
  | _, _, .ret => RunInv.xkeeps_jump .ret

/-- A surface sequence keeps every invariant `Prog.keeps_all` covers. -/
theorem XProg.keeps_all (hP : HeredRun P G) (hG : ∀ {U : Ty}, SRef C U → G U) :
    {Γ Γ' : Ctx} → (X : XProg C Γ Γ') → (heredInv C P).XKeeps X.run
  | _, _, .nil => RunInv.xkeeps_nil
  | _, _, .cons s X =>
    RunInv.xkeeps_seq s.ext (XStmt.keeps_all hP hG s) (XProg.keeps_all hP hG X)

end

/-- **A whole surface body keeps them**, a `return` out of it included: the
step `XProg.runTop` keeps the invariant as an intrinsic step does. -/
theorem XProg.runTop_keeps (hP : HeredRun P G) (hG : ∀ {U : Ty}, SRef C U → G U)
    {Γ Δ : Ctx} (X : XProg C Γ Δ) : (heredInv C P).TKeeps (fun σ => X.runTop σ) := by
  intro σ o hσ h
  obtain ⟨r, hr, rfl⟩ := tmap_ok_inv h
  have hX := XProg.keeps_all hP hG X σ r hσ hr
  cases r with
  | normal o => exact RunInv.HoldsT.drop hX X.ext
  | jump j o => exact hX

/-- `Prog.run_all` for a surface body: its final storage satisfies the predicate. -/
theorem XProg.runTop_all (hP : HeredRun P G) (hG : ∀ {U : Ty}, SRef C U → G U)
    {Γ Δ : Ctx} (X : XProg C Γ Δ) {σ : State C Γ} {o : Out C σ.H Γ}
    (hσ : (heredInv C P).HoldsT σ) (h : X.runTop σ = .ok o) : o.st.storage.All P :=
  (XProg.runTop_keeps hP hG X σ o hσ h).1

end Run

/-- `Prog.run_canon` for a surface body. -/
theorem XProg.runTop_canon {Γ Δ : Ctx} (X : XProg C Γ Δ) {σ : State C Γ} {o : Out C σ.H Γ}
    (hσ : (canonInv C).HoldsT σ) (h : X.runTop σ = .ok o) : o.st.storage.Canon :=
  XProg.runTop_all canonH_run (fun _ => trivial) X hσ h

/-- `Prog.run_tight` for a surface body. -/
theorem XProg.runTop_tight {Γ Δ : Ctx} (X : XProg C Γ Δ) {σ : State C Γ} {o : Out C σ.H Γ}
    (hσ : (tightInv C).HoldsT σ) (h : X.runTop σ = .ok o) : o.st.storage.Tight :=
  XProg.runTop_all tightH_run SRef.okDeep X hσ h

/-- `Prog.run_bnd` for a surface body. -/
theorem XProg.runTop_bnd {Γ Δ : Ctx} (X : XProg C Γ Δ) {σ : State C Γ} {o : Out C σ.H Γ}
    (hσ : (fitsInv C).HoldsT σ) (h : X.runTop σ = .ok o) : o.st.storage.Bnd :=
  XProg.runTop_all bndH_run (fun _ => trivial) X hσ h

/-! ## Assertions -/

mutual

/-- Whether a surface statement has an `assert`, in the sense of
`Stmt.asserts`: in an intrinsic statement, a branch, a block, a loop's body,
its condition prefix or its update. -/
def XStmt.asserts {Γ Γ' : Ctx} : XStmt C Γ Γ' → Bool
  | .stmt s => s.asserts
  | .ite _ thn els => XProg.asserts thn || XProg.asserts els
  | .block body => XProg.asserts body
  | .loop _ pre _ body u => pre.asserts || XProg.asserts body || u.asserts
  | .doWhile _ body pre _ => XProg.asserts body || pre.asserts
  | .brk | .cont | .ret => false

/-- Whether a surface sequence has an `assert`. -/
def XProg.asserts {Γ Γ' : Ctx} : XProg C Γ Γ' → Bool
  | .nil => false
  | .cons s X => XStmt.asserts s || XProg.asserts X

end

/-- The embedding of an intrinsic sequence has an `assert` exactly when the
sequence has one. -/
theorem Prog.surface_asserts : {Γ Γ' : Ctx} → (P : Prog C Γ Γ') → P.surface.asserts = P.asserts
  | _, _, .nil => rfl
  | _, _, .cons s P => congrArg (s.asserts || ·) (Prog.surface_asserts P)

namespace XRun

variable {Γ : Ctx}

theorem seq_noPanic {Γ₁ Γ₂ : Ctx} (x : Ext Γ Γ₁) {s : XStep C Γ Γ₁} {P : XStep C Γ₁ Γ₂}
    (hs : ∀ σ, (s σ).NoPanic) (hP : ∀ σ, (P σ).NoPanic) (σ : State C Γ) :
    (seq x s P σ).NoPanic := by
  unfold seq
  split
  · rename_i e he
    exact fun h => hs σ (by cases h; exact he)
  · exact TRes.NoPanic.ok _
  · rename_i o _
    split
    · rename_i e he
      exact fun h => hP o.st (by cases h; exact he)
    · exact TRes.NoPanic.ok _
    · exact TRes.NoPanic.ok _

theorem cond_noPanic {H : HTy} {Γc : Ctx} (x : Ext Γ Γc) {pre : TStep C Γ Γc}
    (hp : ∀ σ, (pre σ).NoPanic) (c : Val C Γc .bool) (o : Out C H Γ) :
    (cond x pre c o).NoPanic :=
  (hp o.st).bind fun oc => (c.evalT_noPanic oc.st).bind fun _ => TRes.NoPanic.ok _

theorem loop_noPanic {Γc Γ₁ Γu : Ctx} (xc : Ext Γ Γc) {pre : TStep C Γ Γc}
    (c : Val C Γc .bool) (x₁ : Ext Γ Γ₁) {body : XStep C Γ Γ₁} (xu : Ext Γ Γu)
    {u : TStep C Γ Γu} (hp : ∀ σ, (pre σ).NoPanic) (hb : ∀ σ, (body σ).NoPanic)
    (hu : ∀ σ, (u σ).NoPanic) (σ : State C Γ) : (loop xc pre c x₁ body xu u σ).NoPanic := by
  refine (TLoop.run_noPanic (fun x => ?_) (fun _ => TRes.NoPanic.ok _) _).map _
  refine (cond_noPanic xc hp c x.1).bind fun ⟨o, b⟩ => ?_
  cases b with
  | false => exact TRes.NoPanic.ok _
  | true =>
    refine TRes.NoPanic.bind ((hb o.st).map _) fun ⟨o', k⟩ => ?_
    cases k with
    | go => exact TRes.NoPanic.bind ((hu o'.st).map _) fun _ => TRes.NoPanic.ok _
    | done => exact TRes.NoPanic.ok _
    | ret => exact TRes.NoPanic.ok _

theorem doWhile_noPanic {Γ₁ Γc : Ctx} (x₁ : Ext Γ Γ₁) {body : XStep C Γ Γ₁} (xc : Ext Γ Γc)
    {pre : TStep C Γ Γc} (c : Val C Γc .bool) (hb : ∀ σ, (body σ).NoPanic)
    (hp : ∀ σ, (pre σ).NoPanic) (σ : State C Γ) : (doWhile x₁ body xc pre c σ).NoPanic := by
  refine (TLoop.run_noPanic (fun x => ?_) (fun _ => TRes.NoPanic.ok _) _).map _
  refine TRes.NoPanic.bind ((hb x.1.st).map _) fun ⟨o', k⟩ => ?_
  cases k with
  | go => exact (cond_noPanic xc hp c o').bind fun _ => TRes.NoPanic.ok _
  | done => exact TRes.NoPanic.ok _
  | ret => exact TRes.NoPanic.ok _

end XRun

mutual

/-- **Only an `assert` panics, on the surface too**: a surface statement with
none in it never ends in `panic`. -/
theorem XStmt.run_noPanic : {Γ Γ' : Ctx} → (s : XStmt C Γ Γ') → s.asserts = false →
    ∀ σ : State C Γ, (s.run σ).NoPanic
  | _, _, .stmt s, h, σ => (Stmt.run_noPanic s h σ).map _
  | _, _, .ite c thn els, h, σ => by
    simp only [XStmt.asserts, Bool.or_eq_false_iff] at h
    refine (c.evalT_noPanic σ).bind fun v => ?_
    split
    · exact (XProg.run_noPanic thn h.1 σ).map _
    · exact (XProg.run_noPanic els h.2 σ).map _
  | _, _, .block body, h, σ => (XProg.run_noPanic body h σ).map _
  | _, _, .loop _ pre c body u, h, σ => by
    simp only [XStmt.asserts, Bool.or_eq_false_iff] at h
    exact XRun.loop_noPanic _ c _ _ (Prog.run_noPanic pre h.1.1)
      (XProg.run_noPanic body h.1.2) (Prog.run_noPanic u h.2) σ
  | _, _, .doWhile _ body pre c, h, σ => by
    simp only [XStmt.asserts, Bool.or_eq_false_iff] at h
    exact XRun.doWhile_noPanic _ _ c (XProg.run_noPanic body h.1) (Prog.run_noPanic pre h.2) σ
  | _, _, .brk, _, _ => TRes.NoPanic.ok _
  | _, _, .cont, _, _ => TRes.NoPanic.ok _
  | _, _, .ret, _, _ => TRes.NoPanic.ok _

/-- A surface sequence with no `assert` in it never ends in `panic`. -/
theorem XProg.run_noPanic : {Γ Γ' : Ctx} → (X : XProg C Γ Γ') → X.asserts = false →
    ∀ σ : State C Γ, (X.run σ).NoPanic
  | _, _, .nil, _, _ => TRes.NoPanic.ok _
  | _, _, .cons s X, h, σ => by
    simp only [XProg.asserts, Bool.or_eq_false_iff] at h
    exact XRun.seq_noPanic _ (XStmt.run_noPanic s h.1) (XProg.run_noPanic X h.2) σ

end

/-- **A surface body without assertions (`XProg.asserts` false) never ends in
`panic`**, from any typed state. -/
theorem XProg.runTop_noPanic {Γ Δ : Ctx} (X : XProg C Γ Δ) (h : X.asserts = false)
    (σ : State C Γ) : (X.runTop σ).NoPanic :=
  (XProg.run_noPanic X h σ).map _

/-! ## Axioms -/

/-- info: 'Solidity.XStmt.keeps_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.XStmt.keeps_all

/-- info: 'Solidity.XProg.keeps_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.XProg.keeps_all

/-- info: 'Solidity.XProg.runTop_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.XProg.runTop_keeps

/-- info: 'Solidity.XProg.runTop_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.XProg.runTop_all

/-- info: 'Solidity.XProg.runTop_canon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.XProg.runTop_canon

/-- info: 'Solidity.XProg.runTop_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.XProg.runTop_tight

/-- info: 'Solidity.XProg.runTop_bnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.XProg.runTop_bnd

/-- info: 'Solidity.Prog.surface_asserts' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Solidity.Prog.surface_asserts

/-- info: 'Solidity.XStmt.run_noPanic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.XStmt.run_noPanic

/-- info: 'Solidity.XProg.run_noPanic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.XProg.run_noPanic

/-- info: 'Solidity.XProg.runTop_noPanic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.XProg.runTop_noPanic

end Solidity

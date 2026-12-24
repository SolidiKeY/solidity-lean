import Solidity.Calculus.WkOver
import Solidity.Semantics.Surface.Lower

/-!
# The simulation relation of the surface loop lowering

The interface of the proof of `LowerLoopsCorrect` (`Surface/Lower.lean`;
plan in `docs/audits/one-source-semantics.md`).

* `Sim`: a source result over `Γ → Γ'` and a target result over
  `Γt → Γt'` agree: equal halts, or the source state is the target's thinned
  and the target flags name the source's completion (`Flags.At`), every other
  hidden Boolean local unchanged (`Left.keep`).
* `StmtOk s`, `ProgOk X`: every successful lowering of `s`, `X` under hidden,
  distinct flags (`Flags.Ok`) is in `Sim` with it, from every state whose
  flags are clear; for `X`, once both sides have popped their own locals.
* The proof's cases, each taking its sub-programs' hypotheses as arguments:
  `StmtCases`, `SeqCases`, `ForCase`, `DoWhileCase`.  **They are stated here,
  not proved.**
* What is proved: the introduction and elimination of `Sim`, the start state
  (`Flags.at_start`, `Flags.ok_start`), `ProgOk.lowerLoops_run` (the equality
  of `LowerLoopsCorrect` from `ProgOk` of the body), and
  `lowerLoopsCorrect_of_cases` (the cases, bundled as `LowerCases`, give `LowerLoopsCorrect`).
-/

namespace Solidity

variable {C : Contract}

namespace XLower

variable {Γ Γ' Γt Γt' : Ctx}

/-! ## Flags -/

/-- `i` is a flag of `f`. -/
def Flags.Has (f : Flags Γt) (i : Idx Γt (.val .bool)) : Prop :=
  i = f.ret ∨ ∃ p, f.loop = some p ∧ (i = p.1 ∨ i = p.2)

/-- The thinning drops the Boolean local `i`: no source local is there. -/
def Hidden (th : Thin Γ Γt) (i : Idx Γt (.val .bool)) : Prop :=
  ∀ j : Idx Γ (.val .bool), j.wk th ≠ i

/-- The flags are hidden from the source and pairwise different. -/
structure Flags.Ok (th : Thin Γ Γt) (f : Flags Γt) : Prop where
  hidden : ∀ i, f.Has i → Hidden th i
  brk_ne_ret : ∀ p, f.loop = some p → p.1 ≠ f.ret
  cont_ne_ret : ∀ p, f.loop = some p → p.2 ≠ f.ret
  brk_ne_cont : ∀ p, f.loop = some p → p.1 ≠ p.2

/-- The flags name the completion `c` (`none`: normal): the flag of `c` is
set and the others are clear.  Outside every loop `c` is no `break` and no
`continue`. -/
structure Flags.At (f : Flags Γt) (c : Option Jump) (σt : State C Γt) : Prop where
  ret : TEnv.get f.ret σt.env = (c == some .ret)
  loop : ∀ p, f.loop = some p →
    TEnv.get p.1 σt.env = (c == some .brk) ∧ TEnv.get p.2 σt.env = (c == some .cont)
  top : f.loop = none → c ≠ some .brk ∧ c ≠ some .cont

/-- Where a lowered program run from `σt` leaves the target's own Boolean
locals, its pushed locals popped (`σt'`): the flags at `c`, and every other
hidden one (an outer loop's `break`, `continue` and `go`) as in `σt`. -/
structure Left (th : Thin Γ Γt) (f : Flags Γt) (σt : State C Γt) (c : Option Jump)
    (σt' : State C Γt) : Prop where
  flags : f.At c σt'
  keep : ∀ i, Hidden th i → ¬ f.Has i →
    (TEnv.get i σt'.env : PrimTy.bool.Denote) = TEnv.get i σt.env

/-! ## The relation of results -/

/-- **The simulation relation.**  A source result from `Γ` to `Γ'` against
the target's from `σt` over `Γt`, which pushed `e'` to reach `Γt'`:
* a halt is the same halt;
* a normal end over `Γ'` is the target's end thinned by `th'`, the flags clear;
* a jump, whose state is over `Γ`, is the target's end with `e'` popped and
  thinned by `th`, the jump's flag set. -/
def Sim (th : Thin Γ Γt) (f : Flags Γt) (th' : Thin Γ' Γt') (e' : Ext Γt Γt') (σt : State C Γt) :
    TRes (XOut C σt.H Γ Γ') → TRes (Out C σt.H Γt') → Prop
  | .error h, .error h' => h = h'
  | .ok (.normal a), .ok b => a = ⟨b.st.thin th', b.ext⟩ ∧ Left th f σt none (b.st.drop e')
  | .ok (.jump j a), .ok b =>
    a = ⟨(b.st.drop e').thin th, b.ext⟩ ∧ Left th f σt (some j) (b.st.drop e')
  | _, _ => False

namespace Sim

variable {th : Thin Γ Γt} {f : Flags Γt} {th' : Thin Γ' Γt'} {e' : Ext Γt Γt'} {σt : State C Γt}
  {r : TRes (XOut C σt.H Γ Γ')} {rt : TRes (Out C σt.H Γt')}

theorem error (h : THalt) : Sim th f th' e' σt (.error h) (.error h) := rfl

theorem normal (b : Out C σt.H Γt') (hb : Left th f σt none (b.st.drop e')) :
    Sim th f th' e' σt (.ok (.normal ⟨b.st.thin th', b.ext⟩)) (.ok b) := ⟨rfl, hb⟩

theorem jump (j : Jump) (b : Out C σt.H Γt') (hb : Left th f σt (some j) (b.st.drop e')) :
    Sim th f th' e' σt (.ok (.jump j ⟨(b.st.drop e').thin th, b.ext⟩)) (.ok b) := ⟨rfl, hb⟩

/-- The results halt together, with the same halt. -/
theorem error_iff (hs : Sim th f th' e' σt r rt) (h : THalt) : r = .error h ↔ rt = .error h := by
  rcases r with h₁ | (a | ⟨j, a⟩) <;> rcases rt with h₂ | b
  · cases (show h₁ = h₂ from hs)
    exact ⟨fun hr => congrArg _ (Except.error.inj hr), fun hr => congrArg _ (Except.error.inj hr)⟩
  all_goals first | exact hs.elim | exact ⟨nofun, nofun⟩

/-- From the source: where it ends normally, the target ends. -/
theorem of_normal {a : Out C σt.H Γ'} (hs : Sim th f th' e' σt (.ok (.normal a)) rt) :
    ∃ b, rt = .ok b ∧ a = ⟨b.st.thin th', b.ext⟩ ∧ Left th f σt none (b.st.drop e') := by
  cases rt with
  | error => exact hs.elim
  | ok b => exact ⟨b, rfl, hs⟩

/-- From the source: where it jumps, the target ends. -/
theorem of_jump {j : Jump} {a : Out C σt.H Γ} (hs : Sim th f th' e' σt (.ok (.jump j a)) rt) :
    ∃ b, rt = .ok b ∧ a = ⟨(b.st.drop e').thin th, b.ext⟩ ∧
      Left th f σt (some j) (b.st.drop e') := by
  cases rt with
  | error => exact hs.elim
  | ok b => exact ⟨b, rfl, hs⟩

/-- From the target: where it ends, the source ends normally or jumps. -/
theorem of_ok {b : Out C σt.H Γt'} (hs : Sim th f th' e' σt r (.ok b)) :
    (r = .ok (.normal ⟨b.st.thin th', b.ext⟩) ∧ Left th f σt none (b.st.drop e')) ∨
      ∃ j, r = .ok (.jump j ⟨(b.st.drop e').thin th, b.ext⟩) ∧
        Left th f σt (some j) (b.st.drop e') := by
  rcases r with h | (a | ⟨j, a⟩)
  · exact hs.elim
  · obtain ⟨rfl, hb⟩ := hs
    exact .inl ⟨rfl, hb⟩
  · obtain ⟨rfl, hb⟩ := hs
    exact .inr ⟨j, rfl, hb⟩

end Sim

/-! ## What a lowering has to satisfy -/

/-- **A lowered statement simulates its source** (`StmtOk` asks this of every
successful lowering under hidden, distinct flags):
* `over`: the target's scope pops what the source's does, the thinning kept;
* `noJump`: a statement reported to set no flag never jumps, so the rest of
  its sequence needs no guard;
* `sim`: from every target state with clear flags, its run is in `Sim` with
  the source's run from the thinned state. -/
structure StmtOkAt {Γ Γ' Γt Γt' : Ctx} (s : XStmt C Γ Γ') (th : Thin Γ Γt) (f : Flags Γt)
    (th' : Thin Γ' Γt') (s' : Prog C Γt Γt') (may : Bool) : Prop where
  over : Thin.Over s.ext th s'.ext th'
  noJump : may = false → ∀ (σ : State C Γ) (j : Jump) (o : Out C σ.H Γ), s.run σ ≠ .ok (.jump j o)
  sim : ∀ σt : State C Γt, f.At none σt →
    Sim th f th' s'.ext σt (s.run (σt.thin th)) (s'.run σt)

/-- `StmtOkAt` of every successful lowering of `s` under hidden, distinct
flags. -/
def StmtOk {Γ Γ' : Ctx} (s : XStmt C Γ Γ') : Prop :=
  ∀ ⦃Γt Γt' : Ctx⦄ (th : Thin Γ Γt) (f : Flags Γt) (th' : Thin Γ' Γt') (s' : Prog C Γt Γt')
    (may : Bool), f.Ok th → s.lower th f = .ok ⟨Γt', th', s', may⟩ → StmtOkAt s th f th' s' may

/-- **A lowered sequence simulates its source**: lowered under hidden,
distinct flags, from every target state with clear flags, both results with their own locals popped are in `Sim`.  The
locals are popped because a guard ends the target's scope early: after a
statement that may set a flag, the source's later locals have no counterpart in `Γt'`. -/
def ProgOk {Γ Δ : Ctx} (X : XProg C Γ Δ) : Prop :=
  ∀ ⦃Γt Γt' : Ctx⦄ (th : Thin Γ Γt) (f : Flags Γt) (P' : Prog C Γt Γt'),
    f.Ok th → X.lower th f = .ok ⟨Γt', P'⟩ → ∀ σt : State C Γt, f.At none σt →
      Sim th f th .refl σt (XRun.scope X.ext (X.run (σt.thin th)))
        ((P'.run σt).map (Out.drop P'.ext))

/-! ## The cases -/

/-- The statements that are no loop (plan step ss4b). -/
structure StmtCases (C : Contract) : Prop where
  stmt : ∀ {Γ Γ' : Ctx} (s : Stmt C Γ Γ'), StmtOk (.stmt s)
  ite : ∀ {Γ Γ₁ Γ₂ : Ctx} (c : Val C Γ .bool) (thn : XProg C Γ Γ₁) (els : XProg C Γ Γ₂),
    ProgOk thn → ProgOk els → StmtOk (.ite c thn els)
  block : ∀ {Γ Γ₁ : Ctx} (body : XProg C Γ Γ₁), ProgOk body → StmtOk (.block body)
  brk : ∀ {Γ : Ctx}, StmtOk (.brk : XStmt C Γ Γ)
  cont : ∀ {Γ : Ctx}, StmtOk (.cont : XStmt C Γ Γ)
  ret : ∀ {Γ : Ctx}, StmtOk (.ret : XStmt C Γ Γ)

/-- The sequences (plan step ss4s). -/
structure SeqCases (C : Contract) : Prop where
  nil : ∀ {Γ : Ctx}, ProgOk (.nil : XProg C Γ Γ)
  cons : ∀ {Γ Γ₁ Γ₂ : Ctx} (s : XStmt C Γ Γ₁) (P : XProg C Γ₁ Γ₂),
    StmtOk s → ProgOk P → ProgOk (.cons s P)

/-- `for` (plan step ss4c).  The body's hypothesis is used at the loop's own
flags, `(inner f).ext pre'.ext`, under the thinning past them. -/
def ForCase (C : Contract) : Prop :=
  ∀ {Γ Γc Γ₁ Γu : Ctx} (a : LoopAnn C Γ) (pre : Prog C Γ Γc) (c : Val C Γc .bool)
    (body : XProg C Γ Γ₁) (upd : Prog C Γ Γu), ProgOk body → StmtOk (.loop a pre c body upd)

/-- `do … while` (plan step ss4d).  The body's hypothesis is used at
`inner f`, under the thinning `past th`. -/
def DoWhileCase (C : Contract) : Prop :=
  ∀ {Γ Γ₁ Γc : Ctx} (a : LoopAnn C Γ) (body : XProg C Γ Γ₁) (pre : Prog C Γ Γc)
    (c : Val C Γc .bool), ProgOk body → StmtOk (.doWhile a body pre c)

/-- All the cases. -/
structure LowerCases (C : Contract) : Prop where
  stmts : StmtCases C
  seqs : SeqCases C
  forLoop : ForCase C
  doWhile : DoWhileCase C

mutual

/-- The cases give every statement. -/
theorem LowerCases.stmtOk (h : LowerCases C) : {Γ Γ' : Ctx} → (s : XStmt C Γ Γ') → StmtOk s
  | _, _, .stmt s => h.stmts.stmt s
  | _, _, .ite c thn els => h.stmts.ite c thn els (h.progOk thn) (h.progOk els)
  | _, _, .block body => h.stmts.block body (h.progOk body)
  | _, _, .loop a pre c body upd => h.forLoop a pre c body upd (h.progOk body)
  | _, _, .doWhile a body pre c => h.doWhile a body pre c (h.progOk body)
  | _, _, .brk => h.stmts.brk
  | _, _, .cont => h.stmts.cont
  | _, _, .ret => h.stmts.ret

/-- The cases give every sequence. -/
theorem LowerCases.progOk (h : LowerCases C) : {Γ Δ : Ctx} → (X : XProg C Γ Δ) → ProgOk X
  | _, _, .nil => h.seqs.nil
  | _, _, .cons s P => h.seqs.cons s P (h.stmtOk s) (h.progOk P)

end

/-! ## The top level -/

/-- The flags of a body: the `return` flag on top, no loop. -/
theorem Flags.ok_start {Γ : Ctx} :
    Flags.Ok (.drop .refl) (⟨.here, none⟩ : Flags (.val .bool :: Γ)) where
  hidden
    | _, .inl h, _, hj => nomatch hj.trans h
    | _, .inr ⟨_, h, _⟩, _, _ => nomatch h
  brk_ne_ret _ h := nomatch h
  cont_ne_ret _ h := nomatch h
  brk_ne_cont _ h := nomatch h

/-- They are clear once `return` is declared `false`. -/
theorem Flags.at_start {Γ : Ctx} (σ : State C Γ) :
    (⟨.here, none⟩ : Flags (.val .bool :: Γ)).At none (σ.push (t := .val .bool) false) where
  ret := rfl
  loop _ h := nomatch h
  top _ := ⟨nofun, nofun⟩

/-- **The reduction**: a body whose lowering simulates it runs, lowered, as
the surface body. -/
theorem ProgOk.lowerLoops_run {Γ Δ : Ctx} {X : XProg C Γ Δ} (hX : ProgOk X) {s : Stmt C Γ Γ}
    (h : X.lowerLoops = .ok s) (σ : State C Γ) : s.run σ = X.runTop σ := by
  unfold XProg.lowerLoops at h
  cases hl : X.lower (.drop .refl) ⟨.here, none⟩ with
  | error e => rw [hl] at h; cases h
  | ok r =>
    obtain ⟨Γt, P'⟩ := r
    rw [hl] at h
    cases h
    have hsim := hX _ _ P' Flags.ok_start hl _ (Flags.at_start σ)
    have hrun : (Stmt.block (.cons (.declLocal .bool (.user "ret")
          (some (.simple (.bool false)))) P')).run σ =
        ((P'.run (σ.push (t := .val .bool) false)).map (Out.drop P'.ext)).map
          fun b => (⟨b.st.thin (.drop .refl), b.ext⟩ : Out C σ.H Γ) := by
      generalize hd : (Stmt.declLocal .bool (.user "ret") (some (.simple (.bool false))) :
        Stmt C Γ (.val .bool :: Γ)) = d
      have he : d.ext = .push .refl := by subst hd; rfl
      have hr : d.run σ = .ok ⟨σ.push (t := .val .bool) false, List.prefix_refl _⟩ := by
        subst hd; rfl
      have hc := Prog.run_cons_ok (P := P') hr
      show TRun.block (d.ext.trans P'.ext) (Prog.cons d P').runR σ = _
      simp only [Prog.run] at hc ⊢
      rw [TRun.block, hc, he]
      cases P'.runR (σ.push (t := .val .bool) false) with
      | error => rfl
      | ok b =>
        simp only [Except.map, State.drop, TEnv.drop_trans]
        rfl
    rw [hrun]
    change Sim _ _ _ _ (σ.push (t := .val .bool) false) (XRun.scope X.ext (X.run σ)) _ at hsim
    unfold XProg.runTop
    revert hsim
    generalize (P'.run (σ.push (t := .val .bool) false)).map (Out.drop P'.ext) = rt
    rcases X.run σ with e | (a | ⟨j, a⟩) <;> rcases rt with e' | b <;> intro hsim
    · exact congrArg _ (show e = e' from hsim).symm
    all_goals first | exact hsim.elim | exact congrArg Except.ok hsim.1.symm

/-- **The cases give the goal.** -/
theorem lowerLoopsCorrect_of_cases (h : ∀ C, LowerCases C) : LowerLoopsCorrect :=
  fun C _ _ X _ σ hs => ((h C).progOk X).lowerLoops_run hs σ

end XLower

/-- info: 'Solidity.XLower.ProgOk.lowerLoops_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms XLower.ProgOk.lowerLoops_run
/-- info: 'Solidity.XLower.lowerLoopsCorrect_of_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms XLower.lowerLoopsCorrect_of_cases

end Solidity

import Solidity.Examples.Semantics.Surface.Fuel
import Solidity.Semantics.Surface.LowerCorrect.ForTarget
import Solidity.Semantics.Surface.LowerCorrect.SourceTurn

/-!
# The invariant of a lowered surface loop, on four loops

What a later step should generate, `I` the source invariant (`exitInv`):
`¬cnt ∧ (go → ¬brk ∧ ¬ret ∧ I) ∧ (brk ∨ ret → B) ∧ (¬go ∧ ¬brk ∧ ¬ret → E)`.
`E` is `I ∧ ¬c` if the condition has no effect, else a fact the source must
give; `B`, what holds after a jump out, must be given too.  Here `go → I` holds
at every head, but what it gives at the exit holds of every state (`goInv_exit`).

Checked on `for`/`while` loops over two `uint` locals (not `do … while`), one
each with `break`, `return`, `continue` and a condition with an effect
(`break_checked`, `ret_checked`, `cont_checked`, `eff_checked`).  From every
state with `I`, the source loop has `I` at every head it goes on from
(`Checked.source_head`); the lowered one has `go → I` and `exitInv` at every
head (`Checked.goInv_head`, `exitInv_head`), and `exitInv` gives the
postcondition where it ends (`Checked.exitInv_post`, `run_post`).
The weakened `I`, which the lowering keeps, fails at a head after `break`,
`return` or a false condition with an effect (`weakened_fails`).  In the
`continue` loop it holds at every head (`cont_weakened_holds`), but does not
give the postcondition (`cont_weakened_exit`).  A turn need not keep `go → I` where
`cnt` is set (`goInv_not_kept`).
-/

namespace Solidity.LoweredInvariant

open SurfaceFuel XLower

open Lean Meta Elab Tactic in
/-- Closes `a = b` by `Eq.refl a`, left to the kernel. -/
local elab "kernel_rfl" : tactic => do
  let g ← getMainGoal
  let some (_, a, _) := (← instantiateMVars (← whnfR (← g.getType))).eq?
    | throwError "not an equation"
  g.assign (← mkEqRefl a)

/-- The states at the head of a loop started at `a`. -/
inductive Head {α : Type} (body : α → TRes α) (c : α → TRes Bool) (a : α) : α → Prop
  | start : Head body c a a
  | step {x y : α} (h : Head body c a x) (hc : c x = .ok true) (hb : body x = .ok y) :
      Head body c a y

/-! ## Invariants of the lowered loop -/

/-- The lowered loop's context: `go`, `continue`, `break`, `return`, `x`, `y`. -/
abbrev LG : Ctx := loopCtx (.val .bool :: G)

/-- The source context thinned into it. -/
abbrev th : Thin G LG := past (.drop .refl)

/-- The `return` flag at the lowered head. -/
abbrev retIx : Idx LG (.val .bool) := .there (.there (.there .here))

/-- `v` is true at `σ`. -/
def Holds {Γ : Ctx} (v : Val C0 Γ .bool) (σ : State C0 Γ) : Prop := v.evalT σ = .ok true

def vor {Γ : Ctx} (a b : Val C0 Γ .bool) : Val C0 Γ .bool := .binop .or rfl rfl a b

/-- `go → I`, the audit's proposal. -/
def goInv (I : Val C0 G .bool) : Val C0 LG .bool := vor (vnot (flag go)) (I.wk th)

/-- The invariant a later step should generate (module docstring): `I` while
the loop goes on, `E` after a false condition, `B` after a jump. -/
def exitInv (I E B : Val C0 G .bool) : Val C0 LG .bool :=
  vand (vnot (flag cntIx)) (vand (vor (vnot (flag go)) (vand (goOn retIx brkIx) (I.wk th)))
    (vand (vor (goOn retIx brkIx) (B.wk th))
      (vor (flag go) (vor (vnot (goOn retIx brkIx)) (E.wk th)))))

/-- `x` and `y` over any storage, heap and transaction. -/
def at_ (σ : State C0 []) (a b : PrimTy.uint.Denote) : State C0 G :=
  (σ.push (t := .val .uint) b).push (t := .val .uint) a

/-- The same at the lowered head, with its flags. -/
def low (σ : State C0 G) (go cnt brk ret : Bool) : State C0 LG :=
  (((σ.push (t := .val .bool) ret).push (t := .val .bool) brk).push
    (t := .val .bool) cnt).push (t := .val .bool) go

theorem at_surj (σ : State C0 G) : ∃ ρ a b, σ = at_ ρ a b :=
  ⟨{ σ with env := () }, σ.env.1, σ.env.2.1, rfl⟩
theorem low_surj (τ : State C0 LG) : ∃ σ g k b r, τ = low σ g k b r :=
  ⟨{ τ with env := τ.env.2.2.2.2 }, τ.env.1, τ.env.2.1, τ.env.2.2.1, τ.env.2.2.2.1, rfl⟩

/-- A source condition weakened to the lowered head reads the source state. -/
theorem eval_wk (v : Val C0 G .bool) (σ : State C0 G) (g k b r : Bool) :
    (v.wk th).evalT (low σ g k b r) = v.evalT σ :=
  Val.evalT_wk th σ (low σ g k b r).env v

variable {Γ : Ctx} {a b : Val C0 Γ .bool} {σ : State C0 Γ} {i : Bool}

theorem holds_ok (h : a.evalT σ = .ok i) : Holds a σ ↔ i = true := by
  rw [Holds, h, Except.ok.injEq]

theorem holds_and : Holds (vand a b) σ ↔ Holds a σ ∧ Holds b σ := by
  simp only [Holds, vand, Val.evalT]
  rcases a.evalT σ with _ | _ | _ <;> rcases b.evalT σ with _ | _ | _ <;>
    first | exact iff_of_true rfl ⟨rfl, rfl⟩ | exact iff_of_false nofun nofun

theorem holds_or (h : a.evalT σ = .ok i) : Holds (vor a b) σ ↔ i = true ∨ Holds b σ := by
  simp only [Holds, vor, Val.evalT, h]
  cases i <;> rcases b.evalT σ with _ | _ | _ <;> first
    | exact iff_of_true rfl (.inl rfl) | exact iff_of_true rfl (.inr rfl)
    | exact iff_of_false nofun nofun

theorem goInv_iff {I : Val C0 G .bool} {σ : State C0 G} {g k b r : Bool} :
    Holds (goInv I) (low σ g k b r) ↔ (g = true → Holds I σ) := by
  rw [goInv, holds_or (i := !g) rfl, Holds, eval_wk]
  cases g <;> simp [Holds]

theorem exitInv_iff {I E B : Val C0 G .bool} {σ : State C0 G} {g k b r : Bool} :
    Holds (exitInv I E B) (low σ g k b r) ↔ k = false ∧
      (g = true → (b = false ∧ r = false) ∧ Holds I σ) ∧ (b = true ∨ r = true → Holds B σ) ∧
      (g = false → b = false → r = false → Holds E σ) := by
  have hg : (goOn retIx brkIx).evalT (low σ g k b r) = .ok (!r && !b) := by cases r <;> rfl
  rw [exitInv, holds_and, holds_and, holds_and, holds_or (i := !g) rfl, holds_and,
    holds_or (i := !r && !b) hg, holds_or (i := g) rfl,
    holds_or (i := !(!r && !b)) (by cases r <;> cases b <;> rfl), holds_ok (i := !k) rfl]
  simp only [Holds, hg, eval_wk]
  cases g <;> cases b <;> cases r <;> simp

/-- **`go → I` says nothing once `go` is false**: whatever it gives at the exit
holds of every state. -/
theorem goInv_exit {I Q : Val C0 G .bool}
    (h : ∀ τ, Holds (goInv I) τ → (flag go).evalT τ = .ok false → Holds (Q.wk th) τ)
    (σ : State C0 G) : Holds Q σ := by
  have := h (low σ false false false false) (goInv_iff.mpr nofun) rfl
  rwa [Holds, eval_wk] at this

/-! ## A surface loop and its lowering -/

/-- `for (; pre, c; upd) body` with its invariant `I`, and what holds after a
false condition (`E`) and after a jump out (`B`), `false` if there is none. -/
structure Loop where
  {Γc : Ctx}
  pre : Prog C0 G Γc
  c : Val C0 Γc .bool
  body : List (XStmt C0 G G)
  upd : Prog C0 G G
  I : Val C0 G .bool
  (E B : Val C0 G .bool := .simple (.bool false))

/-- The surface body, its loop annotated with `I` alone. -/
def Loop.prog (L : Loop) : XProg C0 G G :=
  seq [.loop (.inv L.I none false []) L.pre L.c (seq L.body) L.upd]

/-- One turn of the source loop (`XStmt.run_loop`). -/
def Loop.turn (L : Loop) {H : HTy} : Out C0 H G × Stop → TRes (Out C0 H G × Stop) :=
  XRun.loopTurn L.pre.ext L.pre.runR L.c (seq L.body).ext (seq L.body).run L.upd.ext L.upd.runR

/-- The lowered body: the `return` flag declared around the lowered loop. -/
def top {Γ₁ : Ctx} (a : LoopAnn C0 LG) (iter : Prog C0 LG Γ₁) : Stmt C0 G G :=
  .block (.cons (.declLocal .bool (.user "ret") (some (.simple (.bool false))))
    (.cons (forBlock a iter) (guard ⟨.here, none⟩ .nil)))

/-- One turn of the lowered loop. -/
def turn {Γ₁ : Ctx} (iter : Prog C0 LG Γ₁) (τ : State C0 LG) : TRes (State C0 LG) :=
  (iter.runR τ).map fun o => o.st.drop iter.ext

/-- `τ` is at the lowered loop's head from `σ`. -/
def LowHead {Γ₁ : Ctx} (iter : Prog C0 LG Γ₁) (σ : State C0 G) : State C0 LG → Prop :=
  Head (turn iter) (flag go).evalT (low σ true false false false)

/-- The lowered body ends at a head of its loop where `go` is false. -/
theorem LowHead.of_run {Γ₁ : Ctx} {a : LoopAnn C0 LG} {iter : Prog C0 LG Γ₁} {σ : State C0 G}
    {o : Out C0 σ.H G} (h : (top a iter).run σ = .ok o) :
    ∃ σ' k b r, LowHead iter σ (low σ' false k b r) ∧ o.st = σ' := by
  have hb := forBlock_run a iter (σ.push (t := .val .bool) false)
  change ((TRun.seq (forBlock a iter).runR (TRun.seq (TRun.ite (clear ⟨.here, none⟩)
    .refl TRun.nil .refl TRun.nil) TRun.nil) (σ.push (t := .val .bool) false)).map _).map _ = _ at h
  change (forBlock a iter).runR _ = (TLoop.run (TRun.loopBody iter.ext iter.runR σ.H)
    (fun o => (flag go).evalT o.st) ⟨low σ true false false false, List.prefix_refl _⟩).map _ at hb
  simp only [TRun.seq, hb] at h
  have hr := TLoop.run_induct (body := TRun.loopBody iter.ext iter.runR σ.H)
    (c := fun o => (flag go).evalT o.st) (σ := ⟨low σ true false false false, List.prefix_refl _⟩)
    (P := fun o => LowHead iter σ o.st)
    (Q := fun r => ∀ w, r = .ok w → LowHead iter σ w.st ∧ (flag go).evalT w.st = .ok false)
    (Head.start (a := low σ true false false false)) (fun w hw => ?_) (fun _ h => by cases h)
  · generalize TLoop.run _ _ _ = r at h hr
    obtain _ | ⟨τ, e⟩ := r
    · cases h
    · obtain ⟨hw, hg⟩ := hr _ rfl
      obtain ⟨σ', g, k, b, r, rfl⟩ := low_surj τ
      cases hg
      refine ⟨σ', k, b, r, hw, ?_⟩
      cases r <;> (cases h; rfl)
  · have ht : turn iter w.st = (TRun.loopBody iter.ext iter.runR σ.H w).map (·.st) := by
      simp only [turn, TRun.loopBody]; cases iter.runR w.st <;> rfl
    simp only [TLoop.step]
    rcases hc : (flag go).evalT w.st with _ | _ | _
    · intro _ h; cases h
    · rintro _ ⟨⟩; exact ⟨hw, hc⟩
    · cases hy : TRun.loopBody iter.ext iter.runR σ.H w with
      | error e => intro _ h; cases h
      | ok y => exact hw.step hc (by rw [ht, hy]; rfl)

/-- What is checked of a loop, its lowered iteration and its postcondition. -/
structure Checked (L : Loop) {Γ₁ : Ctx} (iter : Prog C0 LG Γ₁) (post : Val C0 G .bool) : Prop where
  /-- The lowering gives this loop, its invariant only weakened. -/
  lowers : L.prog.lowerLoops = .ok (top ((LoopAnn.inv L.I none false []).wk th) iter)
  /-- A source turn from `I` halts, stops the loop or ends in `I`. -/
  src : ∀ ρ a b {H : HTy} (e : H <+: (at_ ρ a b).H), Holds L.I (at_ ρ a b) →
    (match L.turn (⟨at_ ρ a b, e⟩, .go) with
      | .ok (o, .go) => L.I.evalT o.st
      | _ => .ok true) = .ok true
  /-- A lowered turn that goes on from `exitInv` ends well, in `exitInv`. -/
  low : ∀ ρ a b, Holds L.I (at_ ρ a b) →
    (turn iter (low (at_ ρ a b) true false false false) >>= (exitInv L.I L.E L.B).evalT) = .ok true
  /-- After a false condition and after a jump the postcondition holds. -/
  fell : ∀ σ, Holds L.E σ → Holds post σ
  jumped : ∀ σ, Holds L.B σ → Holds post σ

namespace Checked

variable {L : Loop} {Γ₁ : Ctx} {iter : Prog C0 LG Γ₁} {post : Val C0 G .bool}
  {σ : State C0 G} {τ : State C0 LG}

/-- The source invariant holds at every head the source loop goes on from. -/
theorem source_head (h : Checked L iter post) (hσ : Holds L.I σ) {x : Out C0 σ.H G × Stop}
    (hx : Head L.turn XRun.goOn (⟨σ, List.prefix_refl _⟩, .go) x) (hg : x.2 = .go) :
    Holds L.I x.1.st := by
  induction hx with
  | start => exact hσ
  | @step x y _ hc hb ih =>
    obtain ⟨⟨σ₁, e⟩, k⟩ := x
    obtain ⟨o, k'⟩ := y
    cases hg
    cases XRun.goOn_true.mp hc
    obtain ⟨ρ, a, b, rfl⟩ := at_surj σ₁
    have := h.src ρ a b e (ih rfl)
    rwa [hb] at this

/-- **Every lowered turn from `exitInv` ends well, in `exitInv`.** -/
theorem low_turn (h : Checked L iter post) (hτ : Holds (exitInv L.I L.E L.B) τ)
    (hg : (flag go).evalT τ = .ok true) :
    ∃ τ', turn iter τ = .ok τ' ∧ Holds (exitInv L.I L.E L.B) τ' := by
  obtain ⟨σ, g, k, b, r, rfl⟩ := low_surj τ
  obtain ⟨ρ, a, c, rfl⟩ := at_surj σ
  cases hg
  obtain ⟨rfl, hI, -⟩ := exitInv_iff.mp hτ
  obtain ⟨⟨rfl, rfl⟩, hI'⟩ := hI rfl
  have := h.low ρ a c hI'
  cases ht : turn iter (LoweredInvariant.low (at_ ρ a c) true false false false) with
  | error e => rw [ht] at this; cases this
  | ok τ' => rw [ht] at this; exact ⟨τ', rfl, this⟩

/-- `exitInv` holds at every head of the lowered loop. -/
theorem exitInv_head (h : Checked L iter post) (hσ : Holds L.I σ) (hτ : LowHead iter σ τ) :
    Holds (exitInv L.I L.E L.B) τ := by
  induction hτ with
  | start => exact exitInv_iff.mpr ⟨rfl, fun _ => ⟨⟨rfl, rfl⟩, hσ⟩, by simp, nofun⟩
  | step _ hc ht ih =>
    obtain ⟨τ₁, h₁, h₂⟩ := h.low_turn ih hc
    cases ht.symm.trans h₁
    exact h₂

/-- `go → I` holds at every head of the lowered loop. -/
theorem goInv_head (h : Checked L iter post) (hσ : Holds L.I σ) (hτ : LowHead iter σ τ) :
    Holds (goInv L.I) τ := by
  have := h.exitInv_head hσ hτ
  obtain ⟨σ', g, k, b, r, rfl⟩ := low_surj τ
  exact goInv_iff.mpr fun hg => ((exitInv_iff.mp this).2.1 hg).2

/-- `exitInv` with `go` false gives the postcondition, in every state. -/
theorem exitInv_post (h : Checked L iter post) (hτ : Holds (exitInv L.I L.E L.B) τ)
    (hg : (flag go).evalT τ = .ok false) : Holds (post.wk th) τ := by
  obtain ⟨σ', g, k, b, r, rfl⟩ := low_surj τ
  cases hg
  rw [Holds, eval_wk]
  obtain ⟨-, -, hB, hE⟩ := exitInv_iff.mp hτ
  cases b <;> cases r
  · exact h.fell _ (hE rfl rfl rfl)
  all_goals exact h.jumped _ (hB (by simp))

/-- So the lowered body, where it ends, ends in the postcondition. -/
theorem run_post (h : Checked L iter post) (hσ : Holds L.I σ) {s : Stmt C0 G G}
    (hs : L.prog.lowerLoops = .ok s) {o : Out C0 σ.H G} (ho : s.run σ = .ok o) :
    Holds post o.st := by
  cases hs.symm.trans h.lowers
  obtain ⟨σ', k, b, r, hh, rfl⟩ := LowHead.of_run ho
  have := h.exitInv_post (h.exitInv_head hσ hh) rfl
  rwa [Holds, eval_wk] at this

end Checked

/-! ## The programs, checked -/

/-- `x == a && y == b`. -/
def both (a b : Val C0 G .uint) : Val C0 G .bool := vand (eq x a) (eq y b)

/-- `y = 0;` -/
def clr : Stmt C0 G G := .assignLocal y (lit 0)

/-- `for (; x < 5; x++) { if (x == 2) { y = 0; j; } y++; }`, `j` a jump out:
invariant `x == y && x < 3`, after the jump `x == 2 && y == 0`; `E` is
`false`, as `I ∧ ¬c` is here. -/
def jumpLoop (j : XStmt C0 G G) : Loop where
  pre := .nil
  c := lt x (lit 5)
  body := [.ite (eq x (lit 2)) (seq [.stmt clr, j]) .nil, .stmt (inc y)]
  upd := .cons (inc x) .nil
  I := vand (eq x (.simple (.local y))) (lt x (lit 3))
  B := both (lit 2) (lit 0)

/-- Its lowered iteration, `f` the flag `j` sets. -/
def jumpIter (f : Idx LG (.val .bool)) : Prog C0 LG LG :=
  forLowered (.drop .refl) ⟨.here, none⟩ .nil (lt x (lit 5)) (.cons (inc x) .nil)
    (.cons (.ite ((eq x (lit 2)).wk th)
        (.cons (clr.wk th).2.2 (.cons (XLower.set f true) (guard (inner ⟨.here, none⟩) .nil))) .nil)
      (guard (inner ⟨.here, none⟩) (.cons ((inc y).wk th).2.2 .nil)))

/-- `for (; x < 4; x++) { if (x == 2) continue; y++; }`: invariant
`y <= x && x < 5`, which with the false condition gives `x == 4 && y < 5`. -/
def contLoop : Loop where
  pre := .nil
  c := lt x (lit 4)
  body := [when (eq x (lit 2)) .cont, .stmt (inc y)]
  upd := .cons (inc x) .nil
  I := vand (vnot (lt x (.simple (.local y)))) (lt x (lit 5))
  E := vand (vand (vnot (lt x (.simple (.local y)))) (lt x (lit 5))) (vnot (lt x (lit 4)))

/-- Its lowered iteration. -/
def contIter : Prog C0 LG LG :=
  forLowered (.drop .refl) ⟨.here, none⟩ .nil contLoop.c contLoop.upd
    (.cons (.ite ((eq x (lit 2)).wk th)
        (.cons (XLower.set cntIx true) (guard (inner ⟨.here, none⟩) .nil)) .nil)
      (guard (inner ⟨.here, none⟩) (.cons ((inc y).wk th).2.2 .nil)))

/-- `while (x++ < 2) { y++; }`, the condition's effect in `pre`: invariant
`x == y && x < 3`, after the false condition `x == 3 && y == 2`. -/
def effLoop : Loop where
  pre := .cons (.declLocal .bool (.user "t") (some (lt x (lit 2))))
    (.cons ((inc x).wk (.drop .refl)).2.2 .nil)
  c := flag .here
  body := [.stmt (inc y)]
  upd := .nil
  I := vand (eq x (.simple (.local y))) (lt x (lit 3))
  E := both (lit 3) (lit 2)

/-- Its lowered iteration, `t` in scope. -/
def effIter : Prog C0 LG (.val .bool :: LG) :=
  forLowered (.drop .refl) ⟨.here, none⟩ effLoop.pre effLoop.c effLoop.upd
    (.cons ((inc y).wk (.drop th)).2.2 .nil)

theorem same_lt {ρ : State C0 []} {a b : PrimTy.uint.Denote} :
    Holds (vand (eq x (.simple (.local y))) (lt x (lit 3))) (at_ ρ a b) ↔ a.1 = b.1 ∧ a.1 < 3 := by
  rw [holds_and, holds_ok (i := decide (a.1 = b.1)) rfl, holds_ok (i := decide (a.1 < 3)) rfl,
    decide_eq_true_iff, decide_eq_true_iff]

theorem le_lt {ρ : State C0 []} {a b : PrimTy.uint.Denote} :
    Holds (vand (vnot (lt x (.simple (.local y)))) (lt x (lit 5))) (at_ ρ a b) ↔
      ¬ a.1 < b.1 ∧ a.1 < 5 := by
  rw [holds_and, holds_ok (i := !decide (a.1 < b.1)) rfl, holds_ok (i := decide (a.1 < 5)) rfl,
    decide_eq_true_iff, Bool.not_eq_true', decide_eq_false_iff_not]

/-- Splits `x` and `y` into their values below the bounds and evaluates each case. -/
local macro "each_value" a:ident b:ident h:ident : tactic => `(tactic| (
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (of_decide_eq_true ($a).2).1
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (of_decide_eq_true ($b).2).1
  obtain ⟨a', ha'⟩ := $a
  obtain ⟨b', hb'⟩ := $b
  dsimp only at hn hm $h:ident
  subst hn hm
  rcases n with _ | _ | _ | _ | _ | n <;> rcases m with _ | _ | _ | _ | _ | m <;>
    first | (exfalso; omega) | kernel_rfl))

theorem jump_checked {j : XStmt C0 G G} {f : Idx LG (.val .bool)}
    (h : j = .brk ∧ f = brkIx ∨ j = .ret ∧ f = retIx) :
    Checked (jumpLoop j) (jumpIter f) (both (lit 2) (lit 0)) := by
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h
  all_goals exact {
    lowers := rfl
    src _ a b _ _ h := by have h := same_lt.mp h; each_value a b h
    low _ a b h := by have h := same_lt.mp h; each_value a b h
    fell _ := nofun
    jumped _ h := h }

theorem break_checked : Checked (jumpLoop .brk) (jumpIter brkIx) (both (lit 2) (lit 0)) :=
  jump_checked (.inl ⟨rfl, rfl⟩)

theorem ret_checked : Checked (jumpLoop .ret) (jumpIter retIx) (both (lit 2) (lit 0)) :=
  jump_checked (.inr ⟨rfl, rfl⟩)

theorem cont_checked : Checked contLoop contIter (vand (eq x (lit 4)) (lt y (lit 5))) where
  lowers := rfl
  src _ a b _ _ h := by have h := le_lt.mp h; each_value a b h
  low _ a b h := by have h := le_lt.mp h; each_value a b h
  fell σ h := by
    obtain ⟨ρ, a, b, rfl⟩ := at_surj σ
    obtain ⟨h, h'⟩ := holds_and.mp h
    have := le_lt.mp h
    have := (holds_ok (i := !decide (a.1 < 4)) rfl).mp h'
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at this
    exact holds_and.mpr ⟨(holds_ok (i := decide (a.1 = 4)) rfl).mpr (decide_eq_true (by omega)),
      (holds_ok (i := decide (b.1 < 5)) rfl).mpr (decide_eq_true (by omega))⟩
  jumped _ := nofun

theorem eff_checked : Checked effLoop effIter (both (lit 3) (lit 2)) where
  lowers := rfl
  src _ a b _ _ h := by have h := same_lt.mp h; each_value a b h
  low _ a b h := by have h := same_lt.mp h; each_value a b h
  fell _ h := h
  jumped _ := nofun

/-! ## Where the weakened invariant fails -/

/-- A small `uint`. -/
def u (n : Fin 8) : PrimTy.uint.Denote := ⟨n.1, by revert n; decide⟩

/-- A lowered head that goes on. -/
def live (ρ : State C0 []) (a b : Fin 8) : State C0 LG :=
  low (at_ ρ (u a) (u b)) true false false false

/-- **The weakened invariant fails**: from `x = y = 0` the lowered loop reaches
a head where it is false, after `break`, after `return`, and after a false
condition with an effect. -/
theorem weakened_fails (ρ : State C0 []) :
    (∃ τ, LowHead (jumpIter brkIx) (at_ ρ (u 0) (u 0)) τ ∧
      ((jumpLoop .brk).I.wk th).evalT τ = .ok false) ∧
    (∃ τ, LowHead (jumpIter retIx) (at_ ρ (u 0) (u 0)) τ ∧
      ((jumpLoop .ret).I.wk th).evalT τ = .ok false) ∧
    ∃ τ, LowHead effIter (at_ ρ (u 0) (u 0)) τ ∧ (effLoop.I.wk th).evalT τ = .ok false := by
  refine ⟨⟨low (at_ ρ (u 2) (u 0)) false false true false, ?_, by kernel_rfl⟩,
    ⟨low (at_ ρ (u 2) (u 0)) false false false true, ?_, by kernel_rfl⟩,
    ⟨low (at_ ρ (u 3) (u 2)) false false false false, ?_, by kernel_rfl⟩⟩
  all_goals exact .step (x := live ρ 2 2) (.step (x := live ρ 1 1)
    (.step .start rfl (by kernel_rfl)) rfl (by kernel_rfl)) rfl (by kernel_rfl)

/-- **`continue`** and a false condition with no effect: the weakened
invariant holds at every head. -/
theorem cont_weakened_holds {σ : State C0 G} (hσ : Holds contLoop.I σ) {τ : State C0 LG}
    (hτ : LowHead contIter σ τ) : Holds (contLoop.I.wk th) τ := by
  obtain ⟨σ', g, k, b, r, rfl⟩ := low_surj τ
  obtain ⟨-, hI, hB, hE⟩ := exitInv_iff.mp (cont_checked.exitInv_head hσ hτ)
  rw [Holds, eval_wk]
  cases g
  · cases b <;> cases r
    · exact (holds_and.mp (hE rfl rfl rfl)).1
    all_goals exact nomatch hB (by simp)
  · exact (hI rfl).2

/-! ## Why `go → I` is not enough -/

/-- With `go` false, `go → I` does not give the `break` loop's postcondition. -/
theorem goInv_exit_break : ∃ τ, Holds (goInv (jumpLoop .brk).I) τ ∧
    (flag go).evalT τ = .ok false ∧ ((both (lit 2) (lit 0)).wk th).evalT τ = .ok false :=
  ⟨low (at_ (State.init C0) (u 0) (u 0)) false false false false, goInv_iff.mpr nofun, rfl,
    by kernel_rfl⟩

/-- Nor does the weakened `I` give the `continue` loop's. -/
theorem cont_weakened_exit : ∃ τ, Holds (contLoop.I.wk th) τ ∧ (flag go).evalT τ = .ok false ∧
    ((vand (eq x (lit 4)) (lt y (lit 5))).wk th).evalT τ = .ok false :=
  ⟨low (at_ (State.init C0) (u 0) (u 0)) false false false false,
    by unfold Holds; kernel_rfl, rfl, by kernel_rfl⟩

/-- **A turn need not keep `go → I`**: from a state where the `continue` flag is
set, the `break` loop's turn skips `y++`, goes on and loses `I`. -/
theorem goInv_not_kept : ∃ τ τ', Holds (goInv (jumpLoop .brk).I) τ ∧
    (flag go).evalT τ = .ok true ∧ turn (jumpIter brkIx) τ = .ok τ' ∧
    (goInv (jumpLoop .brk).I).evalT τ' = .ok false :=
  ⟨low (at_ (State.init C0) (u 0) (u 0)) true true false false, live (State.init C0) 1 0,
    by unfold Holds; kernel_rfl, rfl, by kernel_rfl, by kernel_rfl⟩

/-- From `x = y = 0` each source and its lowering end, with these values. -/
theorem runs : Runs (jumpLoop .brk).prog (st 0 0) (ends 2 0) ∧
    Runs (jumpLoop .ret).prog (st 0 0) (ends 2 0) ∧
    Runs contLoop.prog (st 0 0) (ends 4 3) ∧ Runs effLoop.prog (st 0 0) (ends 3 2) :=
  ⟨⟨_, break_checked.lowers, by kernel_rfl, by kernel_rfl⟩,
    ⟨_, ret_checked.lowers, by kernel_rfl, by kernel_rfl⟩,
    ⟨_, cont_checked.lowers, by kernel_rfl, by kernel_rfl⟩,
    ⟨_, eff_checked.lowers, by kernel_rfl, by kernel_rfl⟩⟩

/-- info: 'Solidity.LoweredInvariant.break_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms break_checked
/-- info: 'Solidity.LoweredInvariant.ret_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ret_checked
/-- info: 'Solidity.LoweredInvariant.cont_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cont_checked
/-- info: 'Solidity.LoweredInvariant.eff_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms eff_checked
/-- info: 'Solidity.LoweredInvariant.Checked.source_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Checked.source_head
/-- info: 'Solidity.LoweredInvariant.Checked.goInv_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Checked.goInv_head
/-- info: 'Solidity.LoweredInvariant.Checked.run_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Checked.run_post
/-- info: 'Solidity.LoweredInvariant.weakened_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms weakened_fails
/-- info: 'Solidity.LoweredInvariant.goInv_exit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms goInv_exit
/-- info: 'Solidity.LoweredInvariant.goInv_not_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms goInv_not_kept
/-- info: 'Solidity.LoweredInvariant.runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms runs

end Solidity.LoweredInvariant

import Solidity.Syntax.Elab.SliceOpenTotal
import Solidity.Correctness.Elab.KnotStable.RankClosed.SliceCodings
import Solidity.Correctness.Elab.KnotStable.RankClosed.LoopPayment

/-!
# Charge bounds for the total slice-opening family

The depth-cut family `SliceOpenTotal` is run from states whose list of views is empty.

* `views_empty`: at every depth the list stays empty (opening, view lookup, node).
* `map_node_le`: mapping `sliceNodeF n` over an expression does not raise `exprPotential w` where
  `NodeCharges w` holds. `node_iff` shows those charges exact for one node at every depth, 0
  included; exactness for the map is not proved. The arms of
  `#sliceIndex` and of the view marker are not reached without a view, so neither is compared.
* `open_recorded`: what `openWith` records is charged at most the `#sliceRaw` that is opened and
  holds no source loop (`Recorded`), where `OpenCharges w` holds (sufficient, not shown exact).
* `totalOpen_payment` and `totalOpen_settled`: the loop payment at `copyWeights` and the settled
  count of codings, for `inlineSliceOpen` with the total family in place of the partial one.
* `hoist_charges`: the landed loop charges do not meet `NodeCharges`, which asks at least three of
  `#slice` where `#sliceCopy` costs three. `copyWeights` charges both three, as
  `SlicePayment.sliced` does; the other bounds of `LoopPayment` are not proved there.

Two hypotheses remain. `PackLaw` holds the equations of `slicePack`, which is `partial` and so
opaque to the kernel. `Fit` asks a base and two bounds of each `#slice` unless `#sliceCopy` is
free and `#sliceLength` costs no more than a member read (`Plain`); `payment_bare` refutes `totalOpen_payment` without it.

Nothing here bounds the production `inlineSliceOpen` or gives `SliceCodings.RawOpens`, and
`Solidity.Goals.elabKernelTotal` is not proved.
-/
namespace Solidity.ElabKnotLaws.RankClosed.SliceOpenBounds
open Semantics ElabV3 SliceOpenTotal ElabSliceOpen OutputCodings

variable {w : ExprWeights} {α β : Type} {P : RawStmt → Prop} {n : Nat} {C : Prop} {t : String}
  {b i j : RawExpr} {v : SliceView} {pre : List RawStmt}

/-- The state in which `inlineSliceOpen` starts. -/
private def st₀ : SliceSt := ([], [], 0, #[])

/-- From a state with no view whose statements meet `P`, `x` ends in one and returns a `Q`. -/
def Runs (P : RawStmt → Prop) (x : SliceM α) (Q : α → Prop) : Prop :=
  ∀ u s, s.1 = [] → (∀ t ∈ s.2.2.2, P t) →
    (x u s).2.1 = [] ∧ (∀ t ∈ (x u s).2.2.2.2, P t) ∧ Q (x u s).1.1

private theorem runs_pure {a : α} {Q : α → Prop} (h : Q a) : Runs P (pure a) Q := fun _ _ hv hp => ⟨hv, hp, h⟩
private theorem runs_bind {x : SliceM α} {f : α → SliceM β} {Q : α → Prop} {R : β → Prop}
    (hx : Runs P x Q) (hf : ∀ a, Q a → Runs P (f a) R) : Runs P (x >>= f) R := by
  intro u s hv hp; obtain ⟨hv, hp, hq⟩ := hx u s hv hp; exact hf _ hq _ _ hv hp
private theorem runs_mono {x : SliceM α} {Q R : α → Prop} (hx : Runs P x Q) (h : ∀ a, Q a → R a) :
    Runs P x R := fun u s hv hp => (hx u s hv hp).imp_right (.imp_right (h _))
private theorem Runs.at {x : SliceM α} {Q : α → Prop} (hx : Runs (fun _ => True) x Q) (u) {s}
    (h : s.1 = []) : (x u s).2.1 = [] ∧ Q (x u s).1.1 := (hx u s h fun _ _ => trivial).imp_right (·.2)
private theorem runs_get : Runs P (getThe SliceSt) (·.1 = []) := fun _ _ hv hp => ⟨hv, hp, hv⟩
private theorem runs_modify {f : SliceSt → SliceSt} (hv : ∀ s, (f s).1 = s.1)
    (hp : ∀ s, (∀ t ∈ s.2.2.2, P t) → ∀ t ∈ (f s).2.2.2, P t) :
    Runs P (modifyThe SliceSt f) fun _ => True := fun _ s h h' => ⟨(hv s).trans h, hp s h', trivial⟩
private theorem push {ss : Array RawStmt} {r : RawStmt} (hs : ∀ r ∈ ss, P r) (h : P r) :
    ∀ r' ∈ ss.push r, P r' := fun _ hr => (Array.mem_push.mp hr).elim (hs _) (· ▸ h)
private theorem runs_cond {x : SliceM α} {Q : α → Prop} (h : Runs P x Q) :
    Runs P (sliceCond x) Q := fun u s hv hp => h (u.1, true) s hv hp

/-- A `#slice` without exactly a base and two bounds, which no Solidity source writes. -/
def odd : RawExpr → Bool
  | .call f as => f == "#slice" && as.length != 3
  | _ => false

abbrev Shaped (e : RawExpr) : Prop := e.any odd = false

/-- The charges at which a `#slice` of another arity is harmless too. -/
def Plain (w : ExprWeights) : Prop := w.call "#sliceCopy" = 0 ∧ w.call "#sliceLength" ≤ w.unary

/-- What the bounds ask of an expression: nothing at `Plain` charges, else `Shaped`. -/
def Fit (w : ExprWeights) (e : RawExpr) : Prop := Plain w ∨ Shaped e

/-- **The equations of `slicePack` where no view is open**, a hypothesis wherever they are used. -/
structure PackLaw : Prop where
  slice : ∀ b i j, slicePack [] (.call "#slice" [b, i, j]) = .call "#sliceRaw" [slicePack [] b, i, j]
  other : ∀ e, (∀ b i j, e ≠ .call "#slice" [b, i, j]) → slicePack [] e = e

/-- The charges at which no node rises (`node_iff`). -/
structure NodeCharges (w : ExprWeights) : Prop where
  atom : w.atom = 0
  refused : w.call sliceRefusedName = 0
  copy : w.call "#sliceCopy" + w.call "#sliceRaw" ≤ w.call "#slice"
  element : w.call "#sliceAt" ≤ w.unary
  length : w.call "#sliceLength" + w.call "#sliceRaw" ≤ w.unary + w.call "#slice"
  decode : w.call "#sliceDecode" ≤ w.call "abi.decode"

/-- A rewrite that does not raise the charge, where `C` holds. -/
def Step (C : Prop) (w : ExprWeights) (e e' : RawExpr) : Prop :=
  C → Fit w e → exprPotential w e' ≤ exprPotential w e ∧ Fit w e'

/-- Reduce the shapes and the charges to those of the parts. -/
local macro "parts" l:(Lean.Parser.Tactic.location)? : tactic => `(tactic|
  simp [Step, Fit, Shaped, RawExpr.any, odd, exprPotential, exprPotentials] $[$l]?)
private theorem step_rfl (e : RawExpr) : Step C w e e := fun _ h => ⟨Nat.le_refl _, h⟩

private theorem runs_list {f : RawExpr → SliceM RawExpr}
    (hf : ∀ e, Runs P (f e) (Step C w e)) (as : List RawExpr) :
    Runs P (as.mapM f) fun bs => bs.length = as.length ∧ (C → (∀ a ∈ as, Fit w a) →
      exprPotentials w bs ≤ exprPotentials w as ∧ ∀ b ∈ bs, Fit w b) := by
  induction as with
  | nil => exact runs_pure ⟨rfl, fun _ _ => ⟨Nat.le_refl _, nofun⟩⟩
  | cons a as ih =>
    rw [List.mapM_cons]
    refine runs_bind (hf a) fun b hb => runs_bind ih fun bs hs => runs_pure ⟨by simp [hs.1], ?_⟩
    simp only [Step, exprPotentials, List.forall_mem_cons] at *; grind

/-- **A traversal rises no more than its node**, at every depth of the traversal. -/
theorem runs_mapMFuel (atom : C → w.atom = 0) {f : RawExpr → SliceM RawExpr}
    (hf : ∀ e, Runs P (f e) (Step C w e)) (k : Nat) (e : RawExpr) :
    Runs P (RawExpr.mapMFuel f k e) (Step C w e) := by
  induction k generalizing e with
  | zero =>
    exact runs_pure fun c _ => ⟨Nat.le_trans (Nat.le_of_eq (atom c)) (Nat.zero_le _), .inr (by
      change (RawExpr.num _).any odd = false; simp [RawExpr.any, odd])⟩
  | succ k ih =>
    rw [RawExpr.mapMFuel_succ]
    refine runs_bind (hf e) fun mid hm => ?_
    cases mid
    case num | name | bool | env => exact runs_pure hm
    case call | named | tuple =>
      refine runs_bind (runs_list ih _) fun bs hs => runs_pure fun c he => ?_
      have := hm c he; have := hs.2 c
      parts at *; grind
    all_goals
      repeat refine runs_bind (ih _) fun _ _ => ?_
      refine runs_pure fun c he => ?_
      parts at *; grind

/-- Packing an inline slice trades `#slice` for `#sliceRaw`, or keeps a slice of another arity. -/
private theorem pack_step (law : PackLaw) (raw : w.call "#sliceRaw" ≤ w.call "#slice")
    (e : RawExpr) (h : Fit w e) : Fit w (slicePack [] e) ∧
      exprPotential w (slicePack [] e) ≤ exprPotential w e ∧
      ∀ as, e = .call "#slice" as → Plain w ∨
        exprPotential w (slicePack [] e) ≤ w.call "#sliceRaw" + exprPotentials w as := by
  by_cases hs : ∃ b i j, e = .call "#slice" [b, i, j]
  · obtain ⟨b, i, j, he⟩ := hs
    have ih := pack_step law raw b (by rw [he] at h; parts at *; grind)
    simp only [he, law.slice]
    rw [he] at h; parts at *; grind
  · rw [law.other e fun b i j he => hs ⟨b, i, j, he⟩]
    refine ⟨h, Nat.le_refl _, fun as he => h.imp_right fun h => ?_⟩
    subst he; parts at h
    match as, h.1 with | [b, i, j], _ => exact absurd ⟨b, i, j, rfl⟩ hs
termination_by sizeOf e
decreasing_by subst he; simp_wf; omega
private theorem refuse_step (hC : C → NodeCharges w) (e : RawExpr) (why : String) :
    Step C w e (sliceRefuse why) := fun c _ => by
  have := (hC c).atom; have := (hC c).refused
  exact ⟨by simp only [sliceRefuse, exprPotential, exprPotentials]; omega,
    .inr (by simp [Shaped, sliceRefuse, sliceRefusedName, RawExpr.any, odd])⟩
private theorem viewish {v : RawExpr} (h : sliceViewish [] v = true) :
    ∃ as, v = .call "#slice" as := by cases v <;> simp_all [sliceViewish, lookupBy]

/-- **One node, at every depth**: it opens no view and records nothing. Under `C` it does not rise. -/
theorem node_runs (hC : C → NodeCharges w ∧ PackLaw) (n : Nat) (e : RawExpr) :
    Runs P (sliceNodeF n e) (Step C w e) := by
  induction n generalizing e with
  | zero => rw [sliceNodeF_zero]; exact runs_pure (refuse_step (hC · |>.1) e _)
  | succ n ih =>
    have map (e) : Runs P (e.mapM (sliceNodeF n)) (Step C w e) := runs_mapMFuel (hC · |>.1.atom) ih _ e
    have packed (c : C) (as) (h : Fit w (.call "#slice" as)) :=
      have p := pack_step (hC c).2 (Nat.le_trans (Nat.le_add_left ..) (hC c).1.copy) _ h
      And.intro (hC c).1 (And.intro p.1 (And.intro p.2.1 (p.2.2 _ rfl)))
    by_cases arm : NodeArm e
    case neg => rw [sliceNodeF_other _ _ arm]; exact runs_bind runs_get fun _ _ => runs_pure (step_rfl e)
    unfold NodeArm at arm
    split at arm
    iterate 3
      · first | rw [sliceNodeF_assign] | rw [sliceNodeF_opAssign] | rw [sliceNodeF_incDec]
        refine runs_bind runs_get fun s _ => runs_bind runs_get fun s' _ => ?_
        dsimp only
        repeat' split
        all_goals first | exact runs_pure (step_rfl _) | exact runs_pure (refuse_step (hC · |>.1) _ _)
    case h_5 x a b =>
      rw [sliceNodeF_ternary]
      refine runs_bind runs_get fun _ _ => runs_bind (map x) fun x' hx => runs_bind
        (Q := fun p => Step C w a p.1 ∧ Step C w b p.2)
        (runs_cond (runs_bind (map a) fun a' ha => runs_bind (map b) fun b' hb =>
          runs_pure ⟨ha, hb⟩)) fun p hp => runs_pure fun c h => ?_
      parts at *; grind
    case h_6 op a b =>
      rw [sliceNodeF_binop]
      refine runs_bind runs_get fun _ _ => ?_
      cases op
      case and | or =>
        simp only [Bool.not_true, Bool.false_eq_true, if_false, pure_bind]
        refine runs_bind (map a) fun a' ha => runs_bind (runs_cond (map b)) fun b' hb =>
          runs_pure fun c h => ?_
        parts at *; grind
      all_goals exact runs_pure (step_rfl _)
    case h_9 =>
      rw [sliceNodeF_slice]
      refine runs_bind runs_get fun s hs => runs_pure fun c h => ?_
      have ⟨⟨_, _, _, _, _, _⟩, h₁, h₂, h₃⟩ := packed c _ h
      parts at h₁ h₂ ⊢
      simp only [Plain] at *; grind
    case h_10 =>
      rw [sliceNodeF_name]
      refine runs_bind runs_get fun s hs => ?_
      simp only [hs, lookupBy]; exact runs_pure (step_rfl _)
    case h_11 => exact arm.elim
    all_goals
      first | rw [sliceNodeF_index] | rw [sliceNodeF_length] | rw [sliceNodeF_decode]
      refine runs_bind runs_get fun s hs => ?_
      simp only [hs]
      cases hv : sliceViewish [] _
      · exact runs_pure (step_rfl _)
      obtain ⟨as, rfl⟩ := viewish hv
      refine runs_pure fun c h => ?_
      have ⟨⟨_, _, _, _, _, _⟩, h₁, h₂, h₃⟩ := packed c as (by parts at *; grind)
      parts at h h₁ h₂ ⊢
      simp only [Plain] at *; grind

/-- **Mapping the node over an expression does not raise its charge**, given `PackLaw` and `Fit`. -/
theorem map_node_le (charges : NodeCharges w) (law : PackLaw) (n : Nat) {e : RawExpr}
    (fit : Fit w e) (u : Bool × Bool) (s : SliceSt) (h : s.1 = []) :
    exprPotential w (e.mapM (sliceNodeF n) u s).1.1 ≤ exprPotential w e :=
  (((runs_mapMFuel (fun _ => charges.atom) (node_runs (C := True) (fun _ => ⟨charges, law⟩) n) _ e).at
    u h).2 trivial fit).1
private def zeros : RawExpr := .call "#slice" [.num 0, .num 0, .num 0]

/-- **The charges are exact**: they hold just where no node rises at a `Shaped` expression. -/
theorem node_iff (law : PackLaw) : NodeCharges w ↔ ∀ n e, Shaped e → ∀ u s, s.1 = [] →
    exprPotential w (sliceNodeF n e u s).1.1 ≤ exprPotential w e := by
  refine ⟨fun c n e he u s h => (((node_runs (C := True) (fun _ => ⟨c, law⟩)
    n e).at u h).2 trivial (.inr he)).1, fun all => ?_⟩
  have run (n e r) (hr : sliceNodeF n e (false, false) st₀ = ((r, (false, false)), st₀))
      (he : Shaped e := by simp [Shaped, RawExpr.any, odd, zeros, sliceRefusedName]) :
      exprPotential w r ≤ exprPotential w e := by simpa only [hr] using all n e he (false, false) st₀ rfl
  have pack : slicePack st₀.1 zeros = .call "#sliceRaw" [.num 0, .num 0, .num 0] := by
    show slicePack [] zeros = _
    rw [zeros, law.slice, law.other _ fun _ _ _ h => by cases h]
  have h₁ := run 0 (.num 0) _ (by rw [sliceNodeF_zero]; rfl)
  have h₂ := run 0 (.call sliceRefusedName []) _ (by rw [sliceNodeF_zero]; rfl)
  have h₃ := run 1 zeros (.call "#sliceCopy" [slicePack st₀.1 zeros])
    (by rw [zeros, sliceNodeF_slice]; rfl)
  have h₄ := run 1 (.index zeros zeros) _ (by rw [sliceNodeF_index]; rfl)
  have h₅ := run 1 (.field zeros "length") _ (by rw [sliceNodeF_length]; rfl)
  have h₆ := run 1 (.call "abi.decode" [zeros, zeros]) _ (by rw [sliceNodeF_decode]; rfl)
  rw [pack] at h₃ h₄ h₅ h₆
  simp only [zeros, sliceRefuse, exprPotential, exprPotentials] at h₁ h₂ h₃ h₄ h₅ h₆
  constructor <;> omega

/-- A `#slice` without its base and bounds. -/
def bare : RawExpr := .call "#slice" []

private theorem bare_step (law : PackLaw) (n k : Nat) (u : Bool × Bool) :
    (bare.mapMFuel (sliceNodeF (n + 1)) (k + 1) u st₀).1.1 =
      .call "#sliceCopy" [(bare.mapMFuel (sliceNodeF (n + 1)) k u st₀).1.1] := by
  have node : sliceNodeF (n + 1) bare u st₀ = ((.call "#sliceCopy" [bare], u), st₀) := by
    rw [bare, sliceNodeF_slice]
    exact congrArg (fun e => ((RawExpr.call "#sliceCopy" [e], u), st₀))
      (law.other bare fun _ _ _ h => by simp [bare] at h)
  rw [RawExpr.mapMFuel_succ]
  simp only [bind, StateT.bind, node, List.mapM_cons, List.mapM_nil]
  rfl

/-- A leaf with no source loop, whose expressions are charged at most `m` where `C` holds. -/
def Recorded (C : Prop) (w : ExprWeights) (m : Nat) (t : RawStmt) : Prop :=
  t.blocks = [] ∧ ElabLoopMeasure.stmtCount t = 0 ∧ statementCallExprs t = t.exprs ∧
    (C → ∀ e ∈ t.exprs, exprPotential w e ≤ m)

/-- Charges sufficient for opening to write no more than its call. -/
structure OpenCharges (w : ExprWeights) : Prop extends NodeCharges w where
  unary : w.unary = 0
  le : w.binary .le = 0
  add : w.binary .add = 0
  sub : w.binary .sub = 0
private def Within (C : Prop) (w : ExprWeights) (m : Nat) (v : SliceView) : Prop :=
  C → exprPotential w v.off ≤ m ∧ exprPotential w v.fin ≤ m
private theorem recorded {m : Nat} {x : RawExpr} (hx : C → exprPotential w x ≤ m) :
    Recorded C w m (.require x) ∧ (∀ T y, Recorded C w m (.decl T y (some x))) ∧
      ∀ T y, Recorded C w m (.declMemory T y (some x)) := by
  simpa [Recorded, RawStmt.blocks, ElabLoopMeasure.stmtCount, statementCallExprs, RawStmt.exprs]
private theorem bound_runs {m : Nat} (atom : C → w.atom = 0) (t base sfx : String)
    {x : RawExpr} (hx : C → exprPotential w x ≤ m) {ss : Array RawStmt}
    (hs : ∀ r ∈ ss, Recorded C w m r) :
    (C → exprPotential w (bindBound t base sfx x ss).1 ≤ m) ∧
      ∀ r ∈ (bindBound t base sfx x ss).2, Recorded C w m r := by
  unfold bindBound
  split; · exact ⟨hx, hs⟩
  exact ⟨fun d => by simp only [exprPotential, atom d, Nat.zero_le], push hs ((recorded hx).2.1 _ _)⟩

/-- **Opening**, at every depth: it names no view, and what it records is `Recorded` under `C`. -/
theorem open_runs (hC : C → OpenCharges w ∧ PackLaw) (n : Nat) :
    ∀ {m : Nat}, (∀ t, Recorded C w m t → P t) → ∀ (t : String) (b i j : RawExpr),
      (C → Fit w (.call "#sliceRaw" [b, i, j]) ∧
        exprPotential w (.call "#sliceRaw" [b, i, j]) ≤ m) →
      Runs P (sliceOpenF n t b i j) fun o => ∀ v, o = some v → Within C w m v := by
  induction n with
  | zero => intro m hP t b i j _; rw [sliceOpenF]; exact runs_pure nofun
  | succ n ih =>
    intro m hP t b i j h
    have atom (c : C) := (hC c).1.atom
    have low (c : C) : (Fit w b ∧ exprPotential w b ≤ m) ∧ (Fit w i ∧ exprPotential w i ≤ m) ∧
        Fit w j ∧ exprPotential w j ≤ m := by have := h c; parts at *; grind
    have mapped {e} (he : C → Fit w e ∧ exprPotential w e ≤ m) :
        Runs P (e.mapM (sliceNodeF n)) fun e' => C → exprPotential w e' ≤ m :=
      runs_mono (runs_mapMFuel atom (node_runs (fun c => ⟨(hC c).1.1, (hC c).2⟩) n) _ e)
        fun e' h c => Nat.le_trans (h c (he c).1).1 (he c).2
    rw [sliceOpenF_succ]
    unfold openWith
    extract_lets t toEnd body
    have hbody (outer : SliceView) (ho : Within C w m outer) :
        Runs P (body outer) fun o => ∀ v, o = some v → Within C w m v := by
      have pot {x y} (hx : C → exprPotential w x ≤ m) (hy : C → exprPotential w y ≤ m) :
          (C → exprPotential w (sliceAdd x y) ≤ m) ∧ (C → exprPotential w (sliceSub x y) ≤ m) ∧
            (C → exprPotential w (.binop .le x y) ≤ m) := by
        refine ⟨fun c => ?_, fun c => ?_, fun c => ?_⟩
        · rw [sliceAdd_potential_max w (atom c) (hC c).1.add]; exact Nat.max_le.mpr ⟨hx c, hy c⟩
        · rw [sliceSub_potential_max w (atom c) (hC c).1.sub]; exact Nat.max_le.mpr ⟨hx c, hy c⟩
        · simp only [exprPotential, (hC c).1.le, Nat.zero_add]; exact Nat.max_le.mpr ⟨hx c, hy c⟩
      have off := fun c => (ho c).1
      have len := (pot (fun c => (ho c).2) off).2.1
      dsimp -zeta -zetaHave only [body]
      refine runs_bind (mapped fun c => (low c).2.1) fun i' hi => ?_
      refine runs_bind (Q := fun j' => C → exprPotential w j' ≤ m) ?_ fun j' hj => ?_
      · split
        · exact runs_pure len
        · exact mapped fun c => (low c).2.2
      have hs := bound_runs atom t outer.base "s" hi (ss := #[]) (by simp)
      have he := bound_runs atom t outer.base "e" hj hs.2
      extract_lets bind ss₂ ss₃
      have h₂ : ∀ r ∈ ss₂, Recorded C w m r := by
        unfold ss₂
        repeat' split
        all_goals first
          | exact he.2
          | exact push he.2 (recorded (pot hs.1 he.1).2.2).1
          | exact push he.2 (recorded fun c => by simp only [exprPotential, atom c, Nat.zero_le]).1
      have h₃ : ∀ r ∈ ss₃, Recorded C w m r := by
        unfold ss₃
        split <;> first | exact h₂ | exact push h₂ (recorded (pot he.1 len).2.2).1
      have h₄ := bound_runs atom t outer.base "o" (pot off hs.1).1 h₃
      have h₅ := bound_runs atom t outer.base "f" (pot off he.1).1 h₄.2
      refine runs_bind (runs_modify (fun _ => rfl) fun s hp r hr => ?_) fun _ _ =>
        runs_pure fun v hv d => by cases hv; exact ⟨h₄.1 d, h₅.1 d⟩
      exact (Array.mem_append.mp hr).elim (hp r) fun hr => hP r (h₅.2 r hr)
    clear_value body
    have capture : Runs P (do
        let base := t ++ "$view$base"
        modifyThe SliceSt fun (vs, origins, k, pre) =>
          (vs, origins, k, pre.push (.declMemory (.named "#sliceBase") base (some b)))
        body { base, off := .num 0, fin := .field (.name base) "length" })
        fun o => ∀ v, o = some v → Within C w m v := by
      refine runs_bind (runs_modify (fun _ => rfl) fun s hp => push hp
        (hP _ ((recorded fun c => (low c).1.2).2.2 _ _))) fun _ _ => hbody _ fun c => ?_
      simp only [exprPotential, atom c, (hC c).1.unary]; omega
    have nested (b' i' j') (hb : C → Fit w (.call "#sliceRaw" [b', i', j']) ∧
        exprPotential w (.call "#sliceRaw" [b', i', j']) ≤ m) : Runs P (do
          let some v ← sliceOpenF n (t ++ "$outer") b' i' j' | return none
          body v) fun o => ∀ v, o = some v → Within C w m v := by
      refine runs_bind (ih hP _ b' i' j' hb) fun o ho => ?_
      cases o <;> first | exact runs_pure nofun | exact hbody _ (ho _ rfl)
    split
    · refine runs_bind runs_get fun s hs => ?_
      simp only [hs, lookupBy]; exact capture
    · exact hbody _ fun c => by
        have := (low c).1.2; simp only [exprPotential, exprPotentials] at this; dsimp only; omega
    · exact nested _ _ _ fun c => by
        have := (low c).1; have := (hC c).1.copy; parts at *; grind
    · exact nested _ _ _ fun c => (low c).1
    · exact capture

/-- **An empty list of views stays empty**, at every depth and with no hypothesis on `slicePack`. -/
theorem views_empty (n : Nat) (u : Bool × Bool) (s : SliceSt) (h : s.1 = []) :
    (∀ t b i j, (sliceOpenF n t b i j u s).2.1 = []) ∧
      (∀ e, (sliceViewOfF? n e u s).2.1 = []) ∧ ∀ e, (sliceNodeF n e u s).2.1 = [] := by
  have opened (n t b i j) : Runs (fun _ => True) (sliceOpenF n t b i j) fun _ => True :=
    runs_mono (open_runs (C := False) (w := callWeights fun _ => 0) (m := 0) nofun n
      (fun _ _ => trivial) t b i j nofun) fun _ _ => trivial
  refine ⟨fun t b i j => ((opened n t b i j).at u h).1, fun e => ?_,
    fun e => ((node_runs (C := False) (w := callWeights fun _ => 0) nofun n e).at u h).1⟩
  refine (Runs.at (Q := fun _ => True) ?_ u h).1
  unfold sliceViewOfF?
  split
  · exact runs_pure trivial
  · exact runs_bind runs_get fun _ _ => runs_pure trivial
  · exact runs_bind runs_get fun s _ =>
      runs_bind (runs_modify (fun _ => rfl) fun _ hp => hp) fun _ _ => opened _ _ _ _ _
  · exact runs_pure trivial

/-- **What `openWith` records**, given `PackLaw` and `Fit`: each statement that was not there before is a
leaf with no source loop, whose expressions are charged at most the call that is opened. -/
theorem open_recorded (charges : OpenCharges w) (law : PackLaw) (n : Nat) (t : String)
    (fit : Fit w (.call "#sliceRaw" [b, i, j])) (u : Bool × Bool) (s : SliceSt) (h : s.1 = []) :
    ∀ r ∈ (openWith (sliceOpenF n) (sliceNodeF n) t b i j u s).2.2.2.2, r ∈ s.2.2.2 ∨
      Recorded True w (exprPotential w (.call "#sliceRaw" [b, i, j])) r := by
  rw [← sliceOpenF_succ]
  exact (open_runs (C := True) (fun _ => ⟨charges, law⟩) (n + 1) (fun _ => .inr) t b i j
    (fun _ => ⟨fit, Nat.le_refl _⟩) u s h fun _ => .inl).2.1

/-- `inlineSliceOpen` at `#sliceRaw [b, i, j]`, with the functions that it runs as arguments. -/
def openBy (recur : String → RawExpr → RawExpr → RawExpr → SliceM (Option SliceView))
    (node : RawExpr → SliceM RawExpr) (t : String) (b i j : RawExpr) :
    Except String (SliceView × List RawStmt) := do
  let (v, (_, _, _, pre)) :=
    ((openWith recur node t b i j).run' (false, false)).run ([], [], 0, #[])
  let some v := v | throw "an inline calldata slice cannot be opened"
  pure (v, pre.toList)

/-- Production runs the partial pair. No theorem here relates that pair to the total one. -/
theorem openBy_production (t : String) (b i j : RawExpr) :
    inlineSliceOpen t (.call "#sliceRaw" [b, i, j]) = openBy sliceOpen sliceNode t b i j :=
  inlineSliceOpen_raw_eq t b i j

/-- That producer over the total family to the depth `n`. -/
abbrev totalOpen (n : Nat) := openBy (sliceOpenF n) (sliceNodeF n)

theorem totalOpen_recorded (charges : OpenCharges w) (law : PackLaw)
    (fit : Fit w (.call "#sliceRaw" [b, i, j])) (h : totalOpen n t b i j = .ok (v, pre)) :
    ∀ r ∈ pre, Recorded True w (exprPotential w (.call "#sliceRaw" [b, i, j])) r := by
  intro r hr
  have all := open_recorded charges law n t fit (false, false) ([], [], 0, #[]) rfl r
  simp only [totalOpen, openBy, StateT.run', StateT.run, Functor.map, StateT.map] at h
  generalize openWith (sliceOpenF n) (sliceNodeF n) t b i j (false, false) _ = out at h all
  obtain ⟨⟨_ | v, u⟩, vs, os, k, ss⟩ := out <;> cases h
  exact (all (Array.mem_toList_iff.mp hr)).resolve_left (by simp)

/-- The landed loop payment, with calls of `#slice` charged as much as the copy they ask for. -/
def copyWeights : ExprWeights :=
  { LoopPayment.hoistWeights with call := fun f => if f = "#slice" ∨ f = "#sliceCopy" then 3 else 0 }

/-- The landed loop charges do not meet them: a copy costs three and its slice nothing. -/
theorem hoist_charges : ¬ NodeCharges LoopPayment.hoistWeights := fun h => absurd h.copy (by decide)

theorem copy_charges : OpenCharges copyWeights := by constructor; constructor; all_goals decide

/-- **The loop payment** (`LoopPayment.stmtPayment` at `copyWeights`) of each statement is at most
that of the slice, where every `#slice` in it has a base and two bounds. -/
theorem totalOpen_payment (law : PackLaw) (shaped : Shaped (.call "#sliceRaw" [b, i, j]))
    (h : totalOpen n t b i j = .ok (v, pre)) : ∀ r ∈ pre,
      LoopCodings.peak (exprPotential copyWeights) r + ElabLoopMeasure.stmtCount r ≤
        exprPotential copyWeights (.call "#sliceRaw" [b, i, j]) := by
  intro r hr
  have ⟨blocks, loops, _, low⟩ := totalOpen_recorded copy_charges law (.inr shaped) h r hr
  rw [loops]
  exact LoopCodings.peak_le.mpr ⟨low trivial, by simp [blocks]⟩

attribute [local irreducible] RawExpr.mapM in
/-- **`Shaped` cannot be dropped there**: at `bare` nested copies are recorded, at three each. -/
theorem payment_bare (law : PackLaw) (n : Nat) (t : String) : ∃ b i j v pre,
    totalOpen (n + 1) t b i j = .ok (v, pre) ∧ ∃ r ∈ pre,
      exprPotential copyWeights (.call "#sliceRaw" [b, i, j]) <
        LoopCodings.peak (exprPotential copyWeights) r + ElabLoopMeasure.stmtCount r := by
  obtain ⟨k, hk⟩ : ∃ k, RawExpr.mapMSlack + bare.fuel = k + 1 + 1 :=
    ⟨RawExpr.mapMSlack + bare.fuel - 2, by unfold RawExpr.mapMSlack; omega⟩
  have run : ∃ e, (bare.mapM (sliceNodeF (n + 1)) (false, false) st₀).1.1 =
      .call "#sliceCopy" [.call "#sliceCopy" [e]] :=
    ⟨_, by unfold RawExpr.mapM; rw [hk, bare_step law, bare_step law]⟩
  refine ⟨.call "#sliceDesc" [.name "b", .num 0, .num 0], bare, .call "#sliceEnd" [], ?_⟩
  unfold totalOpen openBy openWith
  unfold st₀ at run
  generalize ho : bare.mapM (sliceNodeF (n + 1)) (false, false) _ = out at run
  obtain ⟨⟨_, u⟩, vs, os, c, ss⟩ := out
  obtain ⟨e, rfl⟩ := run
  simp only [StateT.run', StateT.run, bind, StateT.bind, ho, pure, StateT.pure, modifyThe,
    modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, StateT.lift, monadLift,
    MonadLift.monadLift, Functor.map, StateT.map, SliceView.len, sliceSub, if_true, Except.pure]
  refine ⟨_, _, rfl, .decl (.named "uint") ("#slice$" ++ t ++ "$view$" ++ "s")
    (some (.call "#sliceCopy" [.call "#sliceCopy" [e]])), ?_, ?_⟩
  · simp only [bindBound_eq, sliceAdd, Bool.false_eq_true, if_false]; simp; split <;> simp
  · refine Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le ?_
      ((LoopCodings.peak_le.mp (Nat.le_refl _)).1 _ (.head _))) (Nat.le_add_right _ _)
    simp [exprPotential, exprPotentials, bare, copyWeights, LoopPayment.hoistWeights]; omega
private theorem settled_charges (sc : ElabScope) :
    let w := callWeights (SliceCodings.settled (codingCost sc)); OpenCharges w ∧ Plain w := by
  refine ⟨⟨?_, rfl, rfl, rfl, rfl⟩, ?_⟩ <;> constructor <;> simp [callWeights,
    SliceCodings.settled, codingCost, coders, sliceRefusedName, abiDecodeName]

/-- **The settled count of codings** of each statement is at most that of the slice, given `PackLaw`,
in every scope and at every expression: `SliceCodings.RawOpens` with `totalOpen` as producer. -/
theorem totalOpen_settled (law : PackLaw) (sc : ElabScope)
    (h : totalOpen n t b i j = .ok (v, pre)) : ∀ r ∈ pre,
      EncoderCodings.stmtCount (SliceCodings.settled (codingCost sc)) r ≤
        count (SliceCodings.settled (codingCost sc)) (.call "#sliceRaw" [b, i, j]) := by
  intro r hr
  have ⟨open_, plain⟩ := settled_charges sc
  have ⟨blocks, _, own, low⟩ := totalOpen_recorded open_ law (.inl plain) h r hr
  exact EncoderCodings.stmtCount_le.mpr ⟨own ▸ low trivial, by simp [blocks]⟩

/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceOpenBounds.views_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms views_empty
/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceOpenBounds.map_node_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms map_node_le
/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceOpenBounds.node_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms node_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceOpenBounds.open_recorded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms open_recorded
/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceOpenBounds.totalOpen_payment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms totalOpen_payment
/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceOpenBounds.totalOpen_settled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms totalOpen_settled

end Solidity.ElabKnotLaws.RankClosed.SliceOpenBounds

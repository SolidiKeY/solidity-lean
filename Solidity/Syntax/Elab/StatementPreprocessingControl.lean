import Solidity.Syntax.Elab.MeasureV2
import Solidity.Syntax.Elab.NarrowPreprocessingTraversal

namespace Solidity

open Semantics

private theorem bindOk {α β : Type} {x : Except String α}
    {f : α → Except String β} {b : β} (h : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error err => cases h
  | ok a => exact ⟨a, rfl, h⟩

namespace ElabLoopMeasure

private theorem bytesStmt_preserves (C : Contract) (Γ : ECtx) (s out : RawStmt)
    (success : bytesStmt C Γ s = .ok out) :
    out.control = s.control ∧ CalleeKernel.stmtWeight out = CalleeKernel.stmtWeight s := by
  unfold bytesStmt at success
  obtain ⟨mid, step, finish⟩ := bindOk success
  have control := RawStmt.mapExprsM_control (bytesPure C Γ) s
  have weight := CalleeKernel.mapExprsM_weight (bytesPure C Γ) s
  rw [step] at control weight
  change (Except.ok mid.control : Except String StmtControl) = .ok s.control at control
  change (Except.ok (CalleeKernel.stmtWeight mid) : Except String Nat) =
    .ok (CalleeKernel.stmtWeight s) at weight
  rw [← Except.ok.inj control, ← Except.ok.inj weight]
  split at finish
  all_goals
    repeat' (obtain ⟨_, _, finish⟩ := bindOk finish)
    cases finish
    exact ⟨rfl, rfl⟩

/-- Byte preprocessing can rewrite only a statement's own expressions, even
when it applies an additional conversion to the value written by the node. -/
theorem bytesStmt_control (C : Contract) (Γ : ECtx) (s out : RawStmt)
    (success : bytesStmt C Γ s = .ok out) : out.control = s.control :=
  (bytesStmt_preserves C Γ s out success).1

/-- The extra conversions leave the first statement-ranking component intact. -/
theorem bytesStmt_count (C : Contract) (Γ : ECtx) (s out : RawStmt)
    (success : bytesStmt C Γ s = .ok out) : stmtCount out = stmtCount s := by
  simpa only [controlCount_eq] using congrArg controlCount (bytesStmt_control C Γ s out success)

/-- The callee-side control weight, which counts `for` initializers twice,
is also constant across preprocessing. -/
theorem bytesStmt_weight (C : Contract) (Γ : ECtx) (s out : RawStmt)
    (success : bytesStmt C Γ s = .ok out) :
    CalleeKernel.stmtWeight out = CalleeKernel.stmtWeight s :=
  (bytesStmt_preserves C Γ s out success).2

end ElabLoopMeasure

private def ExprOrigins (f : RawExpr → Except String RawExpr) (input output : List RawExpr) : Prop :=
  ∀ y, y ∈ output → ∃ x, x ∈ input ∧ (x = y ∨ f x = .ok y)

private theorem origins_refl (f : RawExpr → Except String RawExpr) (xs : List RawExpr) :
    ExprOrigins f xs xs := fun x hx => ⟨x, hx, Or.inl rfl⟩

private theorem origins_cons {f : RawExpr → Except String RawExpr} {x y : RawExpr}
    {xs ys : List RawExpr} (h : f x = .ok y) (tail : ExprOrigins f xs ys) :
    ExprOrigins f (x :: xs) (y :: ys) := by
  intro z hz
  rcases List.mem_cons.mp hz with rfl | hz
  · exact ⟨x, List.mem_cons_self, Or.inr h⟩
  · obtain ⟨w, hw, hwy⟩ := tail z hz
    exact ⟨w, List.mem_cons_of_mem _ hw, hwy⟩

private theorem origins_append {f : RawExpr → Except String RawExpr} {xs ys zs ws : List RawExpr}
    (h₁ : ExprOrigins f xs ys) (h₂ : ExprOrigins f zs ws) :
    ExprOrigins f (xs ++ zs) (ys ++ ws) := by
  intro y hy
  rcases List.mem_append.mp hy with hy | hy
  · obtain ⟨x, hx, hxy⟩ := h₁ y hy
    exact ⟨x, List.mem_append_left _ hx, hxy⟩
  · obtain ⟨x, hx, hxy⟩ := h₂ y hy
    exact ⟨x, List.mem_append_right _ hx, hxy⟩

private theorem listOrigins (f : RawExpr → Except String RawExpr) (xs ys : List RawExpr)
    (h : xs.mapM f = .ok ys) : ExprOrigins f xs ys := by
  induction xs generalizing ys with
  | nil => cases h; exact origins_refl f []
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    obtain ⟨y, hxy, h⟩ := bindOk h
    obtain ⟨tail, ht, h⟩ := bindOk h
    cases h
    exact origins_cons hxy (ih _ ht)

private theorem optOrigins (f : RawExpr → Except String RawExpr) (x y : Option RawExpr)
    (h : x.mapM f = .ok y) : ExprOrigins f x.toList y.toList := by
  cases x with
  | none => cases h; exact origins_refl f []
  | some x =>
    cases hf : f x with
    | error err => simp only [Option.mapM_some, hf] at h; cases h
    | ok z =>
      simp only [Option.mapM_some, hf] at h
      cases h
      exact origins_cons hf (origins_refl f [])

private theorem targetOrigins (f : RawExpr → Except String RawExpr) (xs ys : List (Option RawExpr))
    (h : xs.mapM (·.mapM f) = .ok ys) :
    ExprOrigins f (xs.filterMap id) (ys.filterMap id) := by
  induction xs generalizing ys with
  | nil => cases h; exact origins_refl f []
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    obtain ⟨y, hxy, h⟩ := bindOk h
    obtain ⟨tail, ht, h⟩ := bindOk h
    cases h
    have ho := optOrigins f x y hxy
    have hh := origins_append ho (ih _ ht)
    cases x <;> cases y <;> simpa [List.filterMap_cons] using hh

private theorem loopSpecOrigins (f : RawExpr → Except String RawExpr) (a b : RawLoopSpec)
    (h : a.mapM f = .ok b) : ExprOrigins f a.exprs b.exprs := by
  unfold RawLoopSpec.mapM at h
  obtain ⟨inv, hi, h⟩ := bindOk h
  obtain ⟨dec, hd, h⟩ := bindOk h
  cases h
  exact origins_append (origins_append (listOrigins f _ _ hi) (origins_refl f _)) (optOrigins f _ _ hd)

/-- The expressions inspected by the elaborator after a successful statement
rewrite come from its original own expressions. The quantified invariant
clauses are retained, and a typed send's implicit destination remains absent
from `RawStmt.exprs` even though the monadic traversal visits it. -/
theorem RawStmt.mapExprsM_origin (f : RawExpr → Except String RawExpr) (s out : RawStmt)
    (h : s.mapExprsM f = .ok out) (y : RawExpr) (hy : y ∈ out.exprs) :
    ∃ x, x ∈ s.exprs ∧ (x = y ∨ f x = .ok y) := by
  suffices ExprOrigins f s.exprs out.exprs from this y hy
  clear y hy
  cases s
  case send T x r a g =>
    cases T <;> simp only [RawStmt.mapExprsM] at h
    all_goals
      repeat' (obtain ⟨_, _, h⟩ := bindOk h)
      cases h
      simp only [RawStmt.exprs]
    · exact origins_cons (by assumption) (origins_cons (by assumption)
        (origins_cons (by assumption) (origins_refl f _)))
    · exact origins_cons (by assumption) (origins_cons (by assumption) (origins_refl f _))
  all_goals
    simp only [RawStmt.mapExprsM] at h
    repeat' (obtain ⟨_, _, h⟩ := bindOk h)
    cases h
    simp only [RawStmt.exprs]
    first
    | exact origins_refl f _
    | exact origins_cons (by assumption) (origins_refl f _)
    | exact origins_cons (by assumption) (origins_cons (by assumption) (origins_refl f _))
    | exact optOrigins f _ _ (by assumption)
    | exact listOrigins f _ _ (by assumption)
    | exact origins_cons (by assumption) (listOrigins f _ _ (by assumption))
    | exact origins_append (targetOrigins f _ _ (by assumption))
        (origins_cons (by assumption) (origins_refl f _))
    | exact origins_append (loopSpecOrigins f _ _ (by assumption)) (optOrigins f _ _ (by assumption))
    | exact origins_append (loopSpecOrigins f _ _ (by assumption))
        (origins_cons (by assumption) (origins_refl f _))

/-- An affine bound on the rewrite transfers to every expression the
elaborator inspects in the successful output. -/
theorem RawStmt.mapExprsM_own_bound (f : RawExpr → Except String RawExpr) (s out : RawStmt)
    (h : s.mapExprsM f = .ok out) (y : RawExpr) (hy : y ∈ out.exprs)
    (weight : RawExpr → Nat) (k b n : Nat) (hk : 1 ≤ k)
    (input : ∀ x ∈ s.exprs, weight x ≤ n)
    (bound : ∀ x z, f x = .ok z → weight z ≤ k * weight x + b) : weight y ≤ k * n + b := by
  obtain ⟨x, hx, kept | rewritten⟩ := RawStmt.mapExprsM_origin f s out h y hy
  · subst y
    have scaled : n ≤ k * n := by simpa using Nat.mul_le_mul_right n hk
    exact Nat.le_trans (Nat.le_trans (input x hx) scaled) (Nat.le_add_right _ _)
  · exact Nat.le_trans (bound x y rewritten) (Nat.add_le_add_right (Nat.mul_le_mul_left k (input x hx)) b)

/-- The height bound is relative to the whole input statement, including its
nested blocks, so it can be used to bound calls from the statement entry. -/
theorem RawStmt.mapExprsM_own_height (f : RawExpr → Except String RawExpr) (s out : RawStmt)
    (h : s.mapExprsM f = .ok out) (y : RawExpr) (hy : y ∈ out.exprs)
    (k b : Nat) (hk : 1 ≤ k)
    (bound : ∀ x z, f x = .ok z → ElabCallHeight.height z ≤ k * ElabCallHeight.height x + b) :
    ElabCallHeight.height y ≤ k * ElabV2.stmtHeight s + b :=
  RawStmt.mapExprsM_own_bound f s out h y hy ElabCallHeight.height k b _ hk
    (fun _ hx => Nat.le_trans (ElabCallHeight.mem_height_le hx) (ElabV2.exprs_le_stmtHeight s)) bound

/-- The extra byte conversions made after mapping a statement can add at
most one widening wrapper to an expression. The two premises are the bounds
on the recursive expression pass and on its implicit byte conversion. -/
theorem RawStmt.bytesStmt_own_nodes (C : Contract) (Γ : ECtx) (s out : RawStmt)
    (success : bytesStmt C Γ s = .ok out) (y : RawExpr) (hy : y ∈ out.exprs) (n : Nat)
    (input : ∀ x ∈ s.exprs, x.nodes ≤ n)
    (exprBound : ∀ x z, bytesPure C Γ x = .ok z → z.nodes + 3 ≤ 4 * x.nodes)
    (castBound : ∀ w original e z, toBytesAt? C Γ w original e = .ok z → z.nodes ≤ e.nodes + 3) :
    y.nodes ≤ 4 * n + 3 := by
  unfold bytesStmt at success
  obtain ⟨mid, step, finish⟩ := bindOk success
  have beforeCast (e : RawExpr) (hm : e ∈ mid.exprs) : e.nodes ≤ 4 * n := by
    simpa only [Nat.add_zero] using RawStmt.mapExprsM_own_bound (bytesPure C Γ) s mid step e hm
      RawExpr.nodes 4 0 n (by decide) input
      (fun x z h => Nat.le_trans (Nat.le_add_right _ _) (exprBound x z h))
  have retained (e : RawExpr) (hm : e ∈ mid.exprs) : e.nodes ≤ 4 * n + 3 :=
    Nat.le_trans (beforeCast e hm) (Nat.le_add_right _ _)
  have converted {w : Option Nat} {original e z : RawExpr}
      (run : toBytesAt? C Γ w original e = .ok z) (hm : e ∈ mid.exprs) : z.nodes ≤ 4 * n + 3 :=
    Nat.le_trans (castBound w original e z run) (Nat.add_le_add_right (beforeCast e hm) _)
  split at finish
  · obtain ⟨cast, castRun, finish⟩ := bindOk finish
    cases finish
    have hy' : y = cast := List.mem_singleton.mp hy
    subst y
    exact converted castRun List.mem_cons_self
  case h_5 =>
    cases finish
    exact retained y hy
  all_goals
    obtain ⟨cast, castRun, finish⟩ := bindOk finish
    cases finish
    rcases List.mem_cons.mp hy with hy' | tail
    · exact retained y (List.mem_cons.mpr (Or.inl hy'))
    · have hy' : y = cast := List.mem_singleton.mp tail
      subst y
      exact converted castRun (List.mem_cons_of_mem _ List.mem_cons_self)

/-- The production unchecked-width pass produces no own expression more than
11 times the input statement's height, including specification expressions. -/
theorem RawStmt.narrowPure_own_height (C : Contract) (unc : Bool) (Γ : ECtx) (s out : RawStmt)
    (run : s.mapExprsM (narrowPure C unc Γ) = .ok out) (y : RawExpr) (hy : y ∈ out.exprs) :
    ElabCallHeight.height y ≤ 11 * ElabV2.stmtHeight s := by
  simpa only [Nat.add_zero] using RawStmt.mapExprsM_own_height (narrowPure C unc Γ) s out run y hy
    11 0 (by decide) (fun x z h => by simpa only [Nat.add_zero] using
      ElabCallHeight.narrowPure_height C unc Γ x z h)

end Solidity

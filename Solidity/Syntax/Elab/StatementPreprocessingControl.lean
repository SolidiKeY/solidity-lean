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


namespace RawExpr

/-- Named arguments reserve room for all written labels. The actual
normalizer can pad missing values or select the same value more than once. -/
def branchWidth (e : RawExpr) : Nat :=
  match e with
  | .named _ labels args => max labels.length args.length
  | e => e.parts.length

/-- Every node has width at most the supplied bound. Named-call labels count
even when the raw argument list is shorter. -/
inductive WidthLE (width : Nat) : RawExpr → Prop
  | intro {e : RawExpr} : e.branchWidth ≤ width →
      (∀ a ∈ e.parts, WidthLE width a) → WidthLE width e

theorem WidthLE.root {width : Nat} {e : RawExpr} (he : WidthLE width e) :
    e.branchWidth ≤ width := by
  cases he with
  | intro root _ => exact root

theorem WidthLE.child {width : Nat} {e a : RawExpr} (he : WidthLE width e) (ha : a ∈ e.parts) :
    WidthLE width a := by
  cases he with
  | intro _ child => exact child a ha

private theorem mapM_widthLE {width : Nat} {f : RawExpr → Except String RawExpr}
    (preserves : ∀ a b, WidthLE width a → f a = .ok b → WidthLE width b)
    {xs ys : List RawExpr} (input : ∀ a ∈ xs, WidthLE width a) (run : xs.mapM f = .ok ys) :
    xs.length = ys.length ∧ ∀ b ∈ ys, WidthLE width b := by
  induction xs generalizing ys with
  | nil => cases run; exact ⟨rfl, by simp⟩
  | cons a xs ih =>
    simp only [List.mapM_cons] at run
    obtain ⟨b, hb, run⟩ := bindOk run
    obtain ⟨bs, hbs, run⟩ := bindOk run
    cases run
    have head := preserves a b (input a List.mem_cons_self) hb
    have ⟨length, tail⟩ := ih (fun x hx => input x (List.mem_cons_of_mem _ hx)) hbs
    refine ⟨congrArg Nat.succ length, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact head
    · exact tail x hx

private theorem mapMFuel_widthLE {width : Nat} {f : RawExpr → Except String RawExpr}
    (preserves : ∀ a b, WidthLE width a → f a = .ok b → WidthLE width b)
    (fuel : Nat) {e out : RawExpr} (input : WidthLE width e)
    (run : e.mapMFuel f fuel = .ok out) : WidthLE width out := by
  induction fuel generalizing e out with
  | zero => cases run
  | succ fuel ih =>
    rw [RawExpr.mapMFuel_succ] at run
    obtain ⟨mid, step, run⟩ := bindOk run
    have widthMid := preserves e mid input step
    have root := widthMid.root
    have child : ∀ a ∈ mid.parts, WidthLE width a := fun _ h => widthMid.child h
    cases mid <;> simp only [] at run
    all_goals
      repeat' first
        | (obtain ⟨b, hb, run⟩ := bindOk run
           have childBound := ih (child _ (by simp [RawExpr.parts])) hb)
        | (obtain ⟨bs, hs, run⟩ := bindOk run
           have ⟨length, allChildren⟩ := mapM_widthLE (fun _ _ h => ih h)
             (fun _ ha => child _ (by simpa only [RawExpr.parts] using ha)) hs)
      cases run
      refine .intro ?_ ?_
      · first
        | simpa only [branchWidth, RawExpr.parts, ← length] using root
        | exact root
      · first
        | exact allChildren
        | simp_all [RawExpr.parts]

/-- Successful named-argument ordering cannot increase the tree's reserved
branch width. The declaration match checks the exact length of the written
labels, while descendants are selected from existing arguments or zero. -/
theorem orderNamed_widthLE {width : Nat} (funs : List (Name × FunDecl)) {e out : RawExpr}
    (input : WidthLE width e) (run : e.orderNamed funs = .ok out) : WidthLE width out := by
  unfold RawExpr.orderNamed RawExpr.mapM at run
  refine mapMFuel_widthLE ?_ _ input run
  intro a b ha hb
  cases a <;> simp only [] at hb
  all_goals try (cases hb; exact ha)
  case call f args =>
    split at hb
    · cases hb; exact ha
    · split at hb
      · split at hb
        · cases hb
          exact .intro ha.root (fun _ hm => ha.child hm)
        · cases hb
      · cases hb; exact ha
  case named f labels args =>
    split at hb
    · rename_i d hd
      split at hb
      · rename_i hlabels
        simp only [pure_bind] at hb
        split at hb
        · cases hb
        · cases hb
          have labelsLength : labels.length = d.params.length := by
            simp only [Bool.and_eq_true, beq_iff_eq, List.length_map] at hlabels
            exact hlabels.1
          refine .intro ?_ ?_
          · simpa only [branchWidth, RawExpr.parts, List.length_map, ← labelsLength] using
              Nat.le_trans (Nat.le_max_left labels.length args.length) ha.root
          · intro child mem
            simp only [RawExpr.parts, List.mem_map] at mem
            obtain ⟨p, _, rfl⟩ := mem
            cases found : lookupBy p (labels.zip args) with
            | none => exact .intro (Nat.zero_le _) (by simp [RawExpr.parts])
            | some arg =>
              exact ha.child (List.of_mem_zip (lookupBy_eq_some_mem found)).2
      · cases hb
    · cases hb; exact ha


private theorem parts_length_le_branchWidth (e : RawExpr) :
    e.parts.length ≤ e.branchWidth := by
  cases e <;> try exact Nat.le_refl _
  exact Nat.le_max_right _ _

private theorem nodes_eq_parts (e : RawExpr) : e.nodes = 1 + nodesList e.parts := by
  cases e <;> simp only [nodes, parts, nodesList] <;> omega

private theorem height_ge_parts (e : RawExpr) :
    1 + ElabCallHeight.heights e.parts ≤ ElabCallHeight.height e := by
  cases e <;> simp only [parts, ElabCallHeight.height, ElabCallHeight.heights] <;> try omega
  case call f args =>
    suffices 0 < ElabCallHeight.cost f by omega
    unfold ElabCallHeight.cost
    split <;> first | decide | (split <;> decide)

private theorem nodesList_le_length_mul {args : List RawExpr} {bound : Nat}
    (h : ∀ a ∈ args, a.nodes ≤ bound) : nodesList args ≤ args.length * bound := by
  induction args with
  | nil => simp [nodesList]
  | cons a args ih =>
    have head := h a List.mem_cons_self
    have tail := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    simp only [nodesList, List.length_cons, Nat.succ_mul]
    omega

/-- Bounded branch width converts weighted height into a bound on the actual
number of nodes, even when arguments repeat. -/
theorem WidthLE.nodes_le {width : Nat} {e : RawExpr} (h : WidthLE width e) :
    e.nodes ≤ (width + 1) ^ ElabCallHeight.height e := by
  induction h with
  | @intro e root _ ih =>
    let bound := (width + 1) ^ (ElabCallHeight.height e - 1)
    have children : ∀ a ∈ e.parts, a.nodes ≤ bound := by
      intro a mem
      have ha := ElabCallHeight.mem_height_le mem
      have height := height_ge_parts e
      exact Nat.le_trans (ih a mem) (Nat.pow_le_pow_right (by omega) (by omega))
    have widthBound := Nat.le_trans (parts_length_le_branchWidth e) root
    have pos : 0 < bound := Nat.pow_pos (by omega)
    have exponent : ElabCallHeight.height e - 1 + 1 = ElabCallHeight.height e := by
      have := ElabCallHeight.height_pos e
      omega
    calc
      e.nodes = 1 + nodesList e.parts := nodes_eq_parts e
      _ ≤ 1 + width * bound := Nat.add_le_add_left
        (Nat.le_trans (nodesList_le_length_mul children) (Nat.mul_le_mul_right _ widthBound)) _
      _ ≤ (width + 1) * bound := by rw [Nat.add_mul, Nat.one_mul]; omega
      _ = (width + 1) ^ ElabCallHeight.height e := by
        rw [← exponent, Nat.pow_succ, Nat.mul_comm]

end RawExpr

/-- The actual named-argument pass on a statement keeps the width bound for
each of its own expressions, including any expressions retained verbatim. -/
theorem RawStmt.orderNamed_own_widthLE {width : Nat} (funs : List (Name × FunDecl))
    {s out : RawStmt} (input : ∀ a ∈ s.exprs, RawExpr.WidthLE width a)
    (run : s.mapExprsM (RawExpr.orderNamed funs) = .ok out) :
    ∀ b ∈ out.exprs, RawExpr.WidthLE width b := by
  intro b mem
  obtain ⟨a, ha, retained | rewritten⟩ :=
    RawStmt.mapExprsM_origin (RawExpr.orderNamed funs) s out run b mem
  · subst b
    exact input a ha
  · exact RawExpr.orderNamed_widthLE funs (input a ha) rewritten


namespace RawStmt

open ElabV2

private def blockHeight (s : RawStmt) : Nat :=
  s.blocks.foldr (fun b n => max (listHeight b) n) 0

private theorem blocks_le_stmtHeight (s : RawStmt) : blockHeight s ≤ stmtHeight s := by
  cases s <;> simp only [blockHeight, blocks, List.foldr_cons, List.foldr_nil, Nat.max_zero,
    stmtHeight] <;> omega

private theorem stmtHeight_le_parts (s : RawStmt) :
    stmtHeight s ≤ max (ElabCallHeight.heights s.exprs + 9) (blockHeight s) := by
  cases s <;> simp only [blockHeight, blocks, List.foldr_cons, List.foldr_nil, Nat.max_zero,
    stmtHeight, exprs, ElabCallHeight.heights] <;> try omega
  case call f args =>
    cases f <;> simp only [] <;> try omega
    case name g =>
      have cost : ElabCallHeight.cost g ≤ 9 := by
        unfold ElabCallHeight.cost
        split <;> first | decide | (split <;> decide)
      simp only [ElabCallHeight.height]
      omega

/-- Mapping a statement's own expressions keeps its child blocks verbatim. -/
theorem mapExprsM_blocks (f : RawExpr → Except String RawExpr) (s out : RawStmt)
    (run : s.mapExprsM f = .ok out) : out.blocks = s.blocks := by
  cases s <;> simp only [RawStmt.mapExprsM] at run
  all_goals
    repeat' (obtain ⟨_, _, run⟩ := bindOk run)
    cases run
    rfl

private theorem heights_le_of_mem (es : List RawExpr) (n : Nat)
    (bound : ∀ a ∈ es, ElabCallHeight.height a ≤ n) : ElabCallHeight.heights es ≤ n := by
  induction es with
  | nil => exact Nat.zero_le _
  | cons a es ih =>
    exact Nat.max_le.mpr ⟨bound a List.mem_cons_self, ih (fun b hb => bound b (List.mem_cons_of_mem _ hb))⟩

/-- A step that keeps its child blocks can be bounded using just the incoming
statement height and the outgoing own expressions. The extra reserve covers
the call cost when the outgoing callee is a direct name. -/
theorem stmtHeight_le_of_blocks_eq {s out : RawStmt} {n : Nat}
    (keepBlocks : out.blocks = s.blocks) (prior : stmtHeight s ≤ n)
    (own : ElabCallHeight.heights out.exprs ≤ n) : stmtHeight out ≤ n + 9 := by
  have oldBlock := blocks_le_stmtHeight s
  have keep : blockHeight out = blockHeight s :=
    congrArg (List.foldr (fun q m => max (listHeight q) m) 0) keepBlocks
  have full := stmtHeight_le_parts out
  omega

/-- An own-expression bound gives a bound for the whole statement. Child
blocks retain their original height, and direct calls reserve their call cost. -/
theorem mapExprsM_stmtHeight (f : RawExpr → Except String RawExpr) (s out : RawStmt)
    (run : s.mapExprsM f = .ok out) (k b : Nat) (positive : 1 ≤ k)
    (bound : ∀ x y, f x = .ok y → ElabCallHeight.height y ≤ k * ElabCallHeight.height x + b) :
    stmtHeight out ≤ k * stmtHeight s + b + 9 := by
  have own := heights_le_of_mem out.exprs (k * stmtHeight s + b)
    (fun e he => mapExprsM_own_height f s out run e he k b positive bound)
  have scale : stmtHeight s ≤ k * stmtHeight s := by
    simpa using Nat.mul_le_mul_right (stmtHeight s) positive
  exact stmtHeight_le_of_blocks_eq (mapExprsM_blocks f s out run)
    (Nat.le_trans scale (Nat.le_add_right _ _)) own

end RawStmt

/-- The extra byte conversions change the value written by the current
statement. They keep its child statement blocks verbatim. -/
theorem RawStmt.bytesStmt_blocks [FreshNames] (C : Contract) (Γ : ECtx) (s out : RawStmt)
    (run : bytesStmt C Γ s = .ok out) : out.blocks = s.blocks := by
  unfold bytesStmt at run
  obtain ⟨mid, step, finish⟩ := bindOk run
  have keep := RawStmt.mapExprsM_blocks (bytesPure C Γ) s mid step
  rw [← keep]
  split at finish
  all_goals
    repeat' (obtain ⟨_, _, finish⟩ := bindOk finish)
    cases finish
    rfl

end Solidity

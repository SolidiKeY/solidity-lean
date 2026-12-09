import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Tuple
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.ScalarConversion
import Solidity.Correctness.Lowering.Total.Decode.AnnotatedExpr

/-! Tuple-rooted scalar initializers. At the scalar declaration context `S.at L` the actual
Source root inference of the parenthesized form `paren a` runs at fuel
`(paren a).nodes.length + 1`; its child `a` is entered at the predecessor fuel
`(paren a).nodes.length`, which is the explicit local obligation `ParenChild`. No root
inference equation, completeness, faithfulness or decoding success is assumed. The raw
singleton tuple has no canonical expression spelling (the decoder refuses it), so the paren
root is not reached from a decoded initializer; only its singleton component is. Child
equations at `Typed.infer`'s own fuel still need fuel monotonicity to meet `ParenChild`. Every other tuple root (empty, leading or trailing hole,
two or more components) is refused by the actual scalar declaration whatever its children
infer. The target `Solidity.Goals.lowerLoopsCorrect` remains Unstated (H3285). -/
namespace Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.ScalarInitializerChildInference.Tuple

open Source (Syn STy Typed TypedSlots)
open CallSpellExt
open SuccessfulExpr.Tuple (inferN_paren inferN_paren_refused tryConst_paren_types
  inferN_emptyHead singleton_infers decode_singleton_refused)
open SuccessfulExpr.Capture (ScalarKind ScalarDeclResult infer_declInit_conversion_refused)

variable {Γ : Source.Ctx} {a : Syn .expr} {σ : STy}

/-- The parenthesized spelling of `a`. -/
abbrev paren (a : Syn .expr) : Syn .expr := .tuple (.some a) .nil

/-- The paren root adds exactly three nodes: the tuple, the present slot and the empty tail. -/
theorem paren_nodes (a : Syn .expr) : (paren a).nodes.length = a.nodes.length + 3 := by
  simp [Syn.nodes]

/-- The local child obligation of the paren root: actual child inference at the root's
predecessor fuel, in the root's own context. The original step discharges it by induction. -/
abbrev ParenChild (Γ : Source.Ctx) (a : Syn .expr) (σ : STy) (d : Typed Γ a σ) : Prop :=
  Typed.inferN (paren a).nodes.length Γ a = some ⟨σ, d⟩

/-- The actual root equation: constant inference first, then the paren of the child. -/
theorem infer_paren {d : Typed Γ a σ} (child : ParenChild Γ a σ d) :
    Typed.infer Γ (paren a) =
      (Source.tryConst Γ (paren a)).orElse (fun _ => some ⟨σ, .paren d⟩) :=
  inferN_paren child

/-- The paren root keeps the child's Source type, including through the constant branch. -/
theorem infer_paren_success {d : Typed Γ a σ} (child : ParenChild Γ a σ d) :
    ∃ d', Typed.infer Γ (paren a) = some ⟨σ, d'⟩ :=
  SuccessfulExpr.Tuple.inferN_paren_success child

/-- When the child is not a literal constant the root derivation is the child's own paren,
so its resolved term is exactly the child's and no paren node exists to annotate. -/
theorem infer_paren_nonconst {d : Typed Γ a σ} (child : ParenChild Γ a σ d)
    (nonconst : Source.tryConst Γ a = none) :
    Typed.infer Γ (paren a) = some ⟨σ, .paren d⟩ ∧ (Typed.paren d).toR = d.toR := by
  have hp := tryConst_paren_types (Γ := Γ) (a := a)
  cases ht : Source.tryConst Γ (paren a) with
  | none => exact ⟨by rw [infer_paren child, ht]; rfl, rfl⟩
  | some _ => simp [nonconst, ht] at hp

/-- A literal constant child gives the paren root the same constant type. -/
theorem infer_paren_const {d : Typed Γ a σ} (child : ParenChild Γ a σ d)
    {v : Source.Inferred Γ a} (const : Source.tryConst Γ a = some v) :
    v.1 = σ ∧ ∃ w : Source.Inferred Γ (paren a), Source.tryConst Γ (paren a) = some w ∧
      w.1 = v.1 ∧ Typed.infer Γ (paren a) = some w := by
  have hv : v.1 = σ := by
    rw [ParenChild, paren_nodes] at child
    have hi : Typed.inferN (a.nodes.length + 2 + 1) Γ a = some v := by
      change (Source.tryConst Γ a).orElse _ = _
      rw [const]; rfl
    rw [hi] at child; cases child; rfl
  refine ⟨hv, ?_⟩
  have hp := tryConst_paren_types (Γ := Γ) (a := a)
  cases ht : Source.tryConst Γ (paren a) with
  | none => simp [const, ht] at hp
  | some w =>
    simp only [const, ht, Option.map_some, Option.some.injEq] at hp
    exact ⟨w, rfl, hp, by rw [infer_paren child, ht]; rfl⟩

/-- A refused child leaves only the constant branch at the root. -/
theorem infer_paren_refused (child : Typed.inferN (paren a).nodes.length Γ a = none) :
    Typed.infer Γ (paren a) = Source.tryConst Γ (paren a) :=
  inferN_paren_refused child

/-- A refused non-constant child refuses the root. -/
theorem infer_paren_none (child : Typed.inferN (paren a).nodes.length Γ a = none)
    (nonconst : Source.tryConst Γ a = none) : Typed.infer Γ (paren a) = none := by
  have hp := tryConst_paren_types (Γ := Γ) (a := a)
  rw [infer_paren_refused child]
  cases ht : Source.tryConst Γ (paren a) with
  | none => rfl
  | some _ => simp [nonconst, ht] at hp

/-- A declaration whose initializer inference fails is refused. -/
theorem decl_child_refused (k : ScalarKind) (S : Source.Ctx) (L : List (String × STy))
    (z : String) {e : Syn .expr} (refused : Typed.infer (S.at L) e = none) :
    Source.StmtD.inferSimple S (k := .body) L
      (.declVar (.varDecl (.elem k.elem) none z) (.some e)) = none := by
  simp only [Source.StmtD.inferSimple]
  split
  · split
    · rw [refused]; rfl
    · rfl
  · rfl

/-- At a scalar declaration the paren root is decided by the child's type alone. -/
theorem paren_decl_result (k : ScalarKind) (S : Source.Ctx) (L : List (String × STy))
    (z : String) {d : Typed (S.at L) a σ} (child : ParenChild (S.at L) a σ d) :
    ScalarDeclResult k S L z (paren a) (σ.implicit S.isBase S.mapFree k.ty) := by
  obtain ⟨_, root⟩ := infer_paren_success child
  exact k.decl_result S L z root

variable {T : Tables} {R : Registry}

/-- The paren root from a canonically spelled child: the child's singleton component
spelling, the decoder's refusal of the raw singleton tuple (no root spelling), and the actual root and slot
inference equations with the declaration verdict, from the local child equation only. -/
theorem paren_child_inference (k : ScalarKind) (S : Source.Ctx) (L : List (String × STy))
    (z : String) {e : RawExpr} {d : Typed (S.at L) a σ}
    (spelling : ExprX T R e a) (child : ParenChild (S.at L) a σ d) :
    ComponentsX T R [e] (.cons (.some a) .nil) ∧
    Calls.components T R [e] = some (.cons (.some a) .nil) ∧
    Calls.expr T R (.tuple [e]) = none ∧
    TypedSlots.infer (S.at L) (.cons (.some a) .nil) = some ⟨[σ], .cons d .nil⟩ ∧
    Typed.infer (S.at L) (paren a) =
      (Source.tryConst (S.at L) (paren a)).orElse (fun _ => some ⟨σ, .paren d⟩) ∧
    (∃ d', Typed.infer (S.at L) (paren a) = some ⟨σ, d'⟩) ∧
    ScalarDeclResult k S L z (paren a) (σ.implicit S.isBase S.mapFree k.ty) := by
  have child' : Typed.inferN (a.nodes.length + 2 + 1) (S.at L) a = some ⟨σ, d⟩ := by
    rw [ParenChild, paren_nodes] at child; exact child
  obtain ⟨c1, c2, slots⟩ := singleton_infers (n := a.nodes.length + 2) spelling child'
  refine ⟨c1, c2, decode_singleton_refused e, ?_, infer_paren child,
    infer_paren_success child, paren_decl_result k S L z child⟩
  have : (Syn.cons (.some a) Syn.nil).nodes.length + 1 = a.nodes.length + 2 + 2 := by
    simp [Syn.nodes]
  unfold TypedSlots.infer; rw [this]; exact slots

/-! Refusals. -/

/-- Without a first value (empty tuple or leading hole) the root never infers. -/
theorem infer_emptyHead (s : Syn (.list (.opt .expr))) :
    Typed.infer Γ (.tuple .none s) = none :=
  inferN_emptyHead s

/-- A tuple with a second slot is never a literal constant. -/
theorem tryConst_multi (x b : Syn (.opt .expr)) (s : Syn (.list (.opt .expr))) :
    Source.tryConst Γ (.tuple x (.cons b s)) = none := by
  cases x <;> rfl

/-- Any successful inference of a root with two or more slots has a tuple type. -/
theorem inferN_multi_tuple (n : Nat) (x b : Syn (.opt .expr))
    (s : Syn (.list (.opt .expr))) {r : Source.Inferred Γ (.tuple x (.cons b s))}
    (h : Typed.inferN n Γ (.tuple x (.cons b s)) = some r) : ∃ τs, r.1 = .tuple τs := by
  cases n with
  | zero => cases h
  | succ n =>
    cases x with
    | none => cases h
    | some a =>
      cases ha : Typed.inferN n Γ a with
      | none => simp [Typed.inferN, ha, tryConst_multi] at h
      | some p =>
        cases hs : TypedSlots.inferN n Γ (.cons b s) with
        | none => simp [Typed.inferN, ha, hs, tryConst_multi] at h
        | some q =>
          obtain ⟨τs, ds⟩ := q
          cases τs with
          | nil => simp [Typed.inferN, ha, hs, tryConst_multi] at h
          | cons _ _ => simp [Typed.inferN, ha, hs, tryConst_multi] at h; subst h; exact ⟨_, rfl⟩

/-- No tuple type converts to a scalar declaration type. -/
theorem tuple_not_scalar (k : ScalarKind) (S : Source.Ctx) (τs : List STy) :
    (STy.tuple τs).implicit S.isBase S.mapFree k.ty = false := by
  cases k <;> rfl

/-- A scalar declaration refuses every root with two or more slots, holes included,
whatever its components infer. -/
theorem decl_multi_refused (k : ScalarKind) (S : Source.Ctx) (L : List (String × STy))
    (z : String) (x b : Syn (.opt .expr)) (s : Syn (.list (.opt .expr))) :
    Source.StmtD.inferSimple S (k := .body) L
      (.declVar (.varDecl (.elem k.elem) none z) (.some (.tuple x (.cons b s)))) = none := by
  cases root : Typed.infer (S.at L) (.tuple x (.cons b s)) with
  | none => exact decl_child_refused k S L z root
  | some r =>
    obtain ⟨τ, d⟩ := r
    obtain ⟨τs, rfl⟩ := inferN_multi_tuple _ x b s root
    have location : Source.locOK k.ty none true = true := by
      cases k with
      | address payable => cases payable <;> rfl
      | _ => rfl
    exact infer_declInit_conversion_refused S L z rfl location root (tuple_not_scalar k S τs)

/-- A scalar declaration refuses every root without a first value, including `()`. -/
theorem decl_emptyHead_refused (k : ScalarKind) (S : Source.Ctx) (L : List (String × STy))
    (z : String) (s : Syn (.list (.opt .expr))) :
    Source.StmtD.inferSimple S (k := .body) L
      (.declVar (.varDecl (.elem k.elem) none z) (.some (.tuple .none s))) = none :=
  decl_child_refused k S L z (infer_emptyHead s)

/-- A trailing hole refuses the root inference itself, whatever the first child infers. -/
theorem infer_trailing_hole (a : Syn .expr) (s : Syn (.list (.opt .expr))) :
    Typed.infer Γ (.tuple (.some a) (.cons .none s)) = none := by
  unfold Typed.infer
  generalize (Syn.tuple (.some a) (.cons .none s)).nodes.length = n
  have hs : TypedSlots.inferN n Γ (.cons .none s) = none := by cases n <;> rfl
  cases ha : Typed.inferN n Γ a <;> simp [Typed.inferN, ha, hs, tryConst_multi]

/-! Evaluation modes of refused multi-element roots stay with their components. -/

open AnnotatedExpr in
/-- The annotated tuple's head component keeps its own subtree, mode included. -/
theorem tuple_head_mode {E : Source.Env} {Γ : Source.RCtx} {τ : STy} {τs : List STy}
    (checked : Bool) (head : AnnotatedExpr.Expr E Γ τ) (rest : AnnotatedExpr.Args E Γ τs) :
    (AnnotatedExpr.Expr.tuple checked (AnnotatedExpr.Args.cons head rest)).at [0, 0] = some ⟨τ, head⟩ :=
  (AnnotatedExpr.Expr.tuple_at checked _ [0]).trans (AnnotatedExpr.Args.cons_head head rest)

end Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.ScalarInitializerChildInference.Tuple

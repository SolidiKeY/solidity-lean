import Solidity.Syntax.Elab.Context

/-!
Syntax-only occurrence coordinates. Legacy root indices are unchanged; the
otherwise omitted destination of a typed send has a separate coordinate.
These coordinates assert neither Source association nor semantic authority.
-/
namespace Solidity.Correctness.Lowering.Total.Decode.FullDomain.ExpressionRoots

/-- The extra slot is never inserted into the legacy index space. -/
inductive Root where
  | legacy (index : Nat)
  | typedSendDestination
  deriving DecidableEq, Repr

/-- The one direct expression field omitted by `RawStmt.exprs`. -/
def supplementary : RawStmt → Option RawExpr
  | .send (some _) x _ _ _ => some x
  | _ => none

/-- Constructor equations for all direct fields. Block children are separate
statements; loop annotations retain their existing expression order. -/
def direct : RawStmt → List RawExpr
  | .assign l r | .assignPush l r | .opAssign _ l r | .pushOpAssign _ l r | .assignIncDec l _ r => [l, r]
  | .decl _ _ i | .declStorage _ _ i | .declMemory _ _ i | .ret i => i.toList
  | .declStoragePush _ _ b | .declPush _ _ b | .delete b | .incDec _ b | .pushIncDec _ b | .require b | .assert b
  | .ite b _ _ | .requireMsg b _ => [b]
  | .revertErr _ as => as
  | .requireErr c _ as => c :: as
  | .revertReason m | .revertRaw m => [m]
  | .requireReason c m => [c, m]
  | .call f as => f :: as
  | .eval as => as
  | .tryCall r _ as .. => r :: as
  | .send none x r a _ => [x, r, a]
  | .send (some _) x r a _ => [r, a, x]
  | .tupleDecl _ r => [r]
  | .tupleAssign ts r => ts.filterMap id ++ [r]
  | .revert | .revertMsg _ | .assumeFalse | .unchecked _ | .checked .. | .block _ | .brk | .cont
  | .hole => []
  | .whileLoop a c _ | .doWhile a _ c | .loop a c _ => a.exprs ++ [c]
  | .forLoop a _ c _ _ => a.exprs ++ c.toList

/-- The exhaustive constructor view adds only the typed-send destination. -/
theorem direct_eq (s : RawStmt) :
    direct s = s.exprs ++ (supplementary s).toList := by
  cases s <;> simp [direct, RawStmt.exprs, supplementary]
  case send t x r a full => cases t <;> rfl

/-- Lookup preserves the legacy coordinates definitionally. -/
def rootAt (s : RawStmt) : Root → Option RawExpr
  | .legacy i => s.exprs[i]?
  | .typedSendDestination => supplementary s

/-- A finite view: every existing index, followed by the separate extra slot. -/
def roots (s : RawStmt) : List Root :=
  (List.range s.exprs.length).map Root.legacy ++
    (supplementary s).toList.map (fun _ => Root.typedSendDestination)

@[simp] theorem rootAt_legacy (s : RawStmt) (i : Nat) :
    rootAt s (.legacy i) = s.exprs[i]? := rfl

@[simp] theorem rootAt_typedSend (t : RawTy) (x r a : RawExpr) (full : Bool) :
    rootAt (.send (some t) x r a full) .typedSendDestination = some x := rfl

@[simp] theorem supplementary_untyped (x r a : RawExpr) (full : Bool) :
    supplementary (.send none x r a full) = none := rfl

/-- Constructor-complete characterization of the supplementary field. -/
theorem supplementary_eq_some_iff (s : RawStmt) (e : RawExpr) :
    supplementary s = some e ↔
      ∃ t r a full, s = .send (some t) e r a full := by
  cases s <;> simp [supplementary]
  case send t x r a full =>
    cases t <;> simp

/-- The finite list contains exactly the coordinates with a successful lookup. -/
theorem mem_roots_iff (s : RawStmt) (root : Root) :
    root ∈ roots s ↔ ∃ e, rootAt s root = some e := by
  cases root with
  | legacy i =>
    simp [roots, rootAt, List.mem_range, List.getElem?_eq_some_iff]
    constructor
    · intro h; exact ⟨_, h, rfl⟩
    · rintro ⟨_, h, _⟩; exact h
  | typedSendDestination =>
    cases h : supplementary s <;> simp [roots, rootAt, h]

/-- All direct fields, and only those fields, have a finite root coordinate. -/
theorem mem_direct_iff (s : RawStmt) (a : RawExpr) :
    a ∈ direct s ↔ ∃ root ∈ roots s, rootAt s root = some a := by
  rw [direct_eq, List.mem_append]
  constructor
  · intro h
    rcases h with h | h
    · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp h
      exact ⟨.legacy i, (mem_roots_iff _ _).mpr ⟨a, hi⟩, hi⟩
    · have h : supplementary s = some a := by simpa using h
      exact ⟨.typedSendDestination, (mem_roots_iff _ _).mpr ⟨a, h⟩, h⟩
  · rintro ⟨root, _, h⟩
    cases root with
    | legacy i => exact Or.inl (List.mem_of_getElem? h)
    | typedSendDestination => exact Or.inr (by simpa [rootAt] using h)

/-- Exact compatibility includes refusal at out-of-bounds legacy indices. -/
theorem legacy_lookup_iff (s : RawStmt) (i : Nat) (e : RawExpr) :
    rootAt s (.legacy i) = some e ↔ s.exprs[i]? = some e := Iff.rfl

/-- Typed sends keep receiver and amount at their historical indices. -/
theorem typedSend_legacy (t : RawTy) (x r a : RawExpr) (full : Bool) :
    (.send (some t) x r a full : RawStmt).exprs = [r, a] ∧
      roots (.send (some t) x r a full) =
        [.legacy 0, .legacy 1, .typedSendDestination] := ⟨rfl, rfl⟩

/-- Follow existing `parts` edges; path order is outermost first. -/
def lookup (e : RawExpr) (path : List Nat) : Option RawExpr :=
  path.foldlM (fun child i => child.parts[i]?) e

@[simp] theorem lookup_nil (e : RawExpr) : lookup e [] = some e := rfl

@[simp] theorem lookup_cons (e : RawExpr) (i : Nat) (path : List Nat) :
    lookup e (i :: path) = (e.parts[i]?).bind (fun child => lookup child path) := rfl

/-- Finite structural enumeration, with termination from the existing size lemma. -/
def paths (e : RawExpr) : List (List Nat) :=
  [] :: e.parts.zipIdx.attach.flatMap (fun child =>
    (paths child.val.1).map (fun path => child.val.2 :: path))
termination_by sizeOf e
decreasing_by
  exact RawExpr.measure_sizeOf.part _ _ (List.fst_mem_of_mem_zipIdx child.property)

/-- Structural paths compose through successful intermediate lookups. -/
theorem lookup_append (e : RawExpr) (p q : List Nat) :
    lookup e (p ++ q) = (lookup e p).bind (fun child => lookup child q) := by
  exact List.foldlM_append

/-- The enumeration is exact: it includes every and only successful path. -/
theorem mem_paths_iff (e : RawExpr) (p : List Nat) :
    p ∈ paths e ↔ ∃ a, lookup e p = some a := by
  induction p generalizing e with
  | nil =>
    constructor
    · intro _; exact ⟨e, rfl⟩
    · intro _; rw [paths]; exact List.mem_cons_self
  | cons i p ih =>
    constructor
    · intro h
      rw [paths] at h
      obtain h | h := List.mem_cons.mp h
      · cases h
      obtain ⟨c, _, hc⟩ := List.mem_flatMap.mp h
      obtain ⟨q, hq, heq⟩ := List.mem_map.mp hc
      obtain ⟨hi, hp⟩ := List.cons.inj heq
      obtain ⟨a, ha⟩ := (ih c.val.1).mp (hp ▸ hq)
      have hc := List.mem_zipIdx_iff_getElem?.mp c.property
      refine ⟨a, ?_⟩
      rw [lookup_cons, ← hi, hc]
      exact ha
    · rintro ⟨a, ha⟩
      obtain ⟨child, hc, hp⟩ := Option.bind_eq_some_iff.mp ha
      have hm := List.mk_mem_zipIdx_iff_getElem?.mpr hc
      rw [paths]
      apply List.mem_cons_of_mem
      apply List.mem_flatMap.mpr
      refine ⟨⟨(child, i), hm⟩, List.mem_attach _ _, ?_⟩
      exact List.mem_map.mpr ⟨p, (ih child).mpr ⟨a, hp⟩, rfl⟩

/-- Structural occurrence, independent of coordinates or a decoder. -/
inductive Occurs (a : RawExpr) : RawExpr → Prop where
  | here : Occurs a a
  | part {e child : RawExpr} : child ∈ e.parts → Occurs a child → Occurs a e

/-- Every structural occurrence has a successful path, and conversely. -/
theorem occurs_iff_lookup (a e : RawExpr) :
    Occurs a e ↔ ∃ p, lookup e p = some a := by
  constructor
  · intro h
    induction h with
    | here => exact ⟨[], rfl⟩
    | part hm _ ih =>
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
      obtain ⟨p, hp⟩ := ih
      exact ⟨i :: p, by rw [lookup_cons, hi]; exact hp⟩
  · rintro ⟨p, hp⟩
    induction p generalizing e with
    | nil => cases hp; exact .here
    | cons i p ih =>
      obtain ⟨child, hc, hp⟩ := Option.bind_eq_some_iff.mp hp
      exact .part (List.mem_of_getElem? hc) (ih child hp)

/-- Finite coverage of all structural occurrences, including the root itself. -/
theorem occurs_iff_finite (a e : RawExpr) :
    Occurs a e ↔ ∃ p ∈ paths e, lookup e p = some a := by
  rw [occurs_iff_lookup]
  constructor
  · rintro ⟨p, hp⟩; exact ⟨p, (mem_paths_iff e p).mpr ⟨a, hp⟩, hp⟩
  · rintro ⟨p, _, hp⟩; exact ⟨p, hp⟩

/-- Every nested occurrence of every direct field has a finite root and path. -/
theorem direct_occurrence_coverage (s : RawStmt) (a : RawExpr) :
    (∃ e ∈ direct s, Occurs a e) ↔
      ∃ root ∈ roots s, ∃ e, rootAt s root = some e ∧
        ∃ p ∈ paths e, lookup e p = some a := by
  constructor
  · rintro ⟨e, he, ha⟩
    obtain ⟨root, hr, hroot⟩ := (mem_direct_iff s e).mp he
    exact ⟨root, hr, e, hroot, (occurs_iff_finite a e).mp ha⟩
  · rintro ⟨root, hr, e, hroot, ha⟩
    exact ⟨e, (mem_direct_iff s e).mpr ⟨root, hr, hroot⟩,
      (occurs_iff_finite a e).mpr ha⟩

/-- The allocation's length is an ordinary structural child. -/
@[simp] theorem lookup_newArr (t : RawTy) (n : RawExpr) (path : List Nat) :
    lookup (.newArr t n) (0 :: path) = lookup n path := rfl

end Solidity.Correctness.Lowering.Total.Decode.FullDomain.ExpressionRoots

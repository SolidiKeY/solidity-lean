import Solidity.Syntax.Elab.MeasureV3.Foundation

/-!
# Struct-literal callback syntax bounds

The shapes below are the `captureDecl` and `finalStmts` of
`Correctness/Elab/KnotStable/HoistStructConditional`, without a downstream
import. The examples check their exact nominal declaration shapes.
These are local component bounds, not a rank or a selected-site decrease.
Concrete weights, reserve discharge and reached-scope correspondence remain
with the rank lane. No callback-success premise is used.
-/
namespace Solidity.ElabV3.StructLiterals

open Semantics

/-- The actual nominal member type and initializer are retained. -/
def capture (structName : Name) (member : (Name × Ty) × RawExpr) (y : String) : RawStmt :=
  match member.1.2 with
  | .prim _ => .decl (rawTyW (structWidths structName) member.1.2 member.1.1) y (some member.2)
  | .ref _ => .declMemory (rawTyW (structWidths structName) member.1.2 member.1.1) y (some member.2)

/-- Allocation followed by the production zip, including its truncation behavior. -/
def writes (C : Contract) (f : String) (values : List RawExpr) (x : String) : List RawStmt :=
  .declMemory (.named f) x none ::
    ((C.structFields f).zip values).map fun member =>
      .assign (.field (.name x) member.1.1) member.2

/-- Full statement traversal potential, not merely an initializer proxy. -/
abbrev potential (w : ExprWeights) (s : RawStmt) : Nat :=
  exprPotentials w (s.flatMapDeep RawStmt.exprs)

/-- Expression nodes in the full traversal; identifier/type spelling is irrelevant. -/
abbrev nodes (s : RawStmt) : Nat := RawExpr.nodesList (s.flatMapDeep RawStmt.exprs)

/-- The structural coordinates used by the existing statement measures. -/
def Leaf (s : RawStmt) : Prop :=
  s.blocks = [] ∧ ElabLoopMeasure.stmtCount s = 0 ∧ CalleeKernel.stmtWeight s = 1

/-- Primitive and reference captures preserve exactly the original initializer. -/
theorem capture_exact (w : ExprWeights) (n : Name) (m : Name × Ty) (a : RawExpr) (y : String) :
    Leaf (capture n (m, a) y) ∧ potential w (capture n (m, a) y) = exprPotential w a ∧
      nodes (capture n (m, a) y) = a.nodes := by
  rcases m with ⟨m, t⟩
  cases t <;> simp [capture, Leaf, potential, nodes, RawStmt.blocks,
    ElabLoopMeasure.stmtCount, CalleeKernel.stmtWeight, RawStmt.flatMapDeep,
    RawStmt.exprs, exprPotentials, RawExpr.nodesList]

/-- Allocation contains no expression, regardless of the nominal struct name. -/
theorem allocation_exact (w : ExprWeights) (f x : String) :
    Leaf (.declMemory (.named f) x none) ∧
      potential w (.declMemory (.named f) x none) = 0 ∧
      nodes (.declMemory (.named f) x none) = 0 := by
  simp [Leaf, potential, nodes, RawStmt.blocks, ElabLoopMeasure.stmtCount,
    CalleeKernel.stmtWeight, RawStmt.flatMapDeep, RawStmt.exprs,
    exprPotentials, RawExpr.nodesList]

/-- A field write charges its two-node receiver as well as the actual RHS. -/
theorem assignment_exact (w : ExprWeights) (x m : String) (a : RawExpr) :
    Leaf (.assign (.field (.name x) m) a) ∧
      potential w (.assign (.field (.name x) m) a) =
        max (w.unary + w.atom) (exprPotential w a) ∧
      nodes (.assign (.field (.name x) m) a) = 2 + a.nodes := by
  simp [Leaf, potential, nodes, RawStmt.blocks, ElabLoopMeasure.stmtCount,
    CalleeKernel.stmtWeight, RawStmt.flatMapDeep, RawStmt.exprs,
    exprPotentials, exprPotential, RawExpr.nodesList, RawExpr.nodes]

/-- Membership in the original zip suffices for both capture bounds. -/
theorem capture_bounds (w : ExprWeights) (n : Name) (fields : List (Name × Ty))
    (args : List RawExpr) (m : Name × Ty) (a : RawExpr) (y : String)
    (h : (m, a) ∈ fields.zip args) :
    Leaf (capture n (m, a) y) ∧
      potential w (capture n (m, a) y) ≤ exprPotentials w args ∧
      nodes (capture n (m, a) y) ≤ RawExpr.nodesList args := by
  obtain ⟨hl, hp, hn⟩ := capture_exact w n m a y
  have ha := (List.of_mem_zip h).2
  refine ⟨hl, ?_, ?_⟩
  · rw [hp]; exact argument_le w ha
  · rw [hn]; exact RawExpr.nodes_lt_of_mem ha

/-- Every direct-route statement has its bound from original argument membership. -/
theorem writes_bounds (w : ExprWeights) (C : Contract) (f x : String)
    (args : List RawExpr) (s : RawStmt) (h : s ∈ writes C f args x) :
    Leaf s ∧ potential w s ≤ max (w.unary + w.atom) (exprPotentials w args) ∧
      nodes s ≤ 2 + RawExpr.nodesList args := by
  simp only [writes, List.mem_cons, List.mem_map] at h
  rcases h with rfl | ⟨⟨m, a⟩, hm, rfl⟩
  · obtain ⟨hl, hp, hn⟩ := allocation_exact w f x
    exact ⟨hl, by omega, by omega⟩
  · obtain ⟨hl, hp, hn⟩ := assignment_exact w x m.1 a
    have ha := (List.of_mem_zip hm).2
    have := argument_le w ha
    have := RawExpr.nodes_lt_of_mem ha
    dsimp only
    exact ⟨hl, by omega, by omega⟩

/-- Positional correspondence for the production zip; no distinct-field assumption. -/
theorem write_at (C : Contract) (f x : String) (values : List RawExpr)
    (i : Nat) (m : Name × Ty) (a : RawExpr)
    (hm : (C.structFields f)[i]? = some m) (ha : values[i]? = some a) :
    (writes C f values x)[i + 1]? = some (.assign (.field (.name x) m.1) a) := by
  simp only [writes, List.getElem?_cons_succ, List.getElem?_map]
  have hz : ((C.structFields f).zip values)[i]? = some (m, a) :=
    List.getElem?_zip_eq_some.mpr ⟨hm, ha⟩
  rw [hz]
  rfl

/-- Capturing a prefix appends one name in exactly the original order. This
models `fieldCapture`'s output without assuming its callback succeeds. -/
theorem captured_append (ys : List String) (y : String) :
    (ys ++ [y]).map RawExpr.name = ys.map RawExpr.name ++ [.name y] := by
  simp only [List.map_append, List.map_cons, List.map_nil]

/-- An arbitrary sequence of fresh capture names yields uniformly small writes. -/
theorem captured_writes_bounds (w : ExprWeights) (C : Contract) (f x : String)
    (ys : List String) (s : RawStmt) (h : s ∈ writes C f (ys.map RawExpr.name) x) :
    Leaf s ∧ potential w s ≤ w.unary + w.atom ∧ nodes s ≤ 3 := by
  simp only [writes, List.mem_cons, List.mem_map] at h
  rcases h with rfl | ⟨⟨m, a⟩, hm, rfl⟩
  · obtain ⟨hl, hp, hn⟩ := allocation_exact w f x
    exact ⟨hl, by omega, by omega⟩
  · obtain ⟨y, _, rfl⟩ := List.mem_map.mp (List.of_mem_zip hm).2
    obtain ⟨hl, hp, hn⟩ := assignment_exact w x m.1 (.name y)
    simp only [exprPotential, RawExpr.nodes] at hp hn
    dsimp only
    exact ⟨hl, by omega, by omega⟩

/-- The fresh-name route retains the source field position and original argument
membership. Names may be arbitrary: their freshness is irrelevant to the bound. -/
theorem captured_write_at (w : ExprWeights) (C : Contract) (n : Name) (f x : String)
    (args : List RawExpr) (ys : List String) (i : Nat) (m : Name × Ty) (a : RawExpr)
    (y : String) (hm : (C.structFields f)[i]? = some m)
    (ha : args[i]? = some a) (hy : ys[i]? = some y) :
    (m, a) ∈ (C.structFields f).zip args ∧
    (writes C f (ys.map RawExpr.name) x)[i + 1]? =
      some (.assign (.field (.name x) m.1) (.name y)) ∧
    potential w (capture n (m, a) y) ≤ exprPotentials w args := by
  have hz : (m, a) ∈ (C.structFields f).zip args :=
    List.mem_iff_getElem?.mpr ⟨i, List.getElem?_zip_eq_some.mpr ⟨hm, ha⟩⟩
  refine ⟨hz, write_at C f x _ i m (.name y) hm ?_, ?_⟩
  · simp only [List.getElem?_map, hy]; rfl
  · exact (capture_bounds w _ _ args m a y hz).2.1

/-- Every captured final write recovers its original field/argument pair at
one common index. Matching source lengths are production's pre-callback check;
no assumption about callback success or the number of captured names is needed. -/
theorem captured_write_origin (C : Contract) (f x : String) (args : List RawExpr)
    (ys : List String) (s : RawStmt) (hlen : (C.structFields f).length = args.length)
    (hs : s ∈ writes C f (ys.map RawExpr.name) x) :
    s = .declMemory (.named f) x none ∨
      ∃ (i : Nat) (m : Name × Ty) (a : RawExpr) (y : String), (C.structFields f)[i]? = some m ∧ args[i]? = some a ∧
        ys[i]? = some y ∧ (m, a) ∈ (C.structFields f).zip args ∧
        s = .assign (.field (.name x) m.1) (.name y) := by
  simp only [writes, List.mem_cons, List.mem_map] at hs
  rcases hs with hs | ⟨⟨m, v⟩, hz, rfl⟩
  · exact .inl hs
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hz
    obtain ⟨hm, hv⟩ := List.getElem?_zip_eq_some.mp hi
    rw [List.getElem?_map] at hv
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hv
    obtain ⟨hb, _⟩ := List.getElem?_eq_some_iff.mp hm
    have hab : i < args.length := by omega
    have ha := List.getElem?_eq_getElem hab
    exact .inr ⟨i, m, args[i], y, hm, ha, hy,
      List.mem_iff_getElem?.mpr ⟨i, List.getElem?_zip_eq_some.mpr ⟨hm, ha⟩⟩, rfl⟩

/-- Captured writes also satisfy the original-argument structural bound. The
source membership supplies a positive argument node count, even for zero weights. -/
theorem captured_original_bounds (w : ExprWeights) (C : Contract) (f x : String)
    (args : List RawExpr) (ys : List String) (s : RawStmt)
    (hlen : (C.structFields f).length = args.length)
    (hs : s ∈ writes C f (ys.map RawExpr.name) x) :
    Leaf s ∧ potential w s ≤ w.unary + w.atom ∧
      nodes s ≤ 2 + RawExpr.nodesList args := by
  obtain ⟨hl, hp, hn⟩ := captured_writes_bounds w C f x ys s hs
  refine ⟨hl, hp, ?_⟩
  rcases captured_write_origin C f x args ys s hlen hs with rfl | ⟨i, m, a, y, _, _, _, hm, _⟩
  · have := (allocation_exact w f x).2.2; omega
  · have := RawExpr.nodes_lt_of_mem (List.of_mem_zip hm).2
    have := RawExpr.nodes_pos a
    omega

/-- Capture reserve: the structural leaf cost is one, so `1 < call f`
pays for it in addition to the original argument's potential. -/
theorem capture_budget (w : ExprWeights) (n : Name) (f y : String)
    (fields : List (Name × Ty)) (args : List RawExpr) (m : Name × Ty) (a : RawExpr)
    (h : (m, a) ∈ fields.zip args) (reserve : 1 < w.call f) :
    CalleeKernel.stmtWeight (capture n (m, a) y) + potential w (capture n (m, a) y) <
      exprPotential w (.call f args) := by
  obtain ⟨⟨_, _, hs⟩, hp, _⟩ := capture_bounds w n fields args m a y h
  simp only [exprPotential]
  omega

/-- Allocation reserve: `1 < call f`, with no argument or nonemptiness premise. -/
theorem allocation_budget (w : ExprWeights) (f x : String) (args : List RawExpr)
    (reserve : 1 < w.call f) :
    CalleeKernel.stmtWeight (.declMemory (.named f) x none) +
      potential w (.declMemory (.named f) x none) < exprPotential w (.call f args) := by
  obtain ⟨⟨_, _, hs⟩, hp, _⟩ := allocation_exact w f x
  simp only [exprPotential]
  omega

/-- Direct-route reserve: `1 + unary + atom < call f` pays for the receiver
and structural leaf. This uniform sufficient inequality is not a rank premise. -/
theorem writes_budget (w : ExprWeights) (C : Contract) (f x : String)
    (args : List RawExpr) (s : RawStmt) (h : s ∈ writes C f args x)
    (reserve : 1 + w.unary + w.atom < w.call f) :
    CalleeKernel.stmtWeight s + potential w s < exprPotential w (.call f args) := by
  obtain ⟨⟨_, _, hs⟩, hp, _⟩ := writes_bounds w C f x args s h
  simp only [exprPotential]
  omega

/-- Captured-route reserve is explicit and uniform in the original arguments,
including arbitrary fresh spellings and either member kind. -/
theorem captured_writes_budget (w : ExprWeights) (C : Contract) (f x : String)
    (args : List RawExpr) (ys : List String) (s : RawStmt)
    (h : s ∈ writes C f (ys.map RawExpr.name) x)
    (reserve : 1 + w.unary + w.atom < w.call f) :
    CalleeKernel.stmtWeight s + potential w s < exprPotential w (.call f args) := by
  obtain ⟨⟨_, _, hs⟩, hp, _⟩ := captured_writes_bounds w C f x ys s h
  simp only [exprPotential]
  omega

end Solidity.ElabV3.StructLiterals

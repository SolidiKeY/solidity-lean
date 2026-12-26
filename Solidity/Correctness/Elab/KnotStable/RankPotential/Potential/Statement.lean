import Solidity.Correctness.Elab.KnotStable.StmtDecreases
import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential.Builtin
import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential.Unchecked

/-! `potential` at statements: the fields `block`, `branch`, `unchecked` and `checked` of
`StmtBounds` (`potential_scopeBounds`), and its field `own` where the preprocessing does not raise the
potential of an expression (`potential_ownBounds`). Where it does, as at an index into a `bytesN`,
production makes the request and `potential` fails its decrease.

`own` in full cannot stand beside `MemberBounds` at `Within`, for any potential (`own_conflict`). -/
namespace Solidity.ElabKnotLaws.RankPotential
open Semantics ElabV2 ElabAgree StmtDecreases

variable {C : Contract} {sc : ElabScope} {p : Call → ElabScope → Nat}

/-- The fields of `StmtBounds` on nested scopes, except a loop's `body`. -/
structure ScopeBounds (p : Call → ElabScope → Nat) : Prop where
  block : ∀ ss sc, ∀ t ∈ ss, p (.stmt t) {sc with top := false} < p (.stmt (.block ss)) sc
  branch : ∀ c t e sc, ∀ s, s ∈ t ∨ s ∈ e →
    p (.stmt s) {sc with top := false} < p (.stmt (.ite c t e)) sc
  unchecked : ∀ ss body sc, uncheckStmts ss = .ok body → ∀ t ∈ body,
    p (.stmt t) {sc with unchecked := true, top := false} < p (.stmt (.unchecked ss)) sc
  checked : ∀ o ss sc, sc.overflow = none ∨ sc.overflow = some o → ∀ t ∈ ss,
    p (.stmt t) {sc with overflow := some o, top := false} < p (.stmt (.checked o ss)) sc

/-- The field `own` of `StmtBounds`, asked only of an expression that the preprocessing left no
costlier than one the statement was written with. Production needs more: at `if (x[i] == b) …`, with
`x` a `bytes32`, it hoists the costlier `uint8(#bytesIndex(x, i, 32))`, which this leaves out. -/
def OwnBounds [FreshNames] (C : Contract) (p : Call → ElabScope → Nat) : Prop :=
  ∀ s s' Γ sc, ownHoisted s = true → Prepared C sc Γ s s' → ∀ e ∈ s'.exprs,
    (∃ e₀ ∈ s.exprs, p (.hoist e) sc ≤ p (.hoist e₀) sc) → quiet e = true →
    ∀ r ∈ requests C e, p (.hoist r) sc < p (.stmt s) sc

/-- `ScopeBounds` and `OwnBounds` ask no more than `StmtBounds`. -/
theorem scopeBounds_of [FreshNames] (b : StmtBounds C p) : ScopeBounds p ∧ OwnBounds C p :=
  ⟨⟨b.block, b.branch, b.unchecked, b.checked⟩,
    fun s s' Γ sc h prep e he _ => b.own s s' Γ sc h prep e he⟩

private theorem enter {sc' : ElabScope} {s t : RawStmt} (same : sc'.funs = sc.funs)
    (low : stmtCost C sc t < stmtCost C sc s) : potential C (.stmt t) sc' < potential C (.stmt s) sc :=
  Nat.lt_of_le_of_lt (Nat.le_of_eq (stmtCost_scope sc sc' same t)) low

/-- **The Stmt arm at `{ … }`, branches, `unchecked { … }` and `ignoringOverflow { … }`.** -/
theorem potential_scopeBounds (C : Contract) : ScopeBounds (potential C) where
  block ss _ _ ht := enter rfl (stmtCost_child (s := .block ss) List.mem_cons_self ht)
  branch c t e _ _ hs := enter rfl <|
    hs.elim (stmtCost_child (s := .ite c t e) (b := t) (by simp [RawStmt.blocks]))
      (stmtCost_child (s := .ite c t e) (b := e) (by simp [RawStmt.blocks]))
  unchecked _ _ _ lowered _ ht := enter rfl (stmtCost_uncheck lowered ht)
  checked o ss _ _ _ ht := enter rfl (stmtCost_child (s := .checked o ss) List.mem_cons_self ht)

private theorem requests_weight (e : RawExpr) :
    ∀ r ∈ requests C e, weight C r ≤ weight C e := by
  fun_induction requests C e <;> intro r hr
  case case1 => cases List.mem_singleton.mp hr; exact Nat.le_refl _
  case case2 f ns args =>
    cases List.mem_singleton.mp hr
    refine Nat.le_of_lt (named_weight (fun a ha => ?_) (memberCount_named C f ns args))
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp ha
    cases h : lookupBy g (ns.zip args) with
    | none => exact .inr rfl
    | some a => exact .inl (List.of_mem_zip (lookupBy_eq_some_mem h)).2
  all_goals first
    | cases hr
    | (rename_i ih; have := ih r hr; simp only [weight]; omega)
    | (simp only [List.mem_append] at hr
       simp only [weight]
       rcases hr with hr | hr <;> rename_i ih₂ ih₁ <;>
         first | (have := ih₁ r hr; omega) | (have := ih₂ r hr; omega))
    | (simp only [List.mem_append] at hr
       simp only [weight]
       rename_i ih₁ ih₂ ih₃
       rcases hr with hr | hr | hr <;>
         first | (have := ih₁ r hr; omega) | (have := ih₂ r hr; omega) | (have := ih₃ r hr; omega))

/-- What hoisting an expression hands to the knot costs no more than the expression. -/
theorem requests_cost {e r : RawExpr} (h : r ∈ requests C e) : hoistCost C r ≤ hoistCost C e := by
  by_cases called : ∃ f args, e = .call f args
  · obtain ⟨f, args, rfl⟩ := called
    cases List.mem_singleton.mp h
    exact Nat.le_refl _
  · rw [hoistCost_eq fun f args h => called ⟨f, args, h⟩]
    exact Nat.le_trans (hoistCost_le r) (requests_weight e r h)

/-- A statement costs more than hoisting its own expression, unless that is, in an assignment
or a call statement, a call of a declared function or of the name of byte literals. -/
theorem hoist_descent {s : RawStmt} {e : RawExpr} (h : e ∈ ElabV3.statementCallExprs s)
    (whole : direct s = true → charge C sc true e = hoistCost C e) :
    potential C (.hoist e) sc < potential C (.stmt s) sc := by
  refine Nat.lt_of_le_of_lt (Nat.le_of_eq ?_) (charge_lt_stmtCost h)
  cases d : direct s with
  | true => exact (whole d).symm
  | false => simp only [charge]; rfl

/-- **The Stmt arm's own hoists**, where the preprocessing raises no potential. -/
theorem potential_ownBounds [FreshNames] (C : Contract) : OwnBounds C (potential C) := by
  intro s s' Γ sc one prep e _ ⟨e₀, h₀, low⟩ _ r hr
  have plain : direct s = false := by cases s <;> first | rfl | cases one
  refine Nat.lt_of_le_of_lt (Nat.le_trans (requests_cost hr) low) (hoist_descent ?_ ?_)
  · cases s <;> first | exact h₀ | cases one
  · rw [plain]; nofun

section Conflict

/-- `x` is a `bytes32`, `b` a `bytes1`, `y` a `uint`, `u` and `v` are `uint8`s. -/
def byteCtx : ECtx :=
  [("x", .val .uint 256 [("#bytes", 32)]), ("b", .val .uint 8 [("#bytes", 1)]),
   ("y", .val .uint 256 []), ("u", .val .uint 8 []), ("v", .val .uint 8 [])]

/-- `x[i] == b`, as written and after the passes. -/
def byteTest (i : RawExpr) : RawExpr := .binop .eqB (.index (.name "x") i) (.name "b")
def byteAt (i : RawExpr) : RawExpr := .call "uint8" [.call bytesIndexName [.name "x", i, .num 32]]
private def lowered (i : RawExpr) : RawExpr := .binop .eqB (byteAt i) (.name "b")

/-- `x[x[y] == b ? y : y] == b`, and the conditional expression `bytesPure` leaves in it. -/
private def written : RawExpr := byteTest (.ternary (byteTest (.name "y")) (.name "y") (.name "y"))
private def inner : RawExpr := .ternary (lowered (.name "y")) (.name "y") (.name "y")

variable [FreshNames]

private theorem bytes_test {i j : RawExpr} (h : bytesPure C byteCtx i = pure j)
    (plain : i.hasIncDec = false) (sym : bytesAt 32 (.name "x") j = pure (byteAt j)) :
    bytesPure C byteCtx (byteTest i) = pure (lowered j) := by
  have x : bytesOf? C byteCtx (.name "x") = some 32 := by
    rw [bytesOf?_name]; simp [localBytes?, byteCtx, lookupBy, LocalTy.shape]
  have b : bytesOf? C byteCtx (.name "b") = some 1 := by
    rw [bytesOf?_name]; simp [localBytes?, byteCtx, lookupBy, LocalTy.shape]
  have at_x : bytesOf? C byteCtx (.index (.name "x") i) = some 1 := by
    rw [bytesOf?_index]; simp only [x]; rfl
  have name := (bytesPure_other C byteCtx).2.1
  have one : bytesPure C byteCtx (.index (.name "x") i) = pure (byteAt j) := by
    rw [bytesPure_index]
    simp only [name, x, h, plain, sym, pure_bind]
    rfl
  rw [byteTest, bytesPure_binop]
  simp only [one, name, at_x, b, joinBytes, toBytesAt?, toBytesAt, pure_bind]
  rfl

/-- A comparison is a `bool`, so the pass leaves its node alone. -/
theorem narrowWrapNode_eqB (unc : Bool) (a b : RawExpr) :
    narrowWrapNode C unc byteCtx (.binop .eqB a b) = pure (.binop .eqB a b) := by
  simp [narrowWrapNode, show intTyOf C byteCtx (.binop .eqB a b) = some (.bool, 256) from rfl]

/-- The passes at `if (x[i] == b) …`, from what they make of `i`. -/
theorem byteTest_prepared {i j k : RawExpr} (t e : List RawStmt)
    (order : (byteTest i).orderNamed sc.funs = pure (byteTest i))
    (fn : fnPure C byteCtx i = pure i) (bytes : bytesPure C byteCtx i = pure j)
    (plain : i.hasIncDec = false) (sym : bytesAt 32 (.name "x") j = pure (byteAt j))
    (narrow : narrowPure C sc.unchecked byteCtx j = pure k) :
    Prepared C sc byteCtx (.ite (byteTest i) t e) (.ite (.binop .eqB (byteAt k) (.name "b")) t e) := by
  refine ⟨.ite (byteTest i) t e, .ite (byteTest i) t e, .ite (lowered j) t e, ?_, ?_, ?_, ?_⟩
  · simp only [RawStmt.mapExprsM, order, pure_bind]; rfl
  · simp only [RawStmt.mapExprsM, byteTest, fnPure_binop, fnPure_index, fn,
      (fnPure_other C byteCtx).2.1, pure_bind]; rfl
  · simp only [bytesStmt, RawStmt.mapExprsM, bytes_test bytes plain sym, pure_bind]; rfl
  · simp only [RawStmt.mapExprsM, lowered, byteAt, narrowPure_call, narrowPure_binop,
      narrowWrapNode_eqB, narrow,
      List.mapM_cons, List.mapM_nil, (narrowPure_other C sc.unchecked byteCtx).1,
      (narrowPure_other C sc.unchecked byteCtx).2.1, pure_bind]; rfl

private theorem written_prepared (t e : List RawStmt) :
    Prepared C sc byteCtx (.ite written t e) (.ite (lowered inner) t e) := by
  refine byteTest_prepared (j := inner) t e rfl ?_ ?_ (by
    simp only [RawExpr.hasIncDec, RawExpr.any, byteTest]; rfl) rfl ?_
  · simp only [byteTest, fnPure_binop, fnPure_index, fnPure_ternary,
      (fnPure_other C byteCtx).2.1, pure_bind]
  · rw [bytesPure_ternary, bytes_test ((bytesPure_other C byteCtx).2.1 "y")
      (by simp only [RawExpr.hasIncDec, RawExpr.any]; rfl) rfl]
    simp only [(bytesPure_other C byteCtx).2.1, pure_bind]; rfl
  · simp only [lowered, byteAt, inner, narrowPure_call, narrowPure_binop, narrowWrapNode_eqB, narrowPure_ternary,
      List.mapM_cons, List.mapM_nil, (narrowPure_other C sc.unchecked byteCtx).1,
      (narrowPure_other C sc.unchecked byteCtx).2.1, pure_bind]

/-- **`own` cannot stand beside `MemberBounds` at `Within`**, whatever the potential. The passes
turn `x[i]` on a `bytesN` into `uint8(#bytesIndex(x, i, N))`, which weighs seven units more. The
hoist arm of `inner = (c ? y : y)` generates `if (c') …`, bounded for every `c'` that weighs no more
than `c`. For `c'` the statement's `written` condition, `own` puts `if (c') …` above the hoist of
the prepared condition, which contains `inner`: a cycle.

`written` is an ordinary condition. That hoisting `c` returns it is not a run of production: only
`Within` admits it. A relation bounding the weight after the passes would exclude it. -/
theorem own_conflict (m : MemberBounds C (Within C) p) : ¬ StmtBounds C p := by
  intro b
  let sc : ElabScope := { funs := [] }
  let body : List RawStmt := [.assign (.name "y") (.name "y")]
  have own : p (.hoist (byteAt inner)) sc < p (.stmt (.ite written body body)) sc :=
    b.own _ _ byteCtx sc rfl (written_prepared body body) _ List.mem_cons_self rfl _ List.mem_cons_self
  have statement : p (.stmt (.ite written body body)) sc < p (.hoist inner) sc :=
    m.statement _ _ _ (.conditional (c := lowered (.name "y")) (by
      have h : weight C (byteAt (.name "y")) = unit C * 1 + 0 + (unit C * 6 + 0 + 1) := rfl
      have := sixteen_le_unit (C := C)
      show weight C written ≤ _
      simp only [h, lowered, written, byteTest, weight, binary, BinOp.shortCircuits, Bool.false_eq_true, if_false]
      omega) (.copy "y") List.mem_cons_self)
  have down {f : String} {args : List RawExpr} {a : RawExpr} (h : a ∈ args) :
      p (.hoist a) sc < p (.hoist (.call f args)) sc :=
    m.request _ _ _ (.operand h) fun _ _ _ e => by cases e
  have : p (.hoist inner) sc < p (.hoist (byteAt inner)) sc :=
    Nat.lt_trans (down (f := bytesIndexName) (args := [.name "x", inner, .num 32]) (by simp))
      (down (f := "uint8") List.mem_cons_self)
  omega

end Conflict
end Solidity.ElabKnotLaws.RankPotential

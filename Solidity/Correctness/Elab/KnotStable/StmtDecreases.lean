import Solidity.Correctness.Elab.KnotStable.StmtDecreases.BoundsV2

/-! Decreases of the Stmt arm from inequalities on the potential. `StmtBounds C p`
speaks of `p`, raw syntax, scopes, the outcomes of pure passes (at any typing
context) and of loop lowering (from any fresh names); each theorem below
supplies a certificate that follows production and concludes
`StmtSelectedDecreasesAt`. The proofs are in `BoundsV2`, for a potential in any well-founded
order; the theorems here are their instances at `Nat`.

This neither defines `rankV3` nor proves `Solidity.Goals.elabKernelTotal`, and
`StmtSelectedDecreases` itself is not concluded: only the entries named by the
theorems are. Here an own expression must be `quiet` after the passes. The modules below
`StmtDecreases` drop that condition for a potential that also bounds what hoisting an
expression requests, mostly at outputs `Within` a chosen relation: `AnyHoist`, `Assign`, `RefDecl`,
`WrapAssign` and `PushWrap` (declarations and assignments), `CallStmt`, `Evaluated`, `PushPop`
and `ValueCall` (call statements), `CustomError`, `Encode` and `RequireError`, `TupleAssign`,
`Decode` and `Slice`. `Encode` bounds the statements that encode an error's reference
arguments under every callback a chosen predicate admits; whether a potential that descends
into the encoder's loops satisfies this is not shown.

Every statement form has a theorem here or in these modules, but `try`, which is treated in
`TryDecreases`; `openFamilies` (`Families`) collects those that `StmtBounds` leaves open. The callees of call statements are exhausted by `callee_cases`. The theorems of
`BoundsV2` take a potential in any well-founded order, the `any*` theorems only one in `Nat`. -/
namespace Solidity.ElabAgree.StmtDecreases
open Semantics ElabV2 StmtTraceExistence StmtArmConditional

/-- Inequalities on the potential, at the readers production uses. -/
structure StmtBounds [FreshNames] (C : Contract) (p : Call → ElabScope → Nat) : Prop where
  /-- A block's statements, at its body reader. -/
  block : ∀ ss sc, ∀ t ∈ ss, p (.stmt t) {sc with top := false} < p (.stmt (.block ss)) sc
  /-- A conditional's branch statements, at their body reader. -/
  branch : ∀ c t e sc, ∀ s, s ∈ t ∨ s ∈ e →
    p (.stmt s) {sc with top := false} < p (.stmt (.ite c t e)) sc
  /-- A lowered loop's body statements, at their body reader. -/
  body : ∀ a c ss sc, ∀ t ∈ ss, p (.stmt t) {sc with top := false} < p (.stmt (.loop a c ss)) sc
  /-- A lowered loop's condition and clauses, after the pure preprocessing, when
  `quiet`, hand only smaller calls to the knot, at the same reader. -/
  clause : ∀ a a' c c' ss Γ sc, Prepared C sc Γ (.loop a c ss) (.loop a' c' ss) →
    ∀ e ∈ loopHoists a' c', quiet e = true → ∀ r ∈ requests C e,
      p (.hoist r) sc < p (.stmt (.loop a c ss)) sc
  /-- Unchecked bodies are entered after their pure lowering. -/
  unchecked : ∀ ss body sc, uncheckStmts ss = .ok body → ∀ t ∈ body,
    p (.stmt t) {sc with unchecked := true, top := false} < p (.stmt (.unchecked ss)) sc
  /-- Checked bodies are entered with their mode recorded, unless the nesting is refused. -/
  checked : ∀ o ss sc, sc.overflow = none ∨ sc.overflow = some o → ∀ t ∈ ss,
    p (.stmt t) {sc with overflow := some o, top := false} < p (.stmt (.checked o ss)) sc
  /-- An own expression of an `ownHoisted` statement, after the pure preprocessing,
  when `quiet`, hands only smaller calls to the knot, at the same reader. -/
  own : ∀ s s' Γ sc, ownHoisted s = true → Prepared C sc Γ s s' →
    ∀ e ∈ s'.exprs, quiet e = true → ∀ r ∈ requests C e, p (.hoist r) sc < p (.stmt s) sc
  /-- The revert `require(c, "m");` generates, at its branch reader. -/
  message : ∀ c m sc, p (.stmt (.revertMsg m)) {sc with top := false} < p (.stmt (.requireMsg c m)) sc
  /-- The revert `require(c, s);` generates from a literal prepared reason, at its branch reader. -/
  reason : ∀ c c' m m' Γ sc, Prepared C sc Γ (.requireReason c m) (.requireReason c' m') →
    m'.bytesLit?.isSome = true → p (.stmt (.revertReason m')) {sc with top := false} < p (.stmt (.requireReason c m)) sc
  /-- What a source loop is lowered to, after its passes, is below it at the same reader. -/
  loop : ∀ s s' Γ sc ss, sourceLoop s = true → LoopPrepared C sc Γ s s' → Lowers sc s' ss →
    ∀ t ∈ ss, p (.stmt t) sc < p (.stmt s) sc

variable {C : Contract} {p : Call → ElabScope → Nat} [FreshNames]

/-- `StmtBounds` is `StmtBoundsV2` on natural numbers. -/
theorem stmtBoundsV2_iff : StmtBoundsV2 C p ↔ StmtBounds C p :=
  ⟨fun ⟨a, b, c, d, e, f, g, h, i, j⟩ => ⟨a, b, c, d, e, f, g, h, i, j⟩,
    fun ⟨a, b, c, d, e, f, g, h, i, j⟩ => ⟨a, b, c, d, e, f, g, h, i, j⟩⟩

omit [FreshNames] in
/-- `under_branch` on natural numbers. -/
theorem under_branch {s t : RawStmt} {sc sc' : ElabScope} {st memo}
    (top : sc'.top = false) (recs : sc'.recs = sc.recs) (funs : sc'.funs = sc.funs)
    (h : p (.stmt t) sc' < p (.stmt s) sc) : Under C p s sc ⟨.stmt t, sc', st, memo⟩ :=
  V2.under_branch top recs funs h

theorem block (b : StmtBounds C p) (ss : List RawStmt) (sc st memo) :
    StmtSelectedDecreasesAt C p (.block ss) sc st memo :=
  V2.block (stmtBoundsV2_iff.mpr b) ss sc st memo

/-- `unchecked { ss }`: a refused lowering reaches nothing. -/
theorem unchecked (b : StmtBounds C p) (ss : List RawStmt) (sc st memo) :
    StmtSelectedDecreasesAt C p (.unchecked ss) sc st memo :=
  V2.unchecked (stmtBoundsV2_iff.mpr b) ss sc st memo

/-- `checked { ss }`: the reader's own mode, the entered mode, or a refused nesting. -/
theorem checked (b : StmtBounds C p) (o : OFMode) (ss : List RawStmt) (sc st memo) :
    StmtSelectedDecreasesAt C p (.checked o ss) sc st memo :=
  V2.checked (stmtBoundsV2_iff.mpr b) o ss sc st memo

/-- Requests of a prepared own expression, at the entry's reader. -/
theorem own_under (b : StmtBounds C p) {s s' : RawStmt} {sc : ElabScope} {Γ : ECtx}
    (one : ownHoisted s = true) (prep : Prepared C sc Γ s s')
    {e r : RawExpr} (he : e ∈ s'.exprs) (hq : quiet e = true)
    (hr : r ∈ requests C e) (st memo) :
    Under C p s sc ⟨.hoist r, sc, st, memo⟩ :=
  V2.own_under (stmtBoundsV2_iff.mpr b) one prep he hq hr st memo

/-- The premise of a statement `w e` of one own expression. -/
theorem own_single (b : StmtBounds C p) (w : RawExpr → RawStmt) {e : RawExpr} {sc : ElabScope} {Γ : ECtx}
    (one : ownHoisted (w e) = true) (mem : ∀ e, e ∈ (w e).exprs)
    (calm : ∀ e', Prepared C sc Γ (w e) (w e') → quiet e' = true) (e') (prep : Prepared C sc Γ (w e) (w e')) :
    quiet e' = true ∧ ∀ r ∈ requests C e', ∀ st memo, Under C p (w e) sc ⟨.hoist r, sc, st, memo⟩ :=
  V2.own_single (stmtBoundsV2_iff.mpr b) w one mem calm e' prep

/-- `if (c) t else e` whose prepared condition is `quiet`. The branches are
unrestricted; a condition that generates statements is not covered. -/
theorem conditional (b : StmtBounds C p) (c : RawExpr) (t e : List RawStmt) (sc st memo)
    (calm : ∀ c', Prepared C sc st.1 (.ite c t e) (.ite c' t e) → quiet c' = true) :
    StmtSelectedDecreasesAt C p (.ite c t e) sc st memo :=
  V2.conditional (stmtBoundsV2_iff.mpr b) c t e sc st memo calm

/-- `require(c);` whose prepared condition is `quiet`. -/
theorem require (b : StmtBounds C p) (c : RawExpr) (sc st memo)
    (calm : ∀ c', Prepared C sc st.1 (.require c) (.require c') → quiet c' = true) :
    StmtSelectedDecreasesAt C p (.require c) sc st memo :=
  V2.require (stmtBoundsV2_iff.mpr b) c sc st memo calm

/-- `assert(c);` whose prepared condition is `quiet`. -/
theorem assert (b : StmtBounds C p) (c : RawExpr) (sc st memo)
    (calm : ∀ c', Prepared C sc st.1 (.assert c) (.assert c') → quiet c' = true) :
    StmtSelectedDecreasesAt C p (.assert c) sc st memo :=
  V2.assert (stmtBoundsV2_iff.mpr b) c sc st memo calm

/-- `T x;` needs no inequality. -/
theorem decl (T : RawTy) (x : String) (sc st memo) :
    StmtSelectedDecreasesAt C p (.decl T x none) sc st memo :=
  V2.decl T x sc st memo

/-- `T storage x;` needs no inequality. -/
theorem declStorage (T : RawTy) (x : String) (sc st memo) :
    StmtSelectedDecreasesAt C p (.declStorage T x none) sc st memo :=
  V2.declStorage T x sc st memo

/-- `e++;` and `e--;` whose prepared place is `quiet`. -/
theorem incDec (b : StmtBounds C p) (op : IncDec) (e : RawExpr) (sc st memo)
    (calm : ∀ e', Prepared C sc st.1 (.incDec op e) (.incDec op e') → quiet e' = true) :
    StmtSelectedDecreasesAt C p (.incDec op e) sc st memo :=
  V2.incDec (stmtBoundsV2_iff.mpr b) op e sc st memo calm

/-- `T x = e.push();` whose prepared array is `quiet`. -/
theorem declPush (b : StmtBounds C p) (T : RawTy) (x : String) (e : RawExpr) (sc st memo)
    (calm : ∀ e', Prepared C sc st.1 (.declPush T x e) (.declPush T x e') → quiet e' = true) :
    StmtSelectedDecreasesAt C p (.declPush T x e) sc st memo :=
  V2.declPush (stmtBoundsV2_iff.mpr b) T x e sc st memo calm

/-- `T storage x = e.push();` whose prepared array is `quiet`. -/
theorem declStoragePush (b : StmtBounds C p) (T : RawTy) (x : String) (e : RawExpr) (sc st memo)
    (calm : ∀ e', Prepared C sc st.1 (.declStoragePush T x e) (.declStoragePush T x e') → quiet e' = true) :
    StmtSelectedDecreasesAt C p (.declStoragePush T x e) sc st memo :=
  V2.declStoragePush (stmtBoundsV2_iff.mpr b) T x e sc st memo calm

/-- `l op= r;` for `+= -= *= /= %=`, whose prepared operands are `quiet`. The
other operators elaborate a generated assignment and are not covered. -/
theorem opAssign (b : StmtBounds C p) (op : BinOp) (l r : RawExpr) (sc st memo)
    (compound : op.hasCompoundAssign = true)
    (calm : ∀ l' r', Prepared C sc st.1 (.opAssign op l r) (.opAssign op l' r') →
      quiet l' = true ∧ quiet r' = true) :
    StmtSelectedDecreasesAt C p (.opAssign op l r) sc st memo :=
  V2.opAssign (stmtBoundsV2_iff.mpr b) op l r sc st memo compound calm

/-- `while`, `do … while` and `for`, with no condition on their parts. -/
theorem loop (b : StmtBounds C p) (s : RawStmt) (sc st memo) (source : sourceLoop s = true) :
    StmtSelectedDecreasesAt C p s sc st memo :=
  V2.loop (stmtBoundsV2_iff.mpr b) s sc st memo source

/-- A lowered loop with any invariants, variant and quantified clauses, whose
prepared condition and clauses (`loopHoists`) are `quiet`. -/
theorem loweredLoop (b : StmtBounds C p) (a : RawLoopSpec) (c : RawExpr) (ss : List RawStmt) (sc st memo)
    (calm : ∀ a' c', Prepared C sc st.1 (.loop a c ss) (.loop a' c' ss) →
      ∀ e ∈ loopHoists a' c', quiet e = true) :
    StmtSelectedDecreasesAt C p (.loop a c ss) sc st memo :=
  V2.loweredLoop (stmtBoundsV2_iff.mpr b) a c ss sc st memo calm

/-- Statements without an expression or a block need no inequality. -/
theorem inertStmt (s : RawStmt) (h : inert s = true) (sc st memo) :
    StmtSelectedDecreasesAt C p s sc st memo :=
  V2.inertStmt s h sc st memo

/-- `delete e;` whose prepared place is `quiet`. -/
theorem delete (b : StmtBounds C p) (e : RawExpr) (sc st memo)
    (calm : ∀ e', Prepared C sc st.1 (.delete e) (.delete e') → quiet e' = true) :
    StmtSelectedDecreasesAt C p (.delete e) sc st memo :=
  V2.delete (stmtBoundsV2_iff.mpr b) e sc st memo calm

/-- `x = e++;` and `x = e--;` whose prepared place is `quiet`. -/
theorem assignIncDec (b : StmtBounds C p) (x : RawExpr) (op : IncDec) (e : RawExpr) (sc st memo)
    (calm : ∀ x' e', Prepared C sc st.1 (.assignIncDec x op e) (.assignIncDec x' op e') → quiet e' = true) :
    StmtSelectedDecreasesAt C p (.assignIncDec x op e) sc st memo :=
  V2.assignIncDec (stmtBoundsV2_iff.mpr b) x op e sc st memo calm

/-- `l = e.push();` whose prepared target and array are `quiet`. -/
theorem assignPush (b : StmtBounds C p) (l e : RawExpr) (sc st memo)
    (calm : ∀ l' e', Prepared C sc st.1 (.assignPush l e) (.assignPush l' e') →
      ∀ a, a = l' ∨ a = e' → quiet a = true) :
    StmtSelectedDecreasesAt C p (.assignPush l e) sc st memo :=
  V2.assignPush (stmtBoundsV2_iff.mpr b) l e sc st memo calm

/-- `e.push()++;` and `e.push()--;` outside `unchecked`, whose prepared array is `quiet`. -/
theorem pushIncDec (b : StmtBounds C p) (op : IncDec) (e : RawExpr) (sc st memo)
    (checked : sc.unchecked = false)
    (calm : ∀ e', Prepared C sc st.1 (.pushIncDec op e) (.pushIncDec op e') → quiet e' = true) :
    StmtSelectedDecreasesAt C p (.pushIncDec op e) sc st memo :=
  V2.pushIncDec (stmtBoundsV2_iff.mpr b) op e sc st memo checked calm

/-- `e.push() op= r;` outside `unchecked`, whose prepared array and value are `quiet`. -/
theorem pushOpAssign (b : StmtBounds C p) (op : BinOp) (e r : RawExpr) (sc st memo)
    (checked : sc.unchecked = false)
    (calm : ∀ e' r', Prepared C sc st.1 (.pushOpAssign op e r) (.pushOpAssign op e' r') →
      ∀ a, a = e' ∨ a = r' → quiet a = true) :
    StmtSelectedDecreasesAt C p (.pushOpAssign op e r) sc st memo :=
  V2.pushOpAssign (stmtBoundsV2_iff.mpr b) op e r sc st memo checked calm

/-- `T memory x;` asks nothing of the potential. -/
theorem declMemory (T : RawTy) (x : String) (sc st memo) :
    StmtSelectedDecreasesAt C p (.declMemory T x none) sc st memo :=
  V2.declMemory T x sc st memo

/-- `return e;` reaches production only outside a function's body, where it is refused. -/
theorem returned (e : RawExpr) (sc st memo) : StmtSelectedDecreasesAt C p (.ret (some e)) sc st memo :=
  V2.returned e sc st memo

/-- Operands evaluated and dropped, `quiet` once prepared. -/
theorem discarded (b : StmtBounds C p) (args : List RawExpr) (sc st memo)
    (calm : ∀ args', Prepared C sc st.1 (.eval args) (.eval args') → ∀ a ∈ args', quiet a = true) :
    StmtSelectedDecreasesAt C p (.eval args) sc st memo :=
  V2.discarded (stmtBoundsV2_iff.mpr b) args sc st memo calm

/-- `x = r.send(a);`, whose prepared receiver and amount are `quiet`. A value call
that forwards all the gas may run `receive` and is not covered. -/
theorem send (b : StmtBounds C p) (T : Option RawTy) (x r a : RawExpr) (sc st memo)
    (calm : ∀ x' r' a', Prepared C sc st.1 (.send T x r a false) (.send T x' r' a' false) →
      quiet r' = true ∧ quiet a' = true) :
    StmtSelectedDecreasesAt C p (.send T x r a false) sc st memo :=
  V2.send (stmtBoundsV2_iff.mpr b) T x r a sc st memo calm

/-- `require(c, "m");` whose prepared condition is `quiet`. -/
theorem requireMsg (b : StmtBounds C p) (c : RawExpr) (m : String) (sc st memo)
    (calm : ∀ c', Prepared C sc st.1 (.requireMsg c m) (.requireMsg c' m) → quiet c' = true) :
    StmtSelectedDecreasesAt C p (.requireMsg c m) sc st memo :=
  V2.requireMsg (stmtBoundsV2_iff.mpr b) c m sc st memo calm

/-- `revert(s);` whose prepared reason is a literal. A computed reason may
be bound to a memory local after its hoist (`anyData`). -/
theorem revertReason (m : RawExpr) (sc st memo)
    (literal : ∀ m', Prepared C sc st.1 (.revertReason m) (.revertReason m') → m'.bytesLit?.isSome = true) :
    StmtSelectedDecreasesAt C p (.revertReason m) sc st memo :=
  V2.revertReason m sc st memo literal

/-- `require(c, s);` whose prepared reason is a literal and condition `quiet`. -/
theorem requireReason (b : StmtBounds C p) (c m : RawExpr) (sc st memo)
    (calm : ∀ c' m', Prepared C sc st.1 (.requireReason c m) (.requireReason c' m') →
      m'.bytesLit?.isSome = true ∧ quiet c' = true) :
    StmtSelectedDecreasesAt C p (.requireReason c m) sc st memo :=
  V2.requireReason (stmtBoundsV2_iff.mpr b) c m sc st memo calm

/-- `e.transfer(a);`, whose prepared receiver and amount are `quiet`. The field `own` of
`StmtBounds` does not speak of it, so its inequality is a premise here. -/
theorem transfer (e a : RawExpr) (sc st memo)
    (low : ∀ e' a', Prepared C sc st.1 (.call (.field e "transfer") [a]) (.call (.field e' "transfer") [a']) →
      ∀ x, x = e' ∨ x = a' → quiet x = true ∧
        ∀ r ∈ requests C x, p (.hoist r) sc < p (.stmt (.call (.field e "transfer") [a])) sc) :
    StmtSelectedDecreasesAt C p (.call (.field e "transfer") [a]) sc st memo :=
  V2.transfer e a sc st memo low

end Solidity.ElabAgree.StmtDecreases

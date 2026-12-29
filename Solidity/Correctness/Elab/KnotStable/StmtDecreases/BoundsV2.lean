import Solidity.Correctness.Elab.KnotStable.StmtDecreases.Compound
import Solidity.Correctness.Elab.KnotStable.StmtDecreases.Discard
import Solidity.Correctness.Elab.KnotStable.StmtDecreases.Inert
import Solidity.Correctness.Elab.KnotStable.StmtDecreases.LoweredLoop
import Solidity.Correctness.Elab.KnotStable.StmtDecreases.Reason
import Solidity.Correctness.Elab.KnotStable.StmtDecreases.SourceLoop
import Solidity.Correctness.Elab.KnotStable.StmtDecreases.Target
import Solidity.Correctness.Elab.KnotStable.StmtDecreases.Transfer

/-!
# Decreases of the Stmt arm in an arbitrary well-founded order

`StmtBounds` (in `StmtDecreases`) fixes potentials on natural numbers. `StmtBoundsV2 C p` asks
the same inequalities of a potential `p` in any type with a `WellFoundedRelation`, such as
`Nat × Nat` in its lexicographic order; at `Nat` the two agree (`stmtBoundsV2_iff`). The proofs of
the family theorems are here, in the namespace `V2`; those of `StmtDecreases` are their instances
at `Nat`. No theorem needs the order to be transitive; the knot needs it decidable.

This neither defines `rankV3` nor proves `Solidity.Goals.elabKernelTotal`, and leaves open
what `StmtDecreases` does.
-/
namespace Solidity.ElabAgree.StmtDecreases
open Semantics ElabV2 StmtTraceExistence StmtArmConditional

/-- The statements whose own expressions are bounded by `StmtBounds.own`. -/
def ownHoisted : RawStmt → Bool
  | .ite .. | .require _ | .assert _ | .incDec .. | .opAssign .. | .declPush ..
  | .declStoragePush .. | .delete _ | .assignIncDec .. | .assignPush .. | .pushIncDec ..
  | .pushOpAssign .. | .requireMsg .. | .requireReason .. | .eval _ | .send .. => true
  | _ => false

variable {α : Type} [WellFoundedRelation α]

/-- The fields of `StmtBounds`, for a potential in any well-founded order. -/
structure StmtBoundsV2 [FreshNames] (C : Contract) (p : Call → ElabScope → α) : Prop where
  block : ∀ ss sc, ∀ t ∈ ss, WellFoundedRelation.rel (p (.stmt t) {sc with top := false})
      (p (.stmt (.block ss)) sc)
  branch : ∀ c t e sc, ∀ s, s ∈ t ∨ s ∈ e →
    WellFoundedRelation.rel (p (.stmt s) {sc with top := false}) (p (.stmt (.ite c t e)) sc)
  body : ∀ a c ss sc, ∀ t ∈ ss, WellFoundedRelation.rel (p (.stmt t) {sc with top := false})
      (p (.stmt (.loop a c ss)) sc)
  clause : ∀ a a' c c' ss Γ sc, Prepared C sc Γ (.loop a c ss) (.loop a' c' ss) →
    ∀ e ∈ loopHoists a' c', quiet e = true → ∀ r ∈ requests C e,
      WellFoundedRelation.rel (p (.hoist r) sc) (p (.stmt (.loop a c ss)) sc)
  unchecked : ∀ ss body sc, uncheckStmts ss = .ok body → ∀ t ∈ body,
    WellFoundedRelation.rel (p (.stmt t) {sc with unchecked := true, top := false}) (p (.stmt (.unchecked ss)) sc)
  checked : ∀ o ss sc, sc.overflow = none ∨ sc.overflow = some o → ∀ t ∈ ss,
    WellFoundedRelation.rel (p (.stmt t) {sc with overflow := some o, top := false}) (p (.stmt (.checked o ss)) sc)
  own : ∀ s s' Γ sc, ownHoisted s = true → Prepared C sc Γ s s' →
    ∀ e ∈ s'.exprs, quiet e = true → ∀ r ∈ requests C e, WellFoundedRelation.rel (p (.hoist r) sc) (p (.stmt s) sc)
  message : ∀ c m sc, WellFoundedRelation.rel (p (.stmt (.revertMsg m)) {sc with top := false})
      (p (.stmt (.requireMsg c m)) sc)
  reason : ∀ c c' m m' Γ sc, Prepared C sc Γ (.requireReason c m) (.requireReason c' m') →
    m'.bytesLit?.isSome = true → WellFoundedRelation.rel (p (.stmt (.revertReason m')) {sc with top := false})
      (p (.stmt (.requireReason c m)) sc)
  loop : ∀ s s' Γ sc ss, sourceLoop s = true → LoopPrepared C sc Γ s s' → Lowers sc s' ss →
    ∀ t ∈ ss, WellFoundedRelation.rel (p (.stmt t) sc) (p (.stmt s) sc)

variable (C : Contract)

/-- The sites admitted below a statement entry at the weighted rank. -/
def Under (p : Call → ElabScope → α) (s : RawStmt) (sc : ElabScope) (site : DecodeSite) : Prop :=
  WellFoundedRelation.rel (ElabV3.weightedRank C p site.entry site.scope)
    (ElabV3.weightedRank C p (.stmt s) sc)

variable {C} {p : Call → ElabScope → α}

namespace V2

/-- A branch reader never raises the scope part of the rank, so a smaller
potential is enough. -/
theorem under_branch {s t : RawStmt} {sc sc' : ElabScope} {st memo}
    (top : sc'.top = false) (recs : sc'.recs = sc.recs) (funs : sc'.funs = sc.funs)
    (h : WellFoundedRelation.rel (p (.stmt t) sc')
      (p (.stmt s) sc)) : Under C p s sc ⟨.stmt t, sc', st, memo⟩ := by
  have same : sc'.callRank C false = ({sc with top := false} : ElabScope).callRank C false :=
    callRank_eq C (sc := {sc with top := false}) top recs funs false
  change WellFoundedRelation.rel (sc'.callRank C false, p (.stmt t) sc')
    (sc.callRank C false, p (.stmt s) sc)
  rw [same]
  rcases callRank_branch C sc with e | l
  · rw [e]; exact Prod.Lex.right _ h
  · exact Prod.Lex.left _ _ l

end V2

variable [DecidableRel (WellFoundedRelation.rel : α → α → Prop)] [FreshNames]

/-- `{ ss }`, at every knot. -/
theorem block_below (k : DecodeKnot C) (B : DecodeSite → Prop) (ss : List RawStmt) (sc st memo)
    (h : ∀ t ∈ ss, ∀ st memo, B ⟨.stmt t, {sc with top := false}, st, memo⟩) :
    Below C k B (fun K => knotF C K (.stmt (.block ss))) sc st memo :=
  .transfer (fun K => knotF_block C K ss sc st memo) (branch_below ss sc st memo h)

namespace V2

theorem block (b : StmtBoundsV2 C p) (ss : List RawStmt) (sc st memo) :
    StmtSelectedDecreasesAt C p (.block ss) sc st memo :=
  block_below _ _ ss sc st memo fun t ht _ _ =>
    under_branch rfl rfl rfl (b.block ss sc t ht)

/-- `unchecked { ss }`: a refused lowering reaches nothing. -/
theorem unchecked (b : StmtBoundsV2 C p) (ss : List RawStmt) (sc st memo) :
    StmtSelectedDecreasesAt C p (.unchecked ss) sc st memo := by
  change Below C _ (Under C p (.unchecked ss) sc) _ sc st memo
  cases lowered : uncheckStmts ss with
  | error err =>
    exact .transfer (G := fun _ => throw err)
      (fun K => by rw [StmtConditional.knotF_unchecked, lowered]; rfl) (.const _ sc st memo)
  | ok body =>
    refine .transfer (G := fun K => withReader (fun sc : ElabScope => {sc with unchecked := true})
        (elabBranchWith C (fun t => K (.stmt t)) body))
      (fun K => by rw [StmtConditional.knotF_unchecked, lowered]; rfl) ?_
    exact .reader _ (branch_below body _ st memo fun t ht _ _ =>
      under_branch rfl rfl rfl (b.unchecked ss body sc lowered t ht))

/-- `checked { ss }`: the reader's own mode, the entered mode, or a refused nesting. -/
theorem checked (b : StmtBoundsV2 C p) (o : OFMode) (ss : List RawStmt) (sc st memo) :
    StmtSelectedDecreasesAt C p (.checked o ss) sc st memo := by
  change Below C _ (Under C p (.checked o ss) sc) _ sc st memo
  cases mode : sc.overflow with
  | none =>
    refine .transfer (G := fun K => withReader (fun sc : ElabScope => {sc with overflow := some o})
        (elabBranchWith C (fun t => K (.stmt t)) ss) >>= fun P =>
          (pure (P.flatMap (SStmt.withOF o (sc.selfFrame || sc.retainFailureData))) : ElabM (SProg C)))
      (fun K => by rw [StmtConditional.knotF_checked, mode]; rfl) ?_
    exact .bind (.reader _ (branch_below ss _ st memo fun t ht _ _ =>
      under_branch rfl rfl rfl (b.checked o ss sc (.inl mode) t ht))) fun _ _ _ _ => .const _ sc _ _
  | some o' =>
    by_cases same : (o' == o) = true
    · exact .transfer (fun K => by rw [StmtConditional.knotF_checked, mode]; simp only [same, if_true])
        (branch_below ss sc st memo fun t ht _ _ => under_branch rfl rfl rfl (by
          have own : sc.overflow = some o := by rw [mode, eq_of_beq same]
          have h := b.checked o ss sc (.inr own) t ht
          rwa [← own] at h))
    · exact .transfer (G := fun _ => throw
          "`checked { … }` and `ignoringOverflow { … }` do not nest in each other")
        (fun K => by rw [StmtConditional.knotF_checked, mode]; simp only [same]; rfl)
        (.const _ sc st memo)

omit [DecidableRel (WellFoundedRelation.rel : α → α → Prop)] in
/-- Requests of a prepared own expression, at the entry's reader. -/
theorem own_under (b : StmtBoundsV2 C p) {s s' : RawStmt} {sc : ElabScope} {Γ : ECtx}
    (one : ownHoisted s = true) (prep : Prepared C sc Γ s s')
    {e r : RawExpr} (he : e ∈ s'.exprs) (hq : quiet e = true)
    (hr : r ∈ requests C e) (st memo) :
    Under C p s sc ⟨.hoist r, sc, st, memo⟩ :=
  Prod.Lex.right _ (b.own s s' Γ sc one prep e he hq r hr)

omit [DecidableRel (WellFoundedRelation.rel : α → α → Prop)] in
/-- The premise of a statement `w e` of one own expression. -/
theorem own_single (b : StmtBoundsV2 C p) (w : RawExpr → RawStmt) {e : RawExpr} {sc : ElabScope} {Γ : ECtx}
    (one : ownHoisted (w e) = true) (mem : ∀ e, e ∈ (w e).exprs)
    (calm : ∀ e', Prepared C sc Γ (w e) (w e') → quiet e' = true) (e') (prep : Prepared C sc Γ (w e) (w e')) :
    quiet e' = true ∧ ∀ r ∈ requests C e', ∀ st memo, Under C p (w e) sc ⟨.hoist r, sc, st, memo⟩ :=
  ⟨calm e' prep, fun _ hr => own_under b one prep (mem e') (calm e' prep) hr⟩

/-- `if (c) t else e` whose prepared condition is `quiet`. The branches are
unrestricted; a condition that generates statements is not covered. -/
theorem conditional (b : StmtBoundsV2 C p) (c : RawExpr) (t e : List RawStmt) (sc st memo)
    (calm : ∀ c', Prepared C sc st.1 (.ite c t e) (.ite c' t e) → quiet c' = true) :
    StmtSelectedDecreasesAt C p (.ite c t e) sc st memo :=
  ite_below c t e sc st memo
    (fun c' prep => ⟨calm c' prep, fun _ hr => own_under b rfl prep (by simp [RawStmt.exprs]) (calm c' prep) hr⟩)
    fun s hs _ _ => under_branch rfl rfl rfl (b.branch c t e sc s hs)

/-- `require(c);` whose prepared condition is `quiet`. -/
theorem require (b : StmtBoundsV2 C p) (c : RawExpr) (sc st memo)
    (calm : ∀ c', Prepared C sc st.1 (.require c) (.require c') → quiet c' = true) :
    StmtSelectedDecreasesAt C p (.require c) sc st memo :=
  require_below c sc st memo
    (own_single b .require rfl (by simp [RawStmt.exprs]) calm)

/-- `assert(c);` whose prepared condition is `quiet`. -/
theorem assert (b : StmtBoundsV2 C p) (c : RawExpr) (sc st memo)
    (calm : ∀ c', Prepared C sc st.1 (.assert c) (.assert c') → quiet c' = true) :
    StmtSelectedDecreasesAt C p (.assert c) sc st memo :=
  assert_below c sc st memo
    (own_single b .assert rfl (by simp [RawStmt.exprs]) calm)

/-- `T x;` needs no inequality. -/
theorem decl (T : RawTy) (x : String) (sc st memo) :
    StmtSelectedDecreasesAt C p (.decl T x none) sc st memo := decl_below T x sc st memo

/-- `T storage x;` needs no inequality. -/
theorem declStorage (T : RawTy) (x : String) (sc st memo) :
    StmtSelectedDecreasesAt C p (.declStorage T x none) sc st memo := declStorage_below T x sc st memo

/-- `e++;` and `e--;` whose prepared place is `quiet`. -/
theorem incDec (b : StmtBoundsV2 C p) (op : IncDec) (e : RawExpr) (sc st memo)
    (calm : ∀ e', Prepared C sc st.1 (.incDec op e) (.incDec op e') → quiet e' = true) :
    StmtSelectedDecreasesAt C p (.incDec op e) sc st memo :=
  incDec_below op e sc st memo
    (own_single b (.incDec op) rfl (by simp [RawStmt.exprs]) calm)

/-- `T x = e.push();` whose prepared array is `quiet`. -/
theorem declPush (b : StmtBoundsV2 C p) (T : RawTy) (x : String) (e : RawExpr) (sc st memo)
    (calm : ∀ e', Prepared C sc st.1 (.declPush T x e) (.declPush T x e') → quiet e' = true) :
    StmtSelectedDecreasesAt C p (.declPush T x e) sc st memo :=
  declPush_below T x e sc st memo
    (own_single b (.declPush T x) rfl (by simp [RawStmt.exprs]) calm)

/-- `T storage x = e.push();` whose prepared array is `quiet`. -/
theorem declStoragePush (b : StmtBoundsV2 C p) (T : RawTy) (x : String) (e : RawExpr) (sc st memo)
    (calm : ∀ e', Prepared C sc st.1 (.declStoragePush T x e) (.declStoragePush T x e') → quiet e' = true) :
    StmtSelectedDecreasesAt C p (.declStoragePush T x e) sc st memo :=
  declStoragePush_below T x e sc st memo
    (own_single b (.declStoragePush T x) rfl (by simp [RawStmt.exprs]) calm)

/-- `l op= r;` for `+= -= *= /= %=`, whose prepared operands are `quiet`. The
other operators elaborate a generated assignment and are not covered. -/
theorem opAssign (b : StmtBoundsV2 C p) (op : BinOp) (l r : RawExpr) (sc st memo)
    (compound : op.hasCompoundAssign = true)
    (calm : ∀ l' r', Prepared C sc st.1 (.opAssign op l r) (.opAssign op l' r') →
      quiet l' = true ∧ quiet r' = true) :
    StmtSelectedDecreasesAt C p (.opAssign op l r) sc st memo :=
  opAssign_below op l r sc st memo compound fun l' r' prep => ⟨calm l' r' prep, fun _ he =>
    (List.mem_append.mp he).elim (own_under b rfl prep (by simp [RawStmt.exprs]) (calm l' r' prep).1)
      (own_under b rfl prep (by simp [RawStmt.exprs]) (calm l' r' prep).2)⟩

/-- `while`, `do … while` and `for`, with no condition on their parts. -/
theorem loop (b : StmtBoundsV2 C p) (s : RawStmt) (sc st memo) (source : sourceLoop s = true) :
    StmtSelectedDecreasesAt C p s sc st memo :=
  sourceLoop_below s source sc st memo fun s' ss prep low t ht _ _ =>
    Prod.Lex.right _ (b.loop s s' _ sc ss source prep low t ht)

/-- A lowered loop with any invariants, variant and quantified clauses, whose
prepared condition and clauses (`loopHoists`) are `quiet`. -/
theorem loweredLoop (b : StmtBoundsV2 C p) (a : RawLoopSpec) (c : RawExpr) (ss : List RawStmt) (sc st memo)
    (calm : ∀ a' c', Prepared C sc st.1 (.loop a c ss) (.loop a' c' ss) →
      ∀ e ∈ loopHoists a' c', quiet e = true) :
    StmtSelectedDecreasesAt C p (.loop a c ss) sc st memo :=
  loweredLoop_below a c ss sc st memo
    (fun a' c' prep e he => ⟨calm a' c' prep e he, fun r hr _ _ =>
      Prod.Lex.right _ (b.clause a a' c c' ss _ sc prep e he (calm a' c' prep e he) r hr)⟩)
    fun t ht _ _ => under_branch rfl rfl rfl (b.body a c ss sc t ht)

/-- Statements without an expression or a block need no inequality. -/
theorem inertStmt (s : RawStmt) (h : inert s = true) (sc st memo) :
    StmtSelectedDecreasesAt C p s sc st memo := inert_below s h sc st memo

/-- `delete e;` whose prepared place is `quiet`. -/
theorem delete (b : StmtBoundsV2 C p) (e : RawExpr) (sc st memo)
    (calm : ∀ e', Prepared C sc st.1 (.delete e) (.delete e') → quiet e' = true) :
    StmtSelectedDecreasesAt C p (.delete e) sc st memo :=
  delete_below e sc st memo
    (own_single b .delete rfl (by simp [RawStmt.exprs]) calm)

/-- `x = e++;` and `x = e--;` whose prepared place is `quiet`. -/
theorem assignIncDec (b : StmtBoundsV2 C p) (x : RawExpr) (op : IncDec) (e : RawExpr) (sc st memo)
    (calm : ∀ x' e', Prepared C sc st.1 (.assignIncDec x op e) (.assignIncDec x' op e') → quiet e' = true) :
    StmtSelectedDecreasesAt C p (.assignIncDec x op e) sc st memo :=
  assignIncDec_below x op e sc st memo fun x' e' prep =>
    ⟨calm x' e' prep, fun _ hr => own_under b rfl prep (by simp [RawStmt.exprs]) (calm x' e' prep) hr⟩

/-- `l = e.push();` whose prepared target and array are `quiet`. -/
theorem assignPush (b : StmtBoundsV2 C p) (l e : RawExpr) (sc st memo)
    (calm : ∀ l' e', Prepared C sc st.1 (.assignPush l e) (.assignPush l' e') →
      ∀ a, a = l' ∨ a = e' → quiet a = true) :
    StmtSelectedDecreasesAt C p (.assignPush l e) sc st memo :=
  assignPush_below l e sc st memo fun l' e' prep a ha => ⟨calm l' e' prep a ha, fun _ hr =>
    own_under b rfl prep (by simpa [RawStmt.exprs] using ha) (calm l' e' prep a ha) hr⟩

/-- `e.push()++;` and `e.push()--;` outside `unchecked`, whose prepared array is `quiet`. -/
theorem pushIncDec (b : StmtBoundsV2 C p) (op : IncDec) (e : RawExpr) (sc st memo)
    (checked : sc.unchecked = false)
    (calm : ∀ e', Prepared C sc st.1 (.pushIncDec op e) (.pushIncDec op e') → quiet e' = true) :
    StmtSelectedDecreasesAt C p (.pushIncDec op e) sc st memo :=
  pushIncDec_below op e sc st memo checked
    (own_single b (.pushIncDec op) rfl (by simp [RawStmt.exprs]) calm)

/-- `e.push() op= r;` outside `unchecked`, whose prepared array and value are `quiet`. -/
theorem pushOpAssign (b : StmtBoundsV2 C p) (op : BinOp) (e r : RawExpr) (sc st memo)
    (checked : sc.unchecked = false)
    (calm : ∀ e' r', Prepared C sc st.1 (.pushOpAssign op e r) (.pushOpAssign op e' r') →
      ∀ a, a = e' ∨ a = r' → quiet a = true) :
    StmtSelectedDecreasesAt C p (.pushOpAssign op e r) sc st memo :=
  pushOpAssign_below op e r sc st memo checked fun e' r' prep a ha => ⟨calm e' r' prep a ha, fun _ hr =>
    own_under b rfl prep (by simpa [RawStmt.exprs] using ha) (calm e' r' prep a ha) hr⟩

/-- `T memory x;` asks nothing of the potential. -/
theorem declMemory (T : RawTy) (x : String) (sc st memo) :
    StmtSelectedDecreasesAt C p (.declMemory T x none) sc st memo := declMemory_below T x sc st memo

/-- `return e;` reaches production only outside a function's body, where it is refused. -/
theorem returned (e : RawExpr) (sc st memo) : StmtSelectedDecreasesAt C p (.ret (some e)) sc st memo :=
  ret_below e sc st memo

/-- Operands evaluated and dropped, `quiet` once prepared. -/
theorem discarded (b : StmtBoundsV2 C p) (args : List RawExpr) (sc st memo)
    (calm : ∀ args', Prepared C sc st.1 (.eval args) (.eval args') → ∀ a ∈ args', quiet a = true) :
    StmtSelectedDecreasesAt C p (.eval args) sc st memo :=
  eval_below args sc st memo fun args' prep a ha =>
    ⟨calm args' prep a ha, fun _ hr => own_under b rfl prep ha (calm args' prep a ha) hr⟩

/-- `x = r.send(a);`, whose prepared receiver and amount are `quiet`. A value call
that forwards all the gas may run `receive` and is not covered. -/
theorem send (b : StmtBoundsV2 C p) (T : Option RawTy) (x r a : RawExpr) (sc st memo)
    (calm : ∀ x' r' a', Prepared C sc st.1 (.send T x r a false) (.send T x' r' a' false) →
      quiet r' = true ∧ quiet a' = true) :
    StmtSelectedDecreasesAt C p (.send T x r a false) sc st memo :=
  send_below T x r a sc st memo fun x' r' a' prep e he => by
    have hq : quiet e = true := he.elim (· ▸ (calm x' r' a' prep).1) (· ▸ (calm x' r' a' prep).2)
    exact ⟨hq, fun _ hr => own_under b rfl prep
      (by rcases he with rfl | rfl <;> cases T <;> simp [RawStmt.exprs]) hq hr⟩

/-- `require(c, "m");` whose prepared condition is `quiet`. -/
theorem requireMsg (b : StmtBoundsV2 C p) (c : RawExpr) (m : String) (sc st memo)
    (calm : ∀ c', Prepared C sc st.1 (.requireMsg c m) (.requireMsg c' m) → quiet c' = true) :
    StmtSelectedDecreasesAt C p (.requireMsg c m) sc st memo :=
  requireMsg_below c m sc st memo
    (own_single b (.requireMsg · m) rfl (by simp [RawStmt.exprs]) calm)
    fun _ _ => under_branch rfl rfl rfl (b.message c m sc)

/-- `revert(s);` whose prepared reason is a literal. A computed reason may
be bound to a memory local after its hoist, and is not covered. -/
theorem revertReason (m : RawExpr) (sc st memo)
    (literal : ∀ m', Prepared C sc st.1 (.revertReason m) (.revertReason m') → m'.bytesLit?.isSome = true) :
    StmtSelectedDecreasesAt C p (.revertReason m) sc st memo := revertReason_below m sc st memo literal

/-- `require(c, s);` whose prepared reason is a literal and condition `quiet`. -/
theorem requireReason (b : StmtBoundsV2 C p) (c m : RawExpr) (sc st memo)
    (calm : ∀ c' m', Prepared C sc st.1 (.requireReason c m) (.requireReason c' m') →
      m'.bytesLit?.isSome = true ∧ quiet c' = true) :
    StmtSelectedDecreasesAt C p (.requireReason c m) sc st memo :=
  requireReason_below c m sc st memo fun c' m' prep =>
    ⟨(calm c' m' prep).1, (calm c' m' prep).2,
      fun _ hr => own_under b rfl prep (by simp [RawStmt.exprs]) (calm c' m' prep).2 hr,
      fun _ _ => under_branch rfl rfl rfl (b.reason c c' m m' st.1 sc prep (calm c' m' prep).1)⟩

/-- `e.transfer(a);`, whose prepared receiver and amount are `quiet`. The field `own` of
`StmtBoundsV2` does not speak of it, so its inequality is a premise here. -/
theorem transfer (e a : RawExpr) (sc st memo)
    (low : ∀ e' a', Prepared C sc st.1 (.call (.field e "transfer") [a]) (.call (.field e' "transfer") [a']) →
      ∀ x, x = e' ∨ x = a' → quiet x = true ∧
        ∀ r ∈ requests C x, WellFoundedRelation.rel (p (.hoist r) sc)
      (p (.stmt (.call (.field e "transfer") [a])) sc)) :
    StmtSelectedDecreasesAt C p (.call (.field e "transfer") [a]) sc st memo :=
  transfer_below e a sc st memo fun e' a' prep x hx =>
    ⟨(low e' a' prep x hx).1, fun r hr _ _ => Prod.Lex.right _ ((low e' a' prep x hx).2 r hr)⟩

end V2

end Solidity.ElabAgree.StmtDecreases

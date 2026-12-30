import Solidity.Correctness.Elab.KnotStable.RankClosed.DispatchReserve

/-!
# Structural children at the components that charge the head of a call statement

`DispatchReserve.value` does not rise from a statement to the children that the fields `block`,
`branch`, `body`, `checked` and `unchecked` of `StmtBoundsV2` name, each at the reader of its field.

* `Kept S`: the scheme `S` is the same at the three readers of these fields: `top := false` alone,
  with an overflow mode, and with the `unchecked` flag. It holds for a scheme that reads only the
  functions of the scope (`Kept.of_funs`), so for `held` and `raised` at such charges (`kept_funs`).
* `block`, `branch`, `body`, `checked`: at every kept scheme, by `DispatchReserve.nested_le`.
  `checked` does not use the overflow guard of its field.
* `unchecked`: from `unchecked { ss }` to a statement of a successful `uncheckStmts ss`, at
  `DispatchReserve.scheme` for any charges of calls and heads that the readers keep. The rewrite can
  fold constants and change operators, but a call statement still calls the same name or member.
  So it does not raise the largest root (`call_roots`, `uncheckStmts_roots`), also where the block
  contains a call statement. `LoopPaymentCharges.unchecked_stays` bounds the expressions with the
  loop units for the payment, and `StatementCodings.uncheckStmts_peaks` the expressions for the
  count.
* `Structural` collects the five. `reserved` states them at `DispatchReserve.leading` and
  `DispatchReserve.payment`, and `raised_reserved` at the two `raised` forms with the same reserves.

These are bounds `≤`. The strict drop of a last component where both are equal is not treated here,
and `Solidity.Goals.elabKernelTotal` stays open.
-/
namespace Solidity.ElabKnotLaws.RankClosed.StatementStructuralReserve
open Semantics ElabV2 ElabV3 ElabAgree
open RankPotential (bind_ok)
open ElabLoopMeasure (stmtCount)
open LoopCodings (most most_le peaks_le peak_le)
open LoopPayment (hoistWeights)
open SlicePayment (sliced)
open DispatchReserve

variable {S : ElabScope → Scheme} {R : Scheme} {n : Nat} {p : Part}

/-! ## The readers -/

/-- **The readers of the structural fields keep the scheme.** -/
structure Kept (S : ElabScope → Scheme) : Prop where
  top : ∀ sc, S {sc with top := false} = S sc
  checked : ∀ o sc, S {sc with overflow := some o, top := false} = S sc
  unchecked : ∀ sc, S {sc with unchecked := true, top := false} = S sc

/-- A scheme that reads only the functions of the scope is kept. -/
theorem Kept.of_funs (funs : ∀ sc sc' : ElabScope, sc'.funs = sc.funs → S sc' = S sc) : Kept S :=
  ⟨fun sc => funs sc _ rfl, fun _ sc => funs sc _ rfl, fun sc => funs sc _ rfl⟩

/-- **Charges that read only the functions of the scope are kept**, at both reserved
forms and for any reserve. -/
theorem kept_funs {K : String → Prop} {r : Nat} {u : ElabScope → String → Nat}
    (funs : ∀ sc sc' : ElabScope, sc'.funs = sc.funs → u sc' = u sc) :
    Kept (held r u p) ∧ Kept (raised K r u p) := by
  constructor <;> refine .of_funs fun sc sc' h => ?_ <;> simp only [held, raised, funs sc sc' h]

/-- The leading charge reads only the functions of the scope. -/
theorem lead_funs (sc sc' : ElabScope) (h : sc'.funs = sc.funs) :
    LeadingCount.lead sc' = LeadingCount.lead sc := by
  have coding : CallCodings.coding sc' = CallCodings.coding sc := by
    funext f; simp only [CallCodings.coding, h]
  funext f; simp only [LeadingCount.lead, LeadingCount.counted, coding]

/-! ## Children that are not rewritten -/

/-- From a block to its statements. -/
theorem block (kept : Kept S) (ss : List RawStmt) (sc : ElabScope) : ∀ t ∈ ss,
    value S (.stmt t) {sc with top := false} ≤ value S (.stmt (.block ss)) sc :=
  fun _ ht => nested_le (s := .block ss) (.head _) ht (kept.top sc)

/-- From a conditional to the statements of its branches. -/
theorem branch (kept : Kept S) (c : RawExpr) (t e : List RawStmt) (sc : ElabScope) :
    ∀ s, s ∈ t ∨ s ∈ e →
      value S (.stmt s) {sc with top := false} ≤ value S (.stmt (.ite c t e)) sc :=
  fun _ hs => hs.elim (nested_le (s := .ite c t e) (.head _) · (kept.top sc))
    (nested_le (s := .ite c t e) (.tail _ (.head _)) · (kept.top sc))

/-- From a lowered loop to the statements of its body. -/
theorem body (kept : Kept S) (a : RawLoopSpec) (c : RawExpr) (ss : List RawStmt)
    (sc : ElabScope) : ∀ t ∈ ss,
      value S (.stmt t) {sc with top := false} ≤ value S (.stmt (.loop a c ss)) sc :=
  fun _ ht => nested_le (s := .loop a c ss) (.head _) ht (kept.top sc)

/-- From `checked { … }` to its statements. -/
theorem checked (kept : Kept S) (o : OFMode) (ss : List RawStmt) (sc : ElabScope) : ∀ t ∈ ss,
    value S (.stmt t) {sc with overflow := some o, top := false} ≤
      value S (.stmt (.checked o ss)) sc :=
  fun _ ht => nested_le (s := .checked o ss) (.head _) ht (kept.checked o sc)

/-! ## The callee of a call statement under the wrapping rewrite -/

/-- The name that an expression is. -/
private def nameOf : RawExpr → Option String
  | .name x => some x
  | _ => none

/-- What `roots` reads of a callee: its name, or its member with the name of the base, if the base
is a name. -/
private def callee : RawExpr → Option (String ⊕ Option String × String)
  | .name x => some (.inl x)
  | .field e m => some (.inr (nameOf e, m))
  | _ => none

private theorem nameOf_none {e : RawExpr} (h : callee e = none) : nameOf e = none := by
  cases e <;> first | rfl | cases h

section Traversal
variable {F : RawExpr → Except String RawExpr}
  (node : ∀ a b, F a = .ok b → b = a ∨ callee b = none ∧ callee a = none)
include node

private theorem mapMFuel_name (fuel : Nat) (e out : RawExpr) (run : e.mapMFuel F fuel = .ok out) :
    nameOf out = nameOf e := by
  cases fuel with
  | zero => cases run
  | succ fuel =>
    rw [RawExpr.mapMFuel_succ] at run
    obtain ⟨mid, hm, run⟩ := bind_ok run
    have same : nameOf mid = nameOf e := by
      rcases node e mid hm with rfl | ⟨hb, ha⟩
      · rfl
      · rw [nameOf_none hb, nameOf_none ha]
    rw [← same]
    clear hm same
    cases mid <;> simp only [] at run <;>
      (repeat' (obtain ⟨_, _, next⟩ := bind_ok run; clear run; have run := next; clear next)) <;>
      cases run <;> rfl

private theorem mapMFuel_callee (fuel : Nat) (e out : RawExpr) (run : e.mapMFuel F fuel = .ok out) :
    callee out = callee e := by
  cases fuel with
  | zero => cases run
  | succ fuel =>
    rw [RawExpr.mapMFuel_succ] at run
    obtain ⟨mid, hm, run⟩ := bind_ok run
    have same : callee mid = callee e := by
      rcases node e mid hm with rfl | ⟨hb, ha⟩
      · rfl
      · rw [hb, ha]
    rw [← same]
    clear hm same
    cases mid <;> simp only [] at run
    case field a m =>
      obtain ⟨a', ha, run⟩ := bind_ok run
      cases run
      simp only [callee, mapMFuel_name node fuel a a' ha]
    all_goals
      (repeat' (obtain ⟨_, _, next⟩ := bind_ok run; clear run; have run := next; clear next)) <;>
      cases run <;> rfl

end Traversal

/-- **The wrapping rewrite keeps what a call statement calls**: only constants and operators are
rewritten, and neither is a name or a member. -/
private theorem callee_uncheck {e out : RawExpr} (run : e.uncheck = .ok out) :
    callee out = callee e := by
  refine mapMFuel_callee (fun a b hab => ?_) _ e out run
  obtain ⟨mid, hm, hab⟩ := bind_ok hab
  have fold : mid = a ∨ callee mid = none ∧ callee a = none := by
    rcases ElabHoist.foldConst_same_or_lit a mid hm with same | lit
    · exact .inl same
    · refine Classical.or_iff_not_imp_left.mpr fun ne => ⟨?_, ?_⟩
      · cases mid <;> first | rfl | cases lit
      · cases a <;> first | rfl | (cases hm; exact absurd rfl ne)
  cases mid <;> simp only [] at hab <;> cases hab <;>
    first | exact fold | exact .inr ⟨rfl, fold.elim (· ▸ rfl) (·.2)⟩

/-! ## The roots under the wrapping rewrite -/

section Roots
variable (keep : ∀ a b : RawExpr, a.uncheck = .ok b → exprPotential R.w b ≤ exprPotential R.w a)
include keep

/-- **The call that a call statement makes costs no more after the rewrite**: its head is the same,
and no argument costs more. -/
theorem call_roots {e e' : RawExpr} {as as' : List RawExpr} (he : e.uncheck = .ok e')
    (ha : as.mapM RawExpr.uncheck = .ok as') :
    most R.root (roots (.call e' as')) ≤ most R.root (roots (.call e as)) := by
  have args := mapM_potentials R.w RawExpr.uncheck keep as as' ha
  have own := keep e e' he
  have same := callee_uncheck he
  clear he ha keep
  have other {x : RawExpr} {xs : List RawExpr} (h : callee x = none) :
      roots (.call x xs) = [.call callValueName (x :: xs)] := by
    cases x <;> first | rfl | cases h
  cases key : callee e with
  | none =>
    rw [other key, other (same.trans key)]
    simp only [most, Scheme.root, exprPotentials]; omega
  | some k =>
    rw [key] at same
    cases e <;> cases key <;> cases e' <;>
      simp only [callee, Option.some.injEq, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq,
        reduceCtorEq] at same
    · subst same; simp only [roots, most, Scheme.root]; omega
    · obtain ⟨name, rfl⟩ := same
      rename_i a a' m
      have shape : (∃ n, a = RawExpr.name n ∧ a' = RawExpr.name n) ∨
          (∀ n, a ≠ RawExpr.name n) ∧ ∀ n, a' ≠ RawExpr.name n := by
        cases a <;> cases a' <;> simp_all [nameOf]
      rcases shape with ⟨n, rfl, rfl⟩ | ⟨h, h'⟩
      · simp only [roots]
        repeat' split
        all_goals simp only [most, Scheme.root, exprPotentials]; omega
      · have field {x : RawExpr} {xs : List RawExpr} (h : ∀ n, x ≠ .name n) :
            roots (.call (.field x m) xs) = if ["push", "pop", "transfer"].contains m then []
              else [.call callValueName (.field x m :: xs)] := by
          cases x <;> first | exact absurd rfl (h _) | rfl
        rw [field h, field h']
        split
        · exact Nat.le_refl _
        · simp only [most, Scheme.root, exprPotentials]; omega

/-- The roots of a statement under the rewrite of its own expressions. -/
private theorem own_roots {s out : RawStmt} (run : s.mapExprsM RawExpr.uncheck = .ok out)
    (low : most R.root (roots s) ≤ n) : most R.root (roots out) ≤ n := by
  cases s
  case call e as =>
    obtain ⟨e', he, run⟩ := bind_ok run
    obtain ⟨as', ha, run⟩ := bind_ok run
    cases run
    exact Nat.le_trans (call_roots keep he ha) low
  all_goals
    simp only [RawStmt.mapExprsM] at run
    (repeat' (obtain ⟨_, _, next⟩ := bind_ok run; clear run; have run := next; clear next)) <;>
    cases run <;> exact Nat.zero_le _

omit keep in
/-- The roots in a statement: its own and those in its blocks. -/
private theorem deep_le {s : RawStmt} : most R.root (s.flatMapDeep roots) ≤ n ↔
    most R.root (roots s) ≤ n ∧
      ∀ b ∈ s.blocks, ∀ t ∈ b, most R.root (t.flatMapDeep roots) ≤ n := by
  rw [RawStmt.flatMapDeep_eq]
  simp only [most_le, List.forall_mem_append, List.mem_flatMap]
  exact and_congr_right' ⟨fun h b hb t ht r hr => h r ⟨b, hb, t, ht, hr⟩,
    fun h r ⟨b, hb, t, ht, hr⟩ => h b hb t ht r hr⟩

attribute [local irreducible] RawExpr.uncheck in
/-- **A successful `uncheckStmts` does not raise the largest root**, at any depth, where the
rewrite of an expression does not raise its charge. -/
theorem uncheckStmts_roots (ss out : List RawStmt) (run : uncheckStmts ss = .ok out)
    (low : ∀ s ∈ ss, most R.root (s.flatMapDeep roots) ≤ n) :
    ∀ t ∈ out, most R.root (t.flatMapDeep roots) ≤ n := by
  generalize size : CalleeKernel.listWeight ss = k
  induction k using Nat.strongRecOn generalizing ss out with
  | ind k ih =>
    subst size
    cases ss with
    | nil => rw [uncheckStmts.eq_def] at run; cases run; exact low
    | cons s ss =>
    obtain ⟨hs, htail⟩ := List.forall_mem_cons.mp low
    obtain ⟨own, blocks⟩ := deep_le.mp hs
    have rest {b out : List RawStmt} (run : uncheckStmts b = .ok out)
        (hb : CalleeKernel.listWeight b < CalleeKernel.stmtWeight s + CalleeKernel.listWeight ss) :
        (∀ t ∈ b, most R.root (t.flatMapDeep roots) ≤ n) →
          ∀ t ∈ out, most R.root (t.flatMapDeep roots) ≤ n := fun low => ih _ hb b out run low rfl
    clear ih low hs
    have pos := CalleeKernel.stmtWeight_pos s
    rw [uncheckStmts.eq_def] at run
    cases s <;> try cases ‹OFMode›
    all_goals first
      | (cases run; done)
      | (obtain ⟨s', head, run⟩ := bind_ok run
         obtain ⟨ss', tail, run⟩ := bind_ok run; cases run
         exact List.forall_mem_cons.mpr ⟨deep_le.mpr ⟨own_roots keep head own,
           RawStmt.mapExprsM_blocks _ _ s' head ▸ blocks⟩, rest tail (by omega) htail⟩)
      | (simp only [pure_bind] at run
         repeat' (obtain ⟨_, _, next⟩ := bind_ok run; clear run
                  have run := next; clear next)
         cases run
         refine List.forall_mem_cons.mpr ⟨deep_le.mpr ⟨Nat.zero_le _, ?_⟩,
           rest ‹uncheckStmts ss = .ok _› (by omega) htail⟩
         clear htail own
         simp only [CalleeKernel.stmtWeight, RawStmt.blocks, List.forall_mem_cons,
           List.not_mem_nil, false_implies, implies_true, and_true] at blocks rest ⊢
         repeat' apply And.intro
         all_goals first
           | exact rest ‹_› (by omega) blocks
           | exact rest ‹_› (by omega) blocks.1
           | exact rest ‹_› (by omega) blocks.2
           | exact rest ‹_› (by omega) blocks.2.1
           | exact rest ‹_› (by omega) blocks.2.2
           | exact rest ‹_› (by omega) blocks.2.2.1
           | exact rest ‹_› (by omega) blocks.2.2.2)

end Roots

/-! ## `unchecked` -/

variable {c k : ElabScope → String → Nat}

/-- The rewrite of an expression does not raise its charge, at either component. -/
theorem uncheck_scheme (c k : String → Nat) (p : Part) (a b : RawExpr) (run : a.uncheck = .ok b) :
    exprPotential (scheme c k p).w b ≤ exprPotential (scheme c k p).w a := by
  cases p
  · exact LoopPaymentCharges.uncheck_cost a b run
  · exact StatementCodings.uncheck_le (StatementCodings.count_conditions c) a b run

/-- **From `unchecked { … }` to its rewritten statements**, at any charges of calls and heads that
the reader keeps, for both components. -/
theorem unchecked (kept : Kept fun sc => scheme (c sc) (k sc) p) (ss body : List RawStmt)
    (sc : ElabScope) (run : uncheckStmts ss = .ok body) : ∀ t ∈ body,
      value (fun sc => scheme (c sc) (k sc) p) (.stmt t) {sc with unchecked := true, top := false} ≤
        value (fun sc => scheme (c sc) (k sc) p) (.stmt (.unchecked ss)) sc := by
  intro t ht
  obtain ⟨exprs, root⟩ := statement_le_iff.mp (Nat.le_refl
    (value (fun sc => scheme (c sc) (k sc) p) (.stmt (.unchecked ss)) sc))
  have same := kept.unchecked sc
  simp only at same
  have count : stmtCount t ≤ stmtCount (.unchecked ss) :=
    Nat.le_trans (mem_le ht).1 (Nat.le_of_eq (uncheckStmts_loopCount ss body run))
  have roots := uncheckStmts_roots (uncheck_scheme (c sc) (k sc) p) ss body run
    (fun s hs => (deep_le.mp (Nat.le_refl (most (scheme (c sc) (k sc) p).root
      ((RawStmt.unchecked ss).flatMapDeep roots)))).2 ss (.head _) s hs) t ht
  refine statement_le_iff.mpr ?_
  simp only [same]
  refine ⟨Nat.le_trans ?_ exprs,
    Nat.le_trans (Nat.add_le_add roots (Nat.mul_le_mul_left _ count)) root⟩
  cases p with
  | payment =>
    have := StatementLexLift.stays_nat_iff.mp
      (LoopPaymentCharges.unchecked_stays (u := c sc) ss body sc run t ht)
    simpa only [scheme, Nat.one_mul] using this
  | leading =>
    exact Nat.add_le_add (peaks_le.mp (StatementCodings.uncheckStmts_peaks
      (StatementCodings.count_conditions (c sc)) ss body run) t ht) (Nat.mul_le_mul_left _ count)

/-! ## The five together -/

/-- **No structural child has a larger value**, at the readers and under the guards of
`StmtBoundsV2`. -/
structure Structural (q : Call → ElabScope → Nat) : Prop where
  block : ∀ ss sc, ∀ t ∈ ss, q (.stmt t) {sc with top := false} ≤ q (.stmt (.block ss)) sc
  branch : ∀ c t e sc, ∀ s, s ∈ t ∨ s ∈ e →
    q (.stmt s) {sc with top := false} ≤ q (.stmt (.ite c t e)) sc
  body : ∀ a c ss sc, ∀ t ∈ ss, q (.stmt t) {sc with top := false} ≤ q (.stmt (.loop a c ss)) sc
  checked : ∀ o ss sc, sc.overflow = none ∨ sc.overflow = some o → ∀ t ∈ ss,
    q (.stmt t) {sc with overflow := some o, top := false} ≤ q (.stmt (.checked o ss)) sc
  unchecked : ∀ ss body sc, uncheckStmts ss = .ok body → ∀ t ∈ body,
    q (.stmt t) {sc with unchecked := true, top := false} ≤ q (.stmt (.unchecked ss)) sc

/-- The five at any charges of calls and heads that the readers keep. -/
theorem structural (kept : Kept fun sc => scheme (c sc) (k sc) p) :
    Structural (value fun sc => scheme (c sc) (k sc) p) :=
  ⟨block kept, branch kept, body kept, fun o ss sc _ => checked kept o ss sc, unchecked kept⟩

/-- **The leading count and the payment, each with its reserve at `#callValue`, do not rise at a
structural child.** -/
theorem reserved : Structural (value leading) ∧ Structural (value payment) :=
  ⟨structural (kept_funs (K := fun _ => False) lead_funs).1,
    structural (kept_funs (K := fun _ => False) fun _ _ _ => rfl).1⟩

/-- **The same at the raised forms**, which reserve at every head and at the calls of `K`. -/
theorem raised_reserved (K : String → Prop) :
    Structural (value (raised K 1 LeadingCount.lead .leading)) ∧
    Structural (value (raised K 3 (fun _ => sliced hoistWeights.call) .payment)) :=
  ⟨structural (kept_funs lead_funs).2, structural (kept_funs fun _ _ _ => rfl).2⟩

-- The rewrite succeeds on call statements, one of them a call of `#callValue` in a loop.
#guard uncheckStmts [.call (.field (.name "x") "g") [.binop .add (.name "a") (.name "b")],
    .whileLoop {} (.bool true) [.call (.name callValueName) [.name "f"]]] matches
  .ok [.call (.field (.name "x") "g") [.binop .addW (.name "a") (.name "b")],
    .whileLoop _ (.bool true) [.call (.name "#callValue") [.name "f"]]]

/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementStructuralReserve.uncheckStmts_roots' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms uncheckStmts_roots
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementStructuralReserve.unchecked' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms unchecked
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementStructuralReserve.reserved' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms reserved
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementStructuralReserve.raised_reserved' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms raised_reserved

end Solidity.ElabKnotLaws.RankClosed.StatementStructuralReserve

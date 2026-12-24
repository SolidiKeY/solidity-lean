import Solidity.Correctness.Elab.KnotStable.RankPotential.Weight

/-! The charge of a statement: its structural size and the maximum charge of the
expression roots at any depth, `statementCallExprs` of `ElabV3`. Neither a child
nor the wrapping rewrite of `unchecked` raises it. -/
namespace Solidity.ElabKnotLaws.RankPotential
open Semantics

/-- The charge of a statement. -/
def stmtCharge (C : Contract) (sc : ElabScope) (charge : Bool) (s : RawStmt) : Nat :=
  roots C sc charge (s.flatMapDeep ElabV3.statementCallExprs) + CalleeKernel.stmtWeight s

variable {C : Contract} {sc : ElabScope} {charge : Bool}

/-- A statement of a block costs less than the statement holding the block. -/
theorem stmtCharge_child {s t : RawStmt} {b : List RawStmt} (hb : b ∈ s.blocks) (ht : t ∈ b) :
    stmtCharge C sc charge t < stmtCharge C sc charge s := by
  have roots : roots C sc charge (t.flatMapDeep ElabV3.statementCallExprs) ≤
      roots C sc charge (s.flatMapDeep ElabV3.statementCallExprs) :=
    roots_le.mpr fun e he => root_le_roots (by
      rw [RawStmt.flatMapDeep_eq _ s]
      exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr
        ⟨b, hb, List.mem_flatMap.mpr ⟨t, ht, he⟩⟩)))
  have := (ElabV2.mem_le ht).2.2
  have := (ElabV2.block_le hb).2.2
  unfold stmtCharge
  omega

/-- A statement costs more than each of its own expression roots. -/
theorem root_lt_stmtCharge {s : RawStmt} {e : RawExpr} (h : e ∈ ElabV3.statementCallExprs s) :
    root C sc charge e < stmtCharge C sc charge s := by
  have := root_le_roots (C := C) (sc := sc) (charge := charge)
    (show e ∈ s.flatMapDeep ElabV3.statementCallExprs by
      rw [RawStmt.flatMapDeep_eq]; exact List.mem_append_left _ h)
  have := CalleeKernel.stmtWeight_pos s
  unfold stmtCharge
  omega

/-- The roots of a list of statements, at any depth. -/
private abbrev all (C : Contract) (sc : ElabScope) (charge : Bool) (ss : List RawStmt) : Nat :=
  roots C sc charge (ss.flatMap (RawStmt.flatMapDeep ElabV3.statementCallExprs))

private theorem exprs_roots (es out : List RawExpr) (h : es.mapM RawExpr.uncheck = .ok out) :
    roots C sc charge out ≤ roots C sc charge es ∧ weights C out ≤ weights C es := by
  induction es generalizing out with
  | nil => cases h; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | cons e es ih =>
    simp only [List.mapM_cons] at h
    obtain ⟨a, ha, h⟩ := bind_ok h
    obtain ⟨as, hs, h⟩ := bind_ok h
    cases h
    have := uncheck_root (C := C) (sc := sc) (charge := charge) e a ha
    have := uncheck_weight (C := C) e a ha
    have := ih as hs
    simp only [roots, weights]
    omega

private theorem option_roots (e : Option RawExpr) (out : Option RawExpr)
    (h : e.mapM RawExpr.uncheck = .ok out) :
    roots C sc charge out.toList ≤ roots C sc charge e.toList := by
  cases e with
  | none => cases h; exact Nat.le_refl _
  | some e =>
    cases he : e.uncheck with
    | error err => simp only [Option.mapM, he, Functor.map, Except.map] at h; cases h
    | ok b =>
      simp only [Option.mapM, he, Functor.map, Except.map] at h
      cases h
      have := uncheck_root (C := C) (sc := sc) (charge := charge) e b he
      simpa [roots] using this

private theorem targets_roots (ts out : List (Option RawExpr))
    (h : ts.mapM (fun t => t.mapM RawExpr.uncheck) = .ok out) :
    roots C sc charge (out.filterMap id) ≤ roots C sc charge (ts.filterMap id) := by
  induction ts generalizing out with
  | nil => cases h; exact Nat.le_refl _
  | cons t ts ih =>
    simp only [List.mapM_cons] at h
    obtain ⟨a, ha, h⟩ := bind_ok h
    obtain ⟨as, hs, h⟩ := bind_ok h
    cases h
    have := option_roots (C := C) (sc := sc) (charge := charge) t a ha
    have := ih as hs
    cases a <;> cases t <;>
      simp only [List.filterMap_cons, id, Option.toList, roots] at * <;> omega

/-- A named call statement keeps its callee, so its call root is rewritten in place. -/
private theorem call_roots (f f' : RawExpr) (as as' : List RawExpr) (hf : f.uncheck = .ok f')
    (hs : as.mapM RawExpr.uncheck = .ok as') :
    roots C sc charge (ElabV3.statementCallExprs (.call f' as')) ≤
      roots C sc charge (ElabV3.statementCallExprs (.call f as)) := by
  have head := uncheck_root (C := C) (sc := sc) (charge := charge) f f' hf
  have args := (exprs_roots (C := C) (sc := sc) (charge := charge) as as' hs).1
  by_cases named : ∃ g, f' = .name g
  · obtain ⟨g, rfl⟩ := named
    cases ElabV3.uncheck_name_of_output f g hf
    have := root_call (C := C) (sc := sc) (charge := charge) (g := g) (uncheck_args as as' hs)
    simp only [ElabV3.statementCallExprs, RawStmt.exprs, roots]
    omega
  · have : ElabV3.statementCallExprs (.call f' as') = f' :: as' := by
      cases f' <;> first | rfl | exact absurd ⟨_, rfl⟩ named
    have sub : roots C sc charge (f :: as) ≤
        roots C sc charge (ElabV3.statementCallExprs (.call f as)) := by
      cases f <;> simp only [ElabV3.statementCallExprs, RawStmt.exprs, roots] <;> omega
    rw [this]
    simp only [roots] at sub ⊢
    omega

/-- The roots of one statement, at any depth. -/
private abbrev one (C : Contract) (sc : ElabScope) (charge : Bool) (s : RawStmt) : Nat :=
  roots C sc charge (s.flatMapDeep ElabV3.statementCallExprs)

attribute [local irreducible] RawExpr.uncheck

private theorem max_mono {a b a' b' : Nat} (ha : a ≤ a') (hb : b ≤ b') :
    max a b ≤ max a' b' := by omega

/-- Read the stages of a successful rewrite, then compare the roots they keep.
`rest` bounds the rewrite of a shorter list. -/
local macro "compare_roots " h:ident rest:term : tactic => `(tactic| (
  repeat' (
    obtain ⟨_, hx, next⟩ := bind_ok $h
    clear $h
    have $h := next
    clear next
    first
      | (have := $rest hx; clear hx)
      | (have := uncheck_root (C := C) (sc := sc) (charge := charge) _ _ hx; clear hx)
      | (have := (exprs_roots (C := C) (sc := sc) (charge := charge) _ _ hx).1; clear hx)
      | (have := option_roots (C := C) (sc := sc) (charge := charge) _ _ hx; clear hx)
      | (have := targets_roots (C := C) (sc := sc) (charge := charge) _ _ hx; clear hx))
  cases $h:ident
  simp only [one, all, List.flatMap_cons, RawStmt.flatMapDeep, List.append_nil, roots_append, RawLoopSpec.exprs,
    ElabV3.statementCallExprs, RawStmt.exprs, roots]
  repeat' with_reducible first | assumption | exact Nat.le_refl _ | apply max_mono))

/-- Rewriting a statement without blocks. -/
private theorem leaf_roots {s out : RawStmt} (h : s.mapExprsM RawExpr.uncheck = .ok out)
    (leaf : s.blocks = []) : one C sc charge out ≤ one C sc charge s := by
  cases s
  case call f as =>
    obtain ⟨f', hf, h⟩ := bind_ok h
    obtain ⟨as', ha, h⟩ := bind_ok h
    cases h
    simpa only [one, RawStmt.flatMapDeep, List.append_nil] using call_roots f f' as as' hf ha
  case send T x r a full => cases T <;> compare_roots h (Nat.le_refl _)
  all_goals first | (cases leaf; done) | compare_roots h (Nat.le_refl _)

/-- The literal `1` of a rewritten `l++` costs no more than `l`. -/
private theorem root_num_le (n : Nat) (e : RawExpr) :
    root C sc charge (.num n) ≤ root C sc charge e := by
  cases charge with
  | false => exact Nat.le_refl _
  | true =>
    have := weight_pos (C := C) e
    unfold root
    simp only [if_true, weight]
    split <;> (try split) <;> omega

private theorem uncheck_all (n : Nat) : ∀ ss, CalleeKernel.listWeight ss = n → ∀ out,
    uncheckStmts ss = .ok out → all C sc charge out ≤ all C sc charge ss := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rintro (_ | ⟨s, ss⟩) rfl out h
    · rw [uncheckStmts.eq_def] at h; cases h; exact Nat.le_refl _
    have rest {b out : List RawStmt} (h : uncheckStmts b = .ok out)
        (hb : CalleeKernel.listWeight b < CalleeKernel.stmtWeight s + CalleeKernel.listWeight ss) :
        all C sc charge out ≤ all C sc charge b := ih _ hb b rfl out h
    clear ih
    have pos := CalleeKernel.stmtWeight_pos s
    have tail {s' : RawStmt} (ht : (uncheckStmts ss >>= fun ss' => pure (s' :: ss')) = .ok out)
        (head : one C sc charge s' ≤ one C sc charge s) :
        all C sc charge out ≤ all C sc charge (s :: ss) := by
      obtain ⟨ss', hs, h⟩ := bind_ok ht
      cases h
      have := rest hs (by omega)
      simp only [all, one, List.flatMap_cons, roots_append] at *
      omega
    rw [uncheckStmts.eq_def] at h
    cases s
    case assignIncDec => cases h
    case incDec op l =>
      simp only [pure_bind] at h
      obtain ⟨l', hl, h⟩ := bind_ok h
      have := uncheck_root (C := C) (sc := sc) (charge := charge) l l' hl
      have := root_num_le (C := C) (sc := sc) (charge := charge) 1 l
      refine tail h ?_
      simp only [one, RawStmt.flatMapDeep, ElabV3.statementCallExprs, RawStmt.exprs, roots,
        List.append_nil]
      omega
    case checked o b =>
      cases o
      · cases h
      · simp only [pure_bind] at h
        clear tail
        compare_roots h (fun h => rest h (by simp only [CalleeKernel.stmtWeight]; omega))
    case opAssign | pushOpAssign | pushIncDec | ite | unchecked | block | tryCall | whileLoop |
        doWhile | loop | forLoop =>
      simp only [pure_bind] at h
      clear tail
      compare_roots h (fun h => rest h (by simp only [CalleeKernel.stmtWeight] at *; omega))
    all_goals
      obtain ⟨s', hs, h⟩ := bind_ok h
      exact tail h (leaf_roots hs rfl)

/-- The wrapping rewrite of `unchecked` never raises the charge of a statement. -/
theorem stmtCharge_uncheck {ss body : List RawStmt} (h : uncheckStmts ss = .ok body)
    {t : RawStmt} (ht : t ∈ body) :
    stmtCharge C sc charge t < stmtCharge C sc charge (.unchecked ss) := by
  have weight := uncheckStmts_weight ss body h
  have roots : all C sc charge body ≤ all C sc charge ss := uncheck_all _ ss rfl body h
  have child := stmtCharge_child (C := C) (sc := sc) (charge := charge)
    (s := .unchecked body) List.mem_cons_self ht
  simp only [stmtCharge, RawStmt.flatMapDeep, ElabV3.statementCallExprs, RawStmt.exprs,
    List.nil_append, CalleeKernel.stmtWeight, all] at child roots ⊢
  omega

end Solidity.ElabKnotLaws.RankPotential

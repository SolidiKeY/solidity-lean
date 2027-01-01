import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryTryPaid
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryTryRoom
import Solidity.Correctness.Elab.KnotStable.RankClosed.RaisedStatementStructural

/-!
# Declared try roots through an unchecked rewrite

`declared_rewritten` keeps the original declaration lookup and relates the arguments
of each rewritten root to its source. `unchecked_roots` uses that relation through
nested blocks, including the four clauses of a try. `structural` supplies the rewrite
premise for the paid entry value. `final_unchecked` uses the scoped entry comparisons
and the separate room bound at the declared-root choice of the repaired rank.
-/

namespace Solidity.ElabKnotLaws.RankClosed.EntryTryUnchecked
open Semantics ElabV2 ElabAgree
open DispatchReserve (Scheme Part scheme)
open EntryTryPaid (declaredRoots)
open EntryStatementValue (valueAt entryValue unchecked_paid transfer)
open StatementStructuralReserve (Kept Structural)
open RaisedStatementStructural (Unchecks Rewritten roots_rewritten scheme_keeps unchecked_charge)
open LoopCodings (most most_le)
open RankPotential (bind_ok)
open StatementLexLift (rel_iff)
open FreshCallValue (refined)

section Rewrite
attribute [local irreducible] RawExpr.uncheck

local macro "finish_rewrite " h:ident : tactic => `(tactic| (
  try simp only [pure_bind] at $h:ident
  repeat' (obtain ⟨_, _, next⟩ := bind_ok $h:ident; clear $h; have $h := next; clear next)
  cases $h:ident))

/-- Each rewritten root keeps its head and takes the rewritten arguments of a source root
selected with the same declarations. -/
theorem declared_rewritten (funs : List (Name × FunDecl)) : Rewritten (declaredRoots funs) := by
  intro s s' rewrite
  have run := rewrite
  unfold Unchecks at run
  rw [uncheckStmts.eq_def] at run
  cases s <;> try cases ‹OFMode›
  case call e as =>
    obtain ⟨_, head, run⟩ := bind_ok run
    finish_rewrite run
    finish_rewrite head
    simpa only [declaredRoots, SelfCallHeads.rootsV2, SelfCallHeads.selfRoots, List.append_nil]
      using roots_rewritten _ _ rewrite
  case tryCall e g as rets ok err code pnc other =>
    obtain ⟨_, _, run⟩ := bind_ok run
    obtain ⟨as', args, run⟩ := bind_ok run
    finish_rewrite run
    by_cases declared : funs.any (·.1 == g) = true
    · simp only [declaredRoots, declared, if_true]
      exact fun x hx => ⟨g, as, as', .head _, List.mem_singleton.mp hx, args⟩
    · simp only [declaredRoots, declared]
      exact nofun
  case send ty lhs recv amt allGas =>
    obtain ⟨_, head, run⟩ := bind_ok run
    finish_rewrite run
    simp only [RawStmt.mapExprsM] at head
    obtain ⟨_, _, head⟩ := bind_ok head
    obtain ⟨_, _, head⟩ := bind_ok head
    obtain ⟨amt', ha, head⟩ := bind_ok head
    cases head
    cases allGas
    · exact nofun
    · intro x hx
      exact ⟨"receive", [amt], [amt'], .head _, List.mem_singleton.mp hx, by
        rw [List.mapM_cons, ha] <;> rfl⟩
  all_goals first
    | (cases run; done)
    | (obtain ⟨_, head, run⟩ := bind_ok run
       finish_rewrite run
       simp only [RawStmt.mapExprsM] at head
       finish_rewrite head
       exact nofun)
    | (finish_rewrite run; exact nofun)

end Rewrite

variable {S : ElabScope → Scheme} {c h : ElabScope → String → Nat} {p : Part}
  {ss body : List RawStmt} {sc : ElabScope}

/-- The root charge at the child scope does not exceed the parent's root charge, including
roots found in any nested clause of the rewritten child. -/
theorem unchecked_roots (shape : S = fun s => scheme (c s) (h s) p) (kept : Kept S)
    (run : uncheckStmts ss = .ok body) : ∀ t ∈ body,
    most (S {sc with unchecked := true, top := false}).root (t.flatMapDeep (declaredRoots sc.funs)) ≤
      most (S sc).root ((RawStmt.unchecked ss).flatMapDeep (declaredRoots sc.funs)) := by
  simp only [kept.unchecked sc]
  have keep : RaisedStatementStructural.Keeps (S sc) := (congrFun shape sc).symm ▸ scheme_keeps (c sc) (h sc) p
  refine RaisedStatementStructural.uncheck_roots ((declared_rewritten sc.funs).keeps keep.expr)
    run (fun s hs => most_le.mpr fun e he => ?_)
  apply most_le.mp (Nat.le_refl _) e
  rw [RawStmt.flatMapDeep_eq]
  exact List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨ss, .head _, List.mem_flatMap.mpr ⟨s, hs, he⟩⟩)

/-- The rewrite premise of `EntryTryPaid.structural` at a fixed declaration lookup. -/
theorem unchecked_value (funs : List (Name × FunDecl))
    (shape : S = fun s => scheme (c s) (h s) p) (kept : Kept S)
    (run : uncheckStmts ss = .ok body) : ∀ t ∈ body,
    valueAt (declaredRoots funs) S (.stmt t) {sc with unchecked := true, top := false} ≤
      valueAt (declaredRoots funs) S (.stmt (.unchecked ss)) sc := by
  have keep : RaisedStatementStructural.Keeps (S sc) := (congrFun shape sc).symm ▸ scheme_keeps (c sc) (h sc) p
  simpa only [valueAt, kept.unchecked sc, RaisedStatementStructural.charge] using
    unchecked_charge keep ((declared_rewritten funs).keeps keep.expr) run

theorem structural (funs : List (Name × FunDecl))
    (shape : S = fun s => scheme (c s) (h s) p) (kept : Kept S) :
    Structural (entryValue (declaredRoots funs) S) :=
  EntryTryPaid.structural shape kept fun _ _ _ run => unchecked_value funs shape kept run

/-- The entry value pays the declared roots and the error roots at the production readers. -/
theorem unchecked (shape : S = fun s => scheme (c s) (h s) p) (kept : Kept S)
    (run : uncheckStmts ss = .ok body) : ∀ t ∈ body,
    entryValue (declaredRoots ({sc with unchecked := true, top := false} : ElabScope).funs)
        S (.stmt t) {sc with unchecked := true, top := false} ≤
      entryValue (declaredRoots sc.funs) S (.stmt (.unchecked ss)) sc :=
  fun t ht => transfer.1 (unchecked_paid run S (congrFun shape sc) (kept.unchecked sc) t ht)
    (unchecked_value sc.funs shape kept run t ht)

/-- The repaired rank with declared roots strictly drops on a reached unchecked child. -/
theorem final_unchecked (C : Contract) (ss body : List RawStmt) (sc : ElabScope)
    (run : uncheckStmts ss = .ok body) :
    let rank := EntryTryRoom.rank
      (fun i s => entryValue (declaredRoots s.funs) EntryRank.leading i s)
      (fun i s => entryValue (declaredRoots s.funs) RaisedEntry.payment i s)
      EntryRank.leading (EntryTryRoom.raw C) (refined C)
    ∀ t ∈ body, WellFoundedRelation.rel
      (rank (.stmt t) {sc with unchecked := true, top := false})
      (rank (.stmt (.unchecked ss)) sc) := by
  intro rank t ht
  apply EntryTryRoom.lift
  · exact rel_iff.mpr (.of_stays (NestedOrdinaryOutside.stays_pair_iff.mpr (.inr
      ⟨unchecked rfl EntryRank.kept.1 run t ht, unchecked rfl EntryRank.kept.2 run t ht⟩))
      ((RefinedPotential.refined_scopeBounds C).1.unchecked ss body sc run t ht))
  · exact StatementStructuralReserve.unchecked EntryRank.kept.1 ss body sc run t ht
  · exact EntryTryRoom.unchecked_deep (EntryTryRoom.raw_keeps C) ss body run t ht

/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryTryUnchecked.declared_rewritten' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms declared_rewritten
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryTryUnchecked.unchecked_roots' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms unchecked_roots
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryTryUnchecked.structural' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms structural
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryTryUnchecked.unchecked' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms unchecked
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryTryUnchecked.final_unchecked' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms final_unchecked

end Solidity.ElabKnotLaws.RankClosed.EntryTryUnchecked

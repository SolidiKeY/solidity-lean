import Solidity.Correctness.Elab.KnotStable.RankClosed.AnyHoistV2
import Solidity.Correctness.Elab.KnotStable.StmtDecreases.Tuple

/-! Given the caller's comparisons for generated statements at the original
reader, literal tuple assignment and declaration have selected decrease in the
general order. Both forms use the tuple component certificate after statement
preprocessing. A declaration
first issues the uninitialized locals. The shared `WithinV2` input is unused here
because statement preparation leaves the tuple to its final arm. -/

namespace Solidity.ElabKnotLaws.RankClosed.StatementLiteralTuples

open Semantics ElabV2 ElabAgree StmtDecreases
open StmtArmConditional (StmtSelectedDecreasesAt)
open AnyHoistV2 (WithinV2)

private theorem orderedTuple {funs : List (Name × FunDecl)} {es : List RawExpr} {e : RawExpr}
    (h : RawExpr.orderNamed funs (.tuple es) = .ok e) : ∃ es', e = .tuple es' := by
  obtain ⟨n, fuel⟩ : ∃ n, RawExpr.mapMSlack + (RawExpr.tuple es).fuel = n + 1 :=
    ⟨_, (Nat.sub_add_cancel (by simp only [RawExpr.mapMSlack]; omega)).symm⟩
  unfold RawExpr.orderNamed RawExpr.mapM at h
  rw [fuel, RawExpr.mapMFuel_succ] at h
  obtain ⟨_, first, h⟩ := bind_ok h
  cases first
  obtain ⟨es', _, eq⟩ := bind_ok h
  cases eq
  exact ⟨es', rfl⟩

private abbrev declarations (vs : List (Option (RawTy × String))) : List RawStmt :=
  vs.filterMap fun v => v.map fun (T, x) => .decl T x none

private abbrev targets (vs : List (Option (RawTy × String))) : List (Option RawExpr) :=
  vs.map fun v => v.map fun (_, x) => .name x

private def readsCheck (rhs : RawExpr) (vs : List (RawTy × String)) : ElabM PUnit :=
  forIn vs PUnit.unit fun (_, x) _ => do
    if rhs.mentions x then throw s!"{rhs.toStr} reads {x}, which the tuple declares"
    pure (.yield PUnit.unit)

private theorem noReads (rhs : RawExpr) (vs : List (RawTy × String)) (sc st memo)
    (run : readsCheck rhs vs sc st memo = .ok ((PUnit.unit, st'), memo')) :
    ∀ v ∈ vs, rhs.mentions v.2 = false := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    obtain ⟨T, x⟩ := v
    unfold readsCheck at run
    rw [List.forIn_cons] at run
    cases off : rhs.mentions x
    · simp only [off, Bool.false_eq_true, if_false, pure_bind] at run
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact off
      · exact ih run v hv
    · simp only [off, if_true] at run
      cases run

variable {C : Contract} {R : RawExpr → RawExpr → Prop}
  {α : Type} [WellFoundedRelation α]
  {p : Call → ElabScope → α}

private theorem underSame {s t : RawStmt} {sc st memo}
    (h : WellFoundedRelation.rel (p (.stmt t) sc) (p (.stmt s) sc)) :
    Under C p s sc ⟨.stmt t, sc, st, memo⟩ :=
  Prod.Lex.right _ h

variable [FreshNames] [DecidableRel (WellFoundedRelation.rel (α := α))]

private theorem componentsBelow {k : DecodeKnot C} {B : DecodeSite → Prop}
    (ts : List (Option RawExpr)) (es : List RawExpr) (direct : Bool) (sc st memo)
    (low : es.length = ts.length → ∀ s, Component direct ts es s →
      ∀ st memo, B ⟨.stmt s, sc, st, memo⟩) :
    Below C k B (fun K => (callBodyRec C K).elabTuple ts (.tuple es) direct) sc st memo := by
  by_cases len : es.length = ts.length
  · exact tuple_literal ts es direct sc st memo (low len)
  · change Below C k B
      (fun K => elabTupleWith C (callBodyRec C K) (ElabRefine.prodOf K) ts (.tuple es) direct)
        sc st memo
    unfold elabTupleWith
    tuple_checks
    refine .ite (fun h => ?_) fun _ => .refused _ _ _ _ _
    exact (len (by simpa only [beq_iff_eq] using h)).elim

local macro "literal_stage" : tactic => `(tactic|
  first
  | exact Below.const _ _ _ _
  | exact Below.refused _ _ _ _ _
  | refine Below.known rfl ?_
  | (refine Below.ite (fun test => ?_) (fun test => ?_) <;> try (cases test; done)))


/-- A literal tuple assignment has selected decrease given the caller's
`component` comparison for the prepared tuple at the original reader with
matching arity. The components cover captures, writes, and evaluation of
impure values in omitted slots. -/
theorem tupleAssign (ts : List (Option RawExpr)) (es : List RawExpr) (sc st memo)
    (_out : WithinV2 C R p)
    (component : ∀ ts' es', Prepared C sc st.1 (.tupleAssign ts (.tuple es)) (.tupleAssign ts' (.tuple es')) →
      es'.length = ts'.length → ∀ s, Component false ts' es' s →
        WellFoundedRelation.rel (p (.stmt s) sc) (p (.stmt (.tupleAssign ts (.tuple es))) sc)) :
    StmtSelectedDecreasesAt C p (.tupleAssign ts (.tuple es)) sc st memo := by
  change Below C _ (Under C p (.tupleAssign ts (.tuple es)) sc) _ sc st memo
  refine .transfer (fun K => elabStmtPClosedWith_fallback _ _ _ _ (by simp) rfl _ _) ?_
  unfold elabStmtPWith
  repeat' literal_stage
  recorded_pass ordered
  obtain ⟨_, _, rhs⟩ := bind_ok ordered
  obtain ⟨_, h, eq⟩ := bind_ok rhs
  obtain ⟨_, rfl⟩ := orderedTuple h
  cases eq
  repeat' literal_stage
  recorded_pass typed
  obtain ⟨_, _, rhs⟩ := bind_ok typed
  rw [fnPure_tuple] at rhs
  obtain ⟨_, r, eq⟩ := bind_ok rhs
  obtain ⟨_, _, eq'⟩ := bind_ok r
  cases eq'; cases eq
  repeat' literal_stage
  recorded_pass bytes
  unfold bytesStmt at bytes
  obtain ⟨_, mapped, eq⟩ := bind_ok bytes
  obtain ⟨_, _, rhs⟩ := bind_ok mapped
  rw [bytesPure_tuple] at rhs
  obtain ⟨_, r, eq'⟩ := bind_ok rhs
  obtain ⟨_, _, eq''⟩ := bind_ok r
  cases eq''; cases eq'; cases eq
  repeat' literal_stage
  all_goals
    refine Below.bind (Below.const _ _ _ _) fun _ _ _ run => ?_
    refine have same := keeps_use run ?_; ?_
    · first | exact keeps_pure _ | refine keeps_loop _ ?_ _ _
      intro ⟨target, value⟩ checked
      cases target <;> simp only [pure_bind]
      · exact keeps_pure _
      · split
        · exact keeps_bind (keeps_lift _) fun _ => keeps_pure _
        · exact keeps_pure _
    cases same; clear run
    repeat refine Below.known rfl ?_
    refine Below.bind (.const _ _ _ _) fun _ _ _ run => ?_
    refine have same := keeps_use run ?_; ?_
    · apply keeps_loop
      rintro ⟨e, base⟩ _
      dsimp only
      split
      · exact keeps_bind (keeps_throw _) fun _ => keeps_pure _
      · exact keeps_bind (keeps_pure _) fun _ => keeps_pure _
    cases same; clear run
    repeat refine Below.known rfl ?_
    recorded_pass narrowed
    obtain ⟨_, _, rhs⟩ := bind_ok narrowed
    rw [(narrowPure_other C _ _).2.2.2.2.1, pure_bind] at rhs
    cases rhs
    have low := component _ _ ⟨_, _, _, ordered, typed, bytes, narrowed⟩
    refine Below.bind (.transfer (fun K => by rw [StmtConditional.statementPrepare_eq]; rfl)
      (.const (pure ([], _)) _ _ _)) fun _ _ _ run => ?_
    cases run
    repeat refine Below.known rfl ?_
    refine Below.bind (.transfer (fun K => by rw [StmtConditional.statementFinal_eq]) ?_)
      fun _ _ _ _ => .bind (.const _ _ _ _) fun _ _ _ _ => .const _ _ _ _
    exact (componentsBelow _ _ false _ _ _ fun len s hs _ _ => underSame (low len s hs))

/-- A literal tuple declaration has selected decrease given the caller's
`declare` and `component` comparisons at the original reader. Both comparisons
may use the check that the RHS reads no newly declared name. The component
comparison may also use matching arity and successful elaboration of the
uninitialized declarations. -/
theorem tupleDecl (vs : List (Option (RawTy × String))) (es : List RawExpr) (sc st memo)
    (_out : WithinV2 C R p)
    (declare : ∀ es', Prepared C sc st.1 (.tupleDecl vs (.tuple es)) (.tupleDecl vs (.tuple es')) →
      (∀ v ∈ vs.filterMap id, (RawExpr.tuple es').mentions v.2 = false) →
      ∀ s ∈ vs.filterMap (fun v => v.map fun (T, x) => RawStmt.decl T x none),
        WellFoundedRelation.rel (p (.stmt s) sc) (p (.stmt (.tupleDecl vs (.tuple es))) sc))
    (component : ∀ es', Prepared C sc st.1 (.tupleDecl vs (.tuple es)) (.tupleDecl vs (.tuple es')) →
      (∀ v ∈ vs.filterMap id, (RawExpr.tuple es').mentions v.2 = false) →
      (∃ start startMemo P finish finishMemo,
        (callBodyRec C (knotWith (ElabV3.weightedRank C p) C)).elabStmtsP
          (vs.filterMap fun v => v.map fun (T, x) => RawStmt.decl T x none)
          sc start startMemo = .ok ((P, finish), finishMemo)) →
      es'.length = vs.length →
      ∀ s, Component true (vs.map fun v => v.map fun (_, x) => .name x) es' s →
        WellFoundedRelation.rel (p (.stmt s) sc) (p (.stmt (.tupleDecl vs (.tuple es))) sc)) :
    StmtSelectedDecreasesAt C p (.tupleDecl vs (.tuple es)) sc st memo := by
  change Below C _ (Under C p (.tupleDecl vs (.tuple es)) sc) _ sc st memo
  refine .transfer (fun K => elabStmtPClosedWith_fallback _ _ _ _ (by simp) rfl _ _) ?_
  unfold elabStmtPWith
  repeat' literal_stage
  recorded_pass ordered
  obtain ⟨_, h, eq⟩ := bind_ok ordered
  obtain ⟨_, rfl⟩ := orderedTuple h
  cases eq
  repeat' literal_stage
  recorded_pass typed
  have typedShape := typed
  rw [RawStmt.mapExprsM, fnPure_tuple] at typedShape
  obtain ⟨_, r, eq⟩ := bind_ok typedShape
  obtain ⟨_, _, eq'⟩ := bind_ok r
  cases eq'; cases eq
  repeat' literal_stage
  recorded_pass bytes
  unfold bytesStmt at bytes
  obtain ⟨_, mapped, eq⟩ := bind_ok bytes
  rw [RawStmt.mapExprsM, bytesPure_tuple] at mapped
  obtain ⟨_, r, eq'⟩ := bind_ok mapped
  obtain ⟨_, _, eq''⟩ := bind_ok r
  cases eq''; cases eq'; cases eq
  repeat' literal_stage
  all_goals
    recorded_pass narrowed
    have narrowedShape := narrowed
    rw [RawStmt.mapExprsM, (narrowPure_other C _ _).2.2.2.2.1, pure_bind] at narrowedShape
    cases narrowedShape
    have prep : Prepared C sc st.1 (.tupleDecl vs (.tuple es)) (.tupleDecl vs (.tuple _)) :=
      ⟨_, _, _, ordered, typed, bytes, narrowed⟩
    refine Below.bind (.transfer (fun K => by rw [StmtConditional.statementPrepare_eq]; rfl)
      (.const (pure ([], _)) _ _ _)) fun _ _ _ run => ?_
    cases run
    repeat refine Below.known rfl ?_
    refine Below.bind (.transfer (fun K => by rw [StmtConditional.statementFinal_eq]) ?_)
      fun _ _ _ _ => .bind (.const _ _ _ _) fun _ _ _ _ => .const _ _ _ _
    unfold elabStmt1With
    refine Below.bind (Below.const (readsCheck _ (vs.filterMap id)) _ _ _) fun v _ _ run => ?_
    cases v
    have safe := noReads _ _ sc _ _ run
    refine Below.bind (stmts_below (declarations vs) _ _ _ fun s hs _ _ =>
      underSame (declare _ prep safe s hs)) fun _ _ _ prefixRun => ?_
    exact Below.bind (componentsBelow _ _ true _ _ _ fun len s hs _ _ =>
      have arity : _ = vs.length := by simpa only [targets, List.length_map] using len
      underSame (component _ prep safe ⟨_, _, _, _, _, prefixRun⟩ arity s hs))
      fun _ _ _ _ => .const _ _ _ _

/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementLiteralTuples.tupleAssign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms tupleAssign
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementLiteralTuples.tupleDecl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms tupleDecl

end Solidity.ElabKnotLaws.RankClosed.StatementLiteralTuples

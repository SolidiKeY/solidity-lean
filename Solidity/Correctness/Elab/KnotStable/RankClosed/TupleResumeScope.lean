import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementRequestSites

/-!
A counterexample to the universal scope comparison of resumed slice tuples.
The V2 relation records a callback in a failing prefix, then runs the resumed
producer from the original reader, state and memo. The wrapper is extensionally
equal to the resumed producer for every knot. The extra request is a
certificate site and the production constructor guard forbids it at this reader.

`ResumeScopedV2` records a comparison on one chosen certificate.
`ResumeDecreaseV2` requires the scope and potential comparisons on that
same certificate, and `resumeDecrease_iff_v2` connects it to the existing
input for either slice tuple arm.
-/
namespace Solidity.ElabKnotLaws.RankClosed.TupleResumeScope

open Semantics ElabV2 ElabAgree
open ElabAgree.StmtTraceExistence
open StatementRequestSites (ResumeScoped Resumed SliceTuple scopePart)
open StatementClosed (Lower)
open StatementSliceTuplesGeneralOrder (ResumeDecrease resumed)

variable [FreshNames]

omit [FreshNames] in
private theorem caughtPrefix {C : Contract} {β : Type}
    (k : DecodeKnot C) (F : DecodeKnot C → ElabM β) (i : Call) (sc : ElabScope) (st : ECtx × Nat)
    (memo : CallMemo) {sites}
    (trace : DecodeTraceV2 C k F sc st memo sites) :
    DecodeReachedV2 k F sc st memo ⟨i, sc, st, memo⟩ := by
  let G : DecodeKnot C → Call.Res C i → ElabM β :=
    fun _ _ => throw "discarded prefix"
  let discarded (K : DecodeKnot C) : ElabM β := K i >>= G K
  have call : DecodeTraceV2 C k (fun K => K i) sc st memo [⟨i, sc, st, memo⟩] :=
    .ofV1 (.call i sc st memo)
  have prefixTrace : ∃ err, DecodeTraceV2 C k discarded sc st memo [⟨i, sc, st, memo⟩] ∧
      discarded k sc st memo = .error err := by
    cases run : k i sc st memo with
    | error err => exact ⟨err, .bindError (G := G) call run, by
        change Except.bind (k i sc st memo) (fun _ => .error "discarded prefix") = _
        rw [run] <;> rfl⟩
    | ok out =>
      rcases out with ⟨⟨v, next⟩, nm⟩
      have suffix : DecodeTraceV2 C k (fun K => G K v) sc next nm [] :=
        .ofV1 (.constant _ sc next nm)
      refine ⟨"discarded prefix", ?_, ?_⟩
      · simpa only [List.append_nil] using DecodeTraceV2.bindOk (G := G) call run suffix
      · change Except.bind (k i sc st memo) (fun _ => .error "discarded prefix") = _
        rw [run] <;> rfl
  obtain ⟨err, traced, failed⟩ := prefixTrace
  have extra := DecodeTraceV2.catchError (H := fun K _ => F K) traced failed trace
  have eq : (fun K => tryCatch (discarded K) (fun _ => F K)) = F := by
    funext K r state m
    change Except.tryCatch (Except.bind (K i r state m) (fun _ => .error "discarded prefix"))
      (fun _ => F K r state m) = _
    cases K i r state m <;> rfl
  rw [eq] at extra
  exact ⟨_, extra, by simp⟩

private def entry : ElabScope := { top := false, funs := [] }
private def view : RawExpr := .call "#sliceDesc" [.name "data", .num 0, .num 0]
private def request : Call := .callRet "constructor" [] none 256 true true false false

/-- At the descriptor witness, both tuple forms admit the constructor request
in a V2 certificate, for any targets, tail arguments, and callback knot. -/
theorem resumed_at_constructor {C : Contract} (k : DecodeKnot C)
    {s tuple rest} (form : SliceTuple s tuple view rest) :
    Resumed C k request entry s entry := by
  let opened : SliceView × List RawStmt := (⟨"data", .num 0, .num 0⟩, [])
  let m : CallMemo := {}
  obtain ⟨sites, trace⟩ := knotF_stmt_trace_exists_v2 C k
    (resumed tuple rest opened.1) entry ([], 1) m
  refine ⟨⟨tuple, view, rest, ([], 0), m, opened, ([], 1), m, [], ([], 1), m,
    ([], 1), m, form, rfl, rfl, caughtPrefix k _ request entry ([], 1) m trace⟩, ?_⟩
  change ¬ WellFoundedRelation.rel (1, entry.unframedCount C, 0)
    (0, entry.unframedCount C, 0)
  intro h
  rcases Prod.lex_def.mp h with h | ⟨h, _⟩
  · exact Nat.not_lt_zero _ h
  · cases h

/-- At the same reader with `top = false`, the constructor flag raises the
first scope component from zero to one. The V2 relation admits this witness
after successful opening and prelude, for either tuple form. -/
theorem not_resumeScoped {C : Contract} (k : DecodeKnot C) : ¬ ResumeScoped C k := by
  intro comparison
  have eq := comparison _ _ _ _ (resumed_at_constructor k (.decl [] view [.tuple []]))
  have impossible := congrArg Prod.fst eq
  cases impossible

/-- At the sites of one chosen ABI continuation certificate, the scope part
strictly decreases or equals the scope part at the original statement reader. -/
structure ResumeScopedV2 (C : Contract) (k : DecodeKnot C) (s t : RawStmt)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) (sites : List DecodeSite) : Prop where
  trace : DecodeTraceV2 C k (fun K => knotF C K (.stmt t)) sc st memo sites
  scope : ∀ site ∈ sites,
    WellFoundedRelation.rel (scopePart C site.entry site.scope) (scopePart C (.stmt s) sc) ∨
      scopePart C site.entry site.scope = scopePart C (.stmt s) sc

section Potential
variable {α : Type} [WellFoundedRelation α] [DecidableRel (WellFoundedRelation.rel (α := α))]

/-- After the original opening and prelude runs succeed, use one chosen
certificate for both comparisons. The potential is needed at equal scope
parts, using the reader recorded at each site. -/
def ResumeDecreaseV2 (C : Contract) (p : Call → ElabScope → α)
    (tuple : RawExpr → RawStmt) (view : RawExpr) (rest : List RawExpr)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) : Prop :=
  let k := knotWith (ElabV3.weightedRank C p) C
  let s := tuple (.call "#sliceDecode" (view :: rest))
  ∀ opened mid mm, sliceDecodeOpen view sc st memo = .ok ((opened, mid), mm) →
    ∀ P next nm, (callBodyRec C k).elabStmtsP opened.2 sc mid mm = .ok ((P, next), nm) →
      ∃ sites, ResumeScopedV2 C k s (resumed tuple rest opened.1) sc next nm sites ∧
        ∀ site ∈ sites, scopePart C site.entry site.scope = scopePart C (.stmt s) sc →
          Lower p site.entry site.scope s sc

/-- The selected scope and potential comparisons give exactly the existing
resume input. This applies to arbitrary declaration and assignment targets
and uses the actual ABI continuation for each run. -/
theorem resumeDecrease_iff_v2 {C : Contract} {p : Call → ElabScope → α}
    {tuple : RawExpr → RawStmt} {view : RawExpr} {rest : List RawExpr}
    {sc : ElabScope} {st : ECtx × Nat} {memo : CallMemo} :
    ResumeDecrease C p tuple view rest sc st memo ↔
      ResumeDecreaseV2 C p tuple view rest sc st memo := by
  constructor
  · intro h opened mid mm opening P next nm prelude
    obtain ⟨sites, trace, lower⟩ := h opened mid mm opening P next nm prelude
    refine ⟨sites, ⟨trace, fun site mem => ?_⟩, ?_⟩
    · have low := lower site mem
      change Prod.Lex _ _ (scopePart C site.entry site.scope, _)
        (scopePart C (.stmt (tuple (.call "#sliceDecode" (view :: rest)))) sc, _) at low
      exact (Prod.lex_def.mp low).imp id And.left
    · intro ⟨i, reader, state, memo'⟩ mem same
      exact (StatementRequestSites.under_iff (st := state) (memo := memo') same).mp
        (lower _ mem)
  · intro h opened mid mm opening P next nm prelude
    obtain ⟨sites, scopedTrace, potential⟩ := h opened mid mm opening P next nm prelude
    refine ⟨sites, scopedTrace.trace, fun ⟨i, reader, state, memo'⟩ mem => ?_⟩
    rcases scopedTrace.scope _ mem with drop | same
    · exact .left _ _ drop
    · exact (StatementRequestSites.under_iff (st := state) (memo := memo') same).mpr
        (potential _ mem same)

end Potential

/-- info: 'Solidity.ElabKnotLaws.RankClosed.TupleResumeScope.resumed_at_constructor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms resumed_at_constructor

/-- info: 'Solidity.ElabKnotLaws.RankClosed.TupleResumeScope.not_resumeScoped' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms not_resumeScoped

/-- info: 'Solidity.ElabKnotLaws.RankClosed.TupleResumeScope.resumeDecrease_iff_v2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms resumeDecrease_iff_v2

end Solidity.ElabKnotLaws.RankClosed.TupleResumeScope

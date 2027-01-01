import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementRequestSites

/-!
A counterexample to the universal scope comparison of resumed slice tuples.
The V2 relation records a callback in a failing prefix, then runs the resumed
producer from the original reader, state and memo. The wrapper is extensionally
equal to the resumed producer for every knot. The extra request is a
certificate site and the production constructor guard forbids it at this reader.
-/
namespace Solidity.ElabKnotLaws.RankClosed.TupleResumeScope

open Semantics ElabV2 ElabAgree
open ElabAgree.StmtTraceExistence
open StatementRequestSites (ResumeScoped Resumed SliceTuple scopePart)
open StatementSliceTuplesGeneralOrder (resumed)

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

/-- info: 'Solidity.ElabKnotLaws.RankClosed.TupleResumeScope.resumed_at_constructor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms resumed_at_constructor

/-- info: 'Solidity.ElabKnotLaws.RankClosed.TupleResumeScope.not_resumeScoped' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms not_resumeScoped

end Solidity.ElabKnotLaws.RankClosed.TupleResumeScope

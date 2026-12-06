import Solidity.Correctness.Elab.KnotStable.StmtTraceExistence.Final

namespace Solidity.Examples.ElabTotal.StmtTraceExistence.Final
open Semantics ElabV2 ElabAgree ElabAgree.StmtTraceExistence

private def contract : Contract :=
  { vars := [], funs := [("f", { params := [], body := [] })] }
private def scope : ElabScope := { funs := contract.funs }
private def refusing : DecodeKnot contract := fun _ _ _ _ => .error "bottom"
private def advancing : DecodeKnot contract
  | .callRet .. => fun _ st memo => .ok ((([], none, []), (st.1, st.2 + 1)), memo)
  | _ => fun _ _ _ => .error "bottom"
private def producer (k : DecodeKnot contract) :=
  (callBodyRec contract k).trySelfBody "f" (Γ := []) [] []
/-- The actual final-arm helper catches a refused self-call and returns none. -/
private theorem refusing_result : producer refusing scope ([], 0) {} =
    .ok ((none, ([], 0)), {}) := by rfl
/-- A successful empty callback output also returns none, retaining its state. -/
private theorem advancing_result : producer advancing scope ([], 0) {} =
    .ok ((none, ([], 1)), {}) := by rfl

/-- A production helper reached by the final arm is outside the frozen trace
relation: catching a refused callback violates successful-run independence. -/
theorem selfBody_trace_impossible :
    ¬ ∃ sites, DecodeTrace contract refusing producer scope ([], 0) {} sites := by
  rintro ⟨sites, traced⟩
  have same := trace_error_success_agree traced (by intros; rfl) advancing _ refusing_result
  rw [refusing_result, advancing_result] at same
  cases same

-- Executable production controls, not proofs of the complete final arm:
-- its catchBinder? is partial, so these checks do not replace the theorem above.
private def finalCounter (k : DecodeKnot contract) : Option Nat :=
  match (callBodyRec contract k).elabStmt1
      (.tryCall (.num 0) "f" [] [] [] [] none [] []) scope ([], 0) {} with
  | .ok ((_, st), _) => some st.2
  | .error _ => none

#guard finalCounter refusing == some 0
#guard finalCounter advancing == some 1

/-- The additive interface constructs a production witness for the same
helper and refusing knot whose v1 trace was refuted above. -/
example : ∃ sites, DecodeTraceV2 contract refusing producer scope ([], 0) {} sites :=
  trySelfBody_trace_v2 contract refusing "f" [] [] [] scope ([], 0) {}

/-- A successful caught arm preserves its full returned state and memo and
has no handler callback in its trace. -/
example (C : Contract) (k : DecodeKnot C) (s t : RawStmt)
    (sc : ElabScope) (st next : ECtx × Nat) (memo nextMemo : CallMemo) (P : SProg C)
    (returned : k (.stmt s) sc st memo = .ok ((P, next), nextMemo)) :
    DecodeTraceV2 C k (fun K => tryCatch (K (.stmt s)) (fun _ => K (.stmt t)))
      sc st memo [⟨.stmt s, sc, st, memo⟩] :=
  .catchOk (.ofV1 (.call _ _ _ _)) returned

/-- Failure after a reader change is retained in order; the handler sees the
original reader, local state and memo, not the failed arm's modified inputs. -/
example (C : Contract) (k : DecodeKnot C) (s t : RawStmt)
    (sc : ElabScope) (st mid : ECtx × Nat) (memo midMemo : CallMemo)
    (reader : ElabScope → ElabScope) (err : String)
    (failed : k (.stmt s) (reader sc) mid midMemo = .error err) :
    DecodeTraceV2 C k
      (fun K => tryCatch
        ((fun _ _ _ => Except.ok (((), mid), midMemo) : ElabM Unit) >>=
          fun _ => withReader reader (K (.stmt s)))
        (fun _ => K (.stmt t))) sc st memo
      ([⟨.stmt s, reader sc, mid, midMemo⟩] ++ [⟨.stmt t, sc, st, memo⟩]) := by
  apply DecodeTraceV2.catchError
  · exact .bindOk (.ofV1 (.constant _ _ _ _)) rfl
      (.reader reader (.ofV1 (.call _ _ _ _)))
  · exact failed
  · exact .ofV1 (.call _ _ _ _)

#print axioms DecodeTraceV2.cut_run
#print axioms trySelfBody_trace_v2
#print axioms receiveSelfBody_trace_v2
#print axioms selfBody_trace_impossible

private def branchProbe : DecodeKnot contract
  | .stmt s => fun sc st memo =>
      if sc.top then .error "branch reader was not installed"
      else .ok (([], ([], match s with | .revert => st.2 + 1 | _ => st.2 * 2)), memo)
  | _ => fun _ _ _ => .error "unexpected callback"

/-- Both statement callbacks see the branch reader; addition then multiplication
records their order while their cleared local context is restored to the caller's. -/
example (sc : ElabScope) (Γ : ECtx) (n : Nat) (memo : CallMemo) :
    elabBranchWith contract (fun s => branchProbe (.stmt s)) [.revert, .brk]
      sc (Γ, n) memo = .ok (([], (Γ, (n + 1) * 2)), memo) := by rfl

#print axioms valueCall_trace_v2
#print axioms receiver_trace_v2
#print axioms forIn_trace_v2

/-- The three single-call production helpers all retain an actual callback
refusal, before projection, storage binding or constructor-result processing. -/
example :
    (∃ es, DecodeTraceV2 contract refusing
      (fun K => (callBodyRec contract K).elabCall "f" [] none 256 false) scope ([], 0) {} es) ∧
    (∃ es, DecodeTraceV2 contract refusing (fun K => (callBodyRec contract K).elabStorageCall
      "f" [] (.array (.prim .bool)) (fun _ _ => .error "unused")) scope ([], 0) {} es) ∧
    (∃ es, DecodeTraceV2 contract refusing
      (fun K => (callBodyRec contract K).elabCtor []) scope ([], 0) {} es) ∧
    (callBodyRec contract refusing).elabCall "f" [] none 256 false scope ([], 0) {} = .error "bottom" ∧
    (callBodyRec contract refusing).elabStorageCall "f" [] (.array (.prim .bool))
      (fun _ _ => .error "unused") scope ([], 0) {} = .error "bottom" ∧
    (callBodyRec contract refusing).elabCtor [] scope ([], 0) {} = .error "bottom" := by
  refine ⟨call_trace_v2 contract refusing "f" [] none 256 false scope ([], 0) {},
    storageCall_trace_v2 contract refusing "f" [] _ _ scope ([], 0) {},
    ctor_trace_v2 contract refusing [] scope ([], 0) {}, ?_, ?_, ?_⟩ <;> rfl

/-- A successful loop hoist restores its caller's local state, including the
counter, before checking the original expression. -/
example (sc : ElabScope) (st : ECtx × Nat) (memo nextMemo : CallMemo) :
    loopExprWith contract (fun e _ _ _ => .ok ((([], e), ([], 97)), nextMemo))
      [] .bool (.bool true) "control" sc st memo =
      checkIn contract [] .bool (.bool true) sc st nextMemo := by rfl

/-- The actual unrestricted loop witnesses cover nested quantified invariants
and implications, without assuming any callback success or trace premise. -/
example (k : DecodeKnot contract) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    ∃ sites, DecodeTraceV2 contract k
      (fun K => loopQWith contract (loopExprWith contract (callBodyRec contract K).hoist) []
        (.all .bool "x" (.imp (.bool true) (.bool false)))) sc st memo sites :=
  loopQ_trace_v2 contract k [] _ sc st memo

/-- Invalid memory signatures refuse before dispatching statements. -/
example (k : DecodeKnot contract) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    fnMemoryDispatchWith contract
      (panicProducerWithCallbacks contract (fun s => k (.stmt s))
        (fun f args res w targets ctor resNew selfFrame =>
          k (.callRet f args res w targets ctor resNew selfFrame))) (.name "f") "invalid" []
      sc st memo = .error "memory dispatch needs an internal signature with one memory return" := by rfl

#print axioms loopExpr_trace_v2
#print axioms loopQ_trace_v2
#print axioms memoryDispatch_trace_v2
#print axioms memCall_trace_v2
#print axioms tupleDispatch_trace_v2

/-- Empty arguments preserve both state layers even for a refusing knot. -/
example (st : ECtx × Nat) (memo : CallMemo) :
    (callBodyRec contract refusing).hoistCallArgs "f" [] scope st memo =
      .ok ((([], []), st), memo) := by rfl

/-- A tuple ternary reaches its generated conditional callback, and propagates
that callback's refusal rather than elaborating either assignment branch. -/
example :
    (∃ sites, DecodeTraceV2 contract refusing
      (fun K => (callBodyRec contract K).elabTuple []
        (.ternary (.bool true) (.tuple []) (.tuple [])) false) scope ([], 0) {} sites) ∧
    (callBodyRec contract refusing).elabTuple []
      (.ternary (.bool true) (.tuple []) (.tuple [])) false scope ([], 0) {} = .error "bottom" := by
  exact ⟨tuple_trace_v2 contract refusing [] _ false scope ([], 0) {}, rfl⟩

#print axioms hoistArgs_trace_v2
#print axioms hoistCallArgs_trace_v2
#print axioms tuple_trace_v2

/-- The constructed first-refusal traversal trace contains only the first callback site. -/
example (s t : RawStmt) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    DecodeTraceV2 contract refusing (fun K => [s, t].mapM (fun x => K (.stmt x)))
      sc st memo [⟨.stmt s, sc, st, memo⟩] := by
  simp only [List.mapM_cons]
  exact .bindError (.ofV1 (.call _ _ _ _)) rfl
/-- An absent optional annotation does not call the supplied producer. -/
example (k : DecodeKnot contract) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    DecodeTraceV2 contract k (fun K => (none : Option RawStmt).mapM (fun x => K (.stmt x)))
      sc st memo [] := .ofV1 (.constant (pure none) sc st memo)
#print axioms mapM_trace_v2
#print axioms optionMapM_trace_v2
end Solidity.Examples.ElabTotal.StmtTraceExistence.Final

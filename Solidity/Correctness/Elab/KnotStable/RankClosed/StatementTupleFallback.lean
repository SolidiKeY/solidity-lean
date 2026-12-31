import Solidity.Correctness.Elab.KnotStable.StmtDecreases.Tuple

/-! The selected-site decreases for the ordinary tuple assignment and declaration
routes whose prepared right-hand side reaches the last arm of `elabTupleWith`. -/
namespace Solidity.ElabKnotLaws.RankClosed.StatementTupleFallback

open Semantics ElabAgree ElabV2 StmtTraceExistence ElabControlProof
open ElabAgree.StmtDecreases
open ElabAgree.StmtArmConditional (StmtSelectedDecreasesAt)
open scoped ElabAgree.StmtDecreases

variable {C : Contract} [FreshNames]

/-- The constructors handled by the final refusal arm of `elabTupleWith`. -/
def IsFallback : RawExpr → Prop
  | .tuple _ | .call _ _ | .ternary _ _ _ => False
  | _ => True

private theorem tuple_refusal {k : DecodeKnot C} {B : DecodeSite → Prop}
    (ts : List (Option RawExpr)) (rhs : RawExpr) (direct : Bool) (sc st memo)
    (fallback : IsFallback rhs) :
    Below C k B (fun K => (callBodyRec C K).elabTuple ts rhs direct) sc st memo := by
  change Below C k B
    (fun K => elabTupleWith C (callBodyRec C K) (ElabRefine.prodOf K) ts rhs direct) sc st memo
  unfold elabTupleWith
  tuple_checks
  cases rhs <;> first | exact False.elim fallback | exact .const _ _ _ _

omit [FreshNames] in
private theorem map_tuple {ts : List (Option RawExpr)} {r : RawExpr} {f : RawExpr → Except String RawExpr} {s' : RawStmt}
    (h : (RawStmt.tupleAssign ts r).mapExprsM f = .ok s') : ∃ ts' r', s' = .tupleAssign ts' r' ∧ f r = .ok r' := by
  obtain ⟨_, _, eq⟩ := bind_ok h
  obtain ⟨_, own, eq⟩ := bind_ok eq
  cases eq
  exact ⟨_, _, rfl, own⟩

private theorem bytes_tuple {Γ : ECtx} {ts : List (Option RawExpr)} {r : RawExpr} {s' : RawStmt}
    (h : bytesStmt C Γ (.tupleAssign ts r) = .ok s') : ∃ ts' r', s' = .tupleAssign ts' r' := by
  obtain ⟨_, step, eq⟩ := bind_ok h
  obtain ⟨_, _, rfl, _⟩ := map_tuple step
  cases eq
  exact ⟨_, _, rfl⟩

/-- Production does not treat the tuple from `r` as a decoding: a function in scope is named
`abi.decode`, or the passes leave another shape than `abi.decode(d, (T, U))`. -/
def Undecoded (C : Contract) (sc : ElabScope) (Γ : ECtx) (r : RawExpr) : Prop :=
  sc.funs.all (·.1 != "abi.decode") = true → ∀ r₁ r₂, r.orderNamed sc.funs = .ok r₁ → fnPure C Γ r₁ = .ok r₂ →
    ∀ d ts, r₂ ≠ .call "abi.decode" [d, .tuple ts]

-- At the ABI pattern, a successful scope read leaves the same state and
-- the bypass hypothesis rules out entering the decoding continuation.
local macro "bypass_tuple_decode " bypass:ident : tactic => `(tactic|
  (refine .bind (.const _ _ _ _) fun _ _ _ here => ?_
   cases here
   refine .ite (fun free => absurd rfl ($bypass free _ _)) fun _ => ?_))

variable {α : Type} [WellFoundedRelation α] [DecidableRel (WellFoundedRelation.rel (α := α))]
  {p : Call → ElabScope → α}

/-- The ordinary tuple assignment after preparation, including target validation. -/
theorem tupleAssign (ts : List (Option RawExpr)) (r : RawExpr) (sc st memo)
    (slice : ∀ view rest, r ≠ .call "#sliceDecode" (view :: rest))
    (decode : Undecoded C sc st.1 r)
    (fallback : ∀ ts' r', Prepared C sc st.1 (.tupleAssign ts r) (.tupleAssign ts' r') →
      IsFallback r') :
    StmtSelectedDecreasesAt C p (.tupleAssign ts r) sc st memo := by
  have sliceNone : slicedDecode? (.tupleAssign ts r) = none := by
    unfold slicedDecode?
    split
    · cases ‹RawStmt.tupleAssign _ _ = RawStmt.tupleAssign _ _›
      exact (slice _ _ rfl).elim
    · cases ‹RawStmt.tupleAssign _ _ = RawStmt.tupleDecl _ _›
    · rfl
  refine Below.transfer (fun K => elabStmtPClosedWith_fallback _ _ _ _ (by simp) sliceNone _ _) ?_
  unfold elabStmtPWith
  refine Below.known rfl ?_
  split
  · cases ‹RawStmt.tupleAssign _ _ = RawStmt.tupleAssign _ _›; cases sliceNone
  · cases ‹RawStmt.tupleAssign _ _ = RawStmt.tupleDecl _ _›
  repeat refine Below.known rfl ?_
  refine Below.bind (Below.const _ _ _ _) fun s₁ _ _ run => ?_
  obtain ⟨first, same⟩ := lift_ok run; cases same; clear run
  obtain ⟨ts₁, r₁, rfl, one⟩ := map_tuple first
  repeat refine Below.known rfl ?_
  refine Below.bind (Below.const _ _ _ _) fun s₂ _ _ run => ?_
  obtain ⟨second, same⟩ := lift_ok run; cases same; clear run
  obtain ⟨ts₂, r₂, rfl, two⟩ := map_tuple second
  have decode := fun free => decode free _ _ one two
  dsimp -zeta -zetaHave -iota only
  split
  · cases ‹RawStmt.tupleAssign _ _ = RawStmt.tupleDecl _ _›
  case' h_2 =>
    cases ‹RawStmt.tupleAssign _ _ = RawStmt.tupleAssign _ _›
    bypass_tuple_decode decode
  all_goals
    repeat refine Below.known rfl ?_
    refine Below.bind (Below.const _ _ _ _) fun s₃ _ _ run => ?_
    obtain ⟨third, same⟩ := lift_ok run; cases same; clear run
    obtain ⟨ts₃, r₃, rfl⟩ := bytes_tuple third
    refine .bind (.const _ _ _ _) fun _ _ _ here => ?_
    cases here
    refine (fun tail => .ite (fun _ => tail) fun _ => .known rfl tail) ?_
    repeat' first
      | refine Below.known rfl ?_
      | (refine Below.ite (fun test => ?_) (fun test => ?_) <;> try (cases test; done))
    dsimp -zeta -zetaHave -iota only
    split
    · cases ‹RawStmt.tupleAssign _ _ = RawStmt.delete _›
    split
    · cases ‹false = true›
    split
    all_goals try (cases ‹RawStmt.tupleAssign _ _ = _›; done)
    case' h_1 =>
      refine .ite (fun _ => .known rfl ?_) fun _ => .refused _ _ _ _ _
      refine .bind (.const _ _ _ _) fun _ _ _ run => ?_
      cases keeps_loop _ (fun _ _ => by
        dsimp only
        split
        · split
          · exact keeps_bind (keeps_lift _) fun _ => keeps_pure _
          · exact keeps_bind (keeps_pure _) fun _ => keeps_pure _
        · exact keeps_pure _) _ _ _ _ _ _ _ _ run
      clear run
      repeat refine Below.known rfl ?_
      refine .bind (.const _ _ _ _) fun _ _ _ run => ?_
      keep_check_loop run
    case' h_12 => exact (‹∀ (l : List (Option RawExpr)) (v : RawExpr),
      RawStmt.tupleAssign ts₃ r₃ = .tupleAssign l v → False› _ _ rfl).elim
    all_goals
      repeat refine Below.known rfl ?_
      recorded_pass last
      obtain ⟨ts₄, r₄, rfl, _⟩ := map_tuple last
      have refuses := fallback _ _ ⟨_, _, _, first, second, third, last⟩
      refine .bind (.transfer (fun K => by
        rw [StmtConditional.statementPrepare_eq]; unfold hoistStmtWith; rfl) (.const (pure ([], _)) _ _ _))
        fun _ _ _ run => ?_
      cases run
      refine .bind (.const _ _ _ _) fun _ _ _ _ => .bind (.const _ _ _ _) fun _ _ _ _ => ?_
      refine .bind (.transfer (fun K => by rw [StmtConditional.statementFinal_eq]; rfl)
        (tuple_refusal _ _ false _ _ _ refuses)) fun _ _ _ _ => .const _ _ _ _

/-- The ordinary tuple declaration after preparation, including its declarations
at the original reader and the subsequent target validation. -/
theorem tupleDecl (vs : List (Option (RawTy × String))) (r : RawExpr) (sc st memo)
    (slice : ∀ view rest, r ≠ .call "#sliceDecode" (view :: rest))
    (decode : Undecoded C sc st.1 r)
    (declared : ∀ T x, some (T, x) ∈ vs →
      WellFoundedRelation.rel (p (.stmt (.decl T x none)) sc) (p (.stmt (.tupleDecl vs r)) sc))
    (fallback : ∀ r', Prepared C sc st.1 (.tupleDecl vs r) (.tupleDecl vs r') →
      IsFallback r') :
    StmtSelectedDecreasesAt C p (.tupleDecl vs r) sc st memo := by
  have sliceNone : slicedDecode? (.tupleDecl vs r) = none := by
    unfold slicedDecode?
    split
    · cases ‹RawStmt.tupleDecl _ _ = RawStmt.tupleAssign _ _›
    · cases ‹RawStmt.tupleDecl _ _ = RawStmt.tupleDecl _ _›
      exact (slice _ _ rfl).elim
    · rfl
  refine Below.transfer (fun K => elabStmtPClosedWith_fallback _ _ _ _ (by simp) sliceNone _ _) ?_
  unfold elabStmtPWith
  refine Below.known rfl ?_
  split
  · cases ‹RawStmt.tupleDecl _ _ = RawStmt.tupleAssign _ _›
  · cases ‹RawStmt.tupleDecl _ _ = RawStmt.tupleDecl _ _›; cases sliceNone
  repeat refine Below.known rfl ?_
  recorded_pass first
  obtain ⟨r₁, one, eq⟩ := bind_ok first; cases eq
  repeat refine Below.known rfl ?_
  recorded_pass second
  obtain ⟨r₂, two, eq⟩ := bind_ok second; cases eq
  have decode := fun free => decode free _ _ one two
  dsimp -zeta -zetaHave -iota only
  split
  case h_2 => cases ‹RawStmt.tupleDecl _ _ = RawStmt.tupleAssign _ _›
  case' h_1 =>
    cases ‹RawStmt.tupleDecl _ _ = RawStmt.tupleDecl _ _›
    bypass_tuple_decode decode
  all_goals
    repeat refine Below.known rfl ?_
    recorded_pass third
    obtain ⟨_, step, eq⟩ := bind_ok third
    obtain ⟨r₃, _, eq'⟩ := bind_ok step; cases eq'; cases eq
    refine .bind (.const _ _ _ _) fun _ _ _ here => ?_
    cases here
    refine (fun tail => .ite (fun _ => tail) fun _ => .known rfl tail) ?_
    repeat' first
      | refine Below.known rfl ?_
      | (refine Below.ite (fun test => ?_) (fun test => ?_) <;> try (cases test; done))
    recorded_pass last
    obtain ⟨r₄, _, eq⟩ := bind_ok last; cases eq
    have refuses := fallback _ ⟨_, _, _, first, second, third, last⟩
    refine .bind (.transfer (fun K => by
      rw [StmtConditional.statementPrepare_eq]; unfold hoistStmtWith; rfl) (.const (pure ([], _)) _ _ _))
      fun _ _ _ run => ?_
    cases run
    refine .bind (.const _ _ _ _) fun _ _ _ _ => .bind (.const _ _ _ _) fun _ _ _ _ => ?_
    refine .bind (.transfer (fun K => by rw [StmtConditional.statementFinal_eq]) ?_) fun _ _ _ _ => .const _ _ _ _
    unfold elabStmt1With
    refine .bind (.const _ _ _ _) fun _ _ _ _ => .bind (stmts_below _ sc _ _ fun s m _ _ => ?_) fun _ _ _ _ => ?_
    · obtain ⟨v, inside, eq⟩ := List.mem_filterMap.mp m
      obtain ⟨⟨T, x⟩, rfl, rfl⟩ := Option.map_eq_some_iff.mp eq
      exact Prod.Lex.right _ (declared T x inside)
    · exact .bind (tuple_refusal _ _ true _ _ _ refuses) fun _ _ _ _ => .const _ _ _ _


end Solidity.ElabKnotLaws.RankClosed.StatementTupleFallback

/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementTupleFallback.tupleAssign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.ElabKnotLaws.RankClosed.StatementTupleFallback.tupleAssign

/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementTupleFallback.tupleDecl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.ElabKnotLaws.RankClosed.StatementTupleFallback.tupleDecl

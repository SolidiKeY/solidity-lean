import Solidity.Correctness.Elab.KnotStable.RankClosed.AnyHoistV2
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementTupleDispatch
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementTupleFallback
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementTupleTail

/-! Ordinary tuple declarations and assignments whose prepared right-hand sides reach the
call or ternary arm. `tupleAssign` and `tupleDecl` certify these entries in any well-founded
order. `CallBounds` distinguishes the ordinary, captured and internal call routes, using the
landed tuple tail and dispatch certificates. -/
namespace Solidity.ElabKnotLaws.RankClosed.StatementTupleCallTernary
open Semantics ElabV2 ElabAgree StmtTraceExistence ElabControlProof
open ElabAgree.StmtDecreases
open ElabAgree.StmtArmConditional (StmtSelectedDecreasesAt)
open ElabAgree.HoistCallTailDecreases (Requests)
open ElabKnotLaws.CallArm (seName)
open AnyHoistV2 (WithinV2)
open StatementTupleFallback (Undecoded)
open StatementTupleTail (FallThrough)
open StatementTupleDispatch (DispatchBounds Miss)

variable {C : Contract} [FreshNames]

/-- Requests on the ordinary call route, after both function-value routes and the cast
refusal have been bypassed. Writes follow a successful return-arity check. -/
structure OrdinaryBounds (C : Contract) (R : RawExpr → RawExpr → Prop) (sc : ElabScope)
    (ts : List (Option RawExpr)) (f : String) (args : List RawExpr) (P : Call → Prop) : Prop where
  argument : ∀ a ∈ args, ∀ i, Requests C R a i → P i
  lateCopy : C.evalOrder.binaryLeftToRight = true → f = "constructor" ∨ sc.funs.any (·.1 == f) = true →
    ∀ T y x, P (.stmt (.declMemory T y (some (.name x))))
  result : ∀ as, HoistCallTailDecreases.Prepared R args as → as.length ≤ args.length →
    P (.callRet f as none 256 true false false false)
  write : ∀ (rs : List (Var × LocalTy)), rs.length = ts.length →
    ∀ t r u, (some t, (r, u)) ∈ ts.zip rs → P (.stmt (.assign t (.name (toString r))))

variable {α : Type} [WellFoundedRelation α]

/-- The three call routes, guarded by their dispatch tests at the reader and typing context
of the tuple arm. -/
structure CallBounds (C : Contract) (R : RawExpr → RawExpr → Prop) (sc : ElabScope)
    (ts : List (Option RawExpr)) (f : String) (args : List RawExpr)
    (p : Call → ElabScope → α) (parent : α) : Prop where
  ordinary : ∀ Γ, FallThrough C sc Γ f args → (castTy? f).isNone = true →
    OrdinaryBounds C R sc ts f args (fun i => WellFoundedRelation.rel (p i sc) parent)
  captured : ∀ Γ h rest ty, f = callValueName → args = h :: rest → fnTyOfExpr C Γ h = some ty →
    ∀ n, WellFoundedRelation.rel (p (.stmt (.decl (.named ty) (seName n) (some h))) sc) parent ∧
      DispatchBounds C p parent sc ts (seName n) ty rest
  internal : ∀ Γ ty, Miss C Γ f args → sc.funs.all (·.1 != f) = true →
    fnTyOf? C Γ f = some ty → DispatchBounds C p parent sc ts f ty args

/-- The outcome of preprocessing in this branch, together with the request comparisons
for the reached call or conditional. -/
inductive ArmBounds (C : Contract) (R : RawExpr → RawExpr → Prop) (sc : ElabScope)
    (ts : List (Option RawExpr)) (p : Call → ElabScope → α) (parent : α) : RawExpr → Prop
  | call {f args} : CallBounds C R sc ts f args p parent → ArmBounds C R sc ts p parent (.call f args)
  | ternary {c a b} : WellFoundedRelation.rel
      (p (.stmt (.ite c [.tupleAssign ts a] [.tupleAssign ts b])) sc) parent →
      ArmBounds C R sc ts p parent (.ternary c a b)

variable [DecidableRel (WellFoundedRelation.rel (α := α))]
  {p : Call → ElabScope → α} {R : RawExpr → RawExpr → Prop} {s : RawStmt} {sc : ElabScope}

local notation "measured" => knotWith (ElabV3.weightedRank C p) C
local notation "smallerThan " parent:max => fun i => WellFoundedRelation.rel (p i sc) (p (Call.stmt parent) sc)

private theorem argumentsBelow (out : WithinV2 C R p) {ts f args}
    (own : OrdinaryBounds C R sc ts f args (smallerThan s)) (st memo) :
    Below C measured (Under C p s sc) (fun K => (callBodyRec C K).hoistCallArgs f args) sc st memo :=
  StatementTupleTail.preparation_of_requests f args sc st memo
    (fun e reader state store o state' store' run => out e reader o ⟨state, store, state', store', run⟩)
    (fun a ha i request => ReceiverPushDecreasesV2.underV2_request (st := st) (memo := memo)
      request (own.argument a ha i request))
    (fun order declared T y x => Prod.Lex.right _ (own.lateCopy order declared T y x))

private theorem preparedArgs (out : WithinV2 C R p) (f : String) (args : List RawExpr) :
    Obs ((callBodyRec C measured).hoistCallArgs f args)
      (fun v => HoistCallTailDecreases.Prepared R args v.2 ∧ v.2.length ≤ args.length) :=
  fun sc st memo v st' memo' run =>
    ⟨HoistCallTailDecreases.prepared_of_outputs
      (fun e sc st memo o st' memo' run => out e sc o ⟨st, memo, st', memo', run⟩)
        _ f args sc st memo v st' memo' run,
      HoistCallTailDecreases.prepared_length _ _ f args sc st memo v st' memo' run⟩

omit [DecidableRel (WellFoundedRelation.rel (α := α))] in
private theorem weightedDispatch {ts h ty args}
    (own : DispatchBounds C p (p (.stmt s) sc) sc ts h ty args) :
    DispatchBounds C (ElabV3.weightedRank C p) (ElabV3.weightedRank C p (.stmt s) sc) sc ts h ty args :=
  ⟨fun signature scanned captured t member =>
      Prod.Lex.right _ (own.captures signature scanned captured t member),
    fun signature scanned captured => Prod.Lex.right _ (own.fold signature scanned captured)⟩

private theorem callRoutes (out : WithinV2 C R p) (ts : List (Option RawExpr)) (f : String)
    (args : List RawExpr) (direct : Bool) (st : ECtx × Nat) (memo : CallMemo)
    (own : CallBounds C R sc ts f args p (p (.stmt s) sc)) :
    Below C measured (Under C p s sc) (fun K => (callBodyRec C K).elabTuple ts (.call f args) direct)
      sc st memo := by
  by_cases value : ∃ h rest ty, f = callValueName ∧ args = h :: rest ∧ fnTyOfExpr C st.1 h = some ty
  · obtain ⟨h, rest, ty, rfl, rfl, typed⟩ := value
    obtain ⟨callee, dispatch⟩ := own.captured st.1 h rest ty rfl rfl typed st.2
    exact StatementTupleDispatch.callValue sc ts h rest ty direct st memo typed
      (Prod.Lex.right _ callee) (weightedDispatch dispatch)
  have miss : Miss C st.1 f args := fun h rest reserved arguments =>
    Option.eq_none_iff_forall_ne_some.mpr fun ty typed => value ⟨h, rest, ty, reserved, arguments, typed⟩
  have ordinaryRoute (fall : FallThrough C sc st.1 f args) :
      Below C measured (Under C p s sc) (fun K => (callBodyRec C K).elabTuple ts (.call f args) direct)
        sc st memo := by
    refine StatementTupleTail.callOrdinary ts f args direct sc st memo fall fun cast => ?_
    have bounds := own.ordinary st.1 fall cast
    refine ⟨argumentsBelow out bounds, ?_, ?_⟩
    · intro state store prog prepared next nextMemo run
      have prep := preparedArgs out f args sc state store (prog, prepared) next nextMemo run
      exact Prod.Lex.right _ (bounds.result prepared prep.1 prep.2)
    · intro _ _ _ _ _ rs _ _ _ arity t r ty member
      exact Prod.Lex.right _ (bounds.write rs arity t r ty member)
  by_cases free : sc.funs.all (·.1 != f) = true
  · cases typed : fnTyOf? C st.1 f with
    | none => exact ordinaryRoute ⟨fun reserved h rest => miss h rest (eq_of_beq reserved), fun _ => typed⟩
    | some ty =>
      exact StatementTupleDispatch.named sc ts f args ty direct st memo miss free typed
        (weightedDispatch (own.internal st.1 ty miss free typed))
  · exact ordinaryRoute ⟨fun reserved h rest => miss h rest (eq_of_beq reserved), fun h => (free h).elim⟩

private theorem armBelow (out : WithinV2 C R p) (ts : List (Option RawExpr)) (rhs : RawExpr)
    (direct : Bool) (st memo) (own : ArmBounds C R sc ts p (p (.stmt s) sc) rhs) :
    Below C measured (Under C p s sc) (fun K => (callBodyRec C K).elabTuple ts rhs direct) sc st memo := by
  cases own with
  | call bounds => exact callRoutes out ts _ _ direct st memo bounds
  | ternary low =>
    exact StatementTupleTail.ternary ts _ _ _ direct sc st memo (Prod.Lex.right _ low)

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

-- Both tuple statements meet the same ABI gate between function and byte preprocessing.
local macro "bypass_abi_decode " form:ident decode:ident : tactic => `(tactic|
  (cases ‹$form _ _ = $form _ _›
   refine .known rfl ?_
   refine .ite (fun free => absurd rfl ($decode free _ _)) fun _ => ?_))

/-- The production stage of `(l, m) = r;`, below any statement `s` that pays for it. -/
private theorem tupleAssign_stage (out : WithinV2 C R p) (s : RawStmt) (ts : List (Option RawExpr)) (r : RawExpr) (st memo)
    (slice : slicedDecode? (.tupleAssign ts r) = none)
    (decode : Undecoded C sc st.1 r)
    (low : ∀ ts' r', Prepared C sc st.1 (.tupleAssign ts r) (.tupleAssign ts' r') →
      ArmBounds C R sc ts' p (p (.stmt s) sc) r') :
    Below C (knotWith (ElabV3.weightedRank C p) C) (Under C p s sc)
      (fun K => elabStmtPWith C (callBodyRec C K) (.tupleAssign ts r)) sc st memo := by
  unfold elabStmtPWith
  refine Below.known rfl ?_
  split
  · cases ‹RawStmt.tupleAssign _ _ = RawStmt.tupleAssign _ _›; cases slice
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
    bypass_abi_decode RawStmt.tupleAssign decode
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
      have own := low _ _ ⟨_, _, _, first, second, third, last⟩
      refine .bind (.transfer (fun K => by
        rw [StmtConditional.statementPrepare_eq]; unfold hoistStmtWith; rfl) (.const (pure ([], _)) _ _ _))
        fun _ _ _ run => ?_
      cases run
      refine .bind (.const _ _ _ _) fun _ _ _ _ => .bind (.const _ _ _ _) fun _ _ _ _ => ?_
      refine .bind (.transfer (fun K => by rw [StmtConditional.statementFinal_eq]; rfl)
        (armBelow out _ _ false _ _ own)) fun _ _ _ _ => .const _ _ _ _

/-- The production stage of `(T x, U y) = r;`, below any statement `s` that pays for it. -/
private theorem tupleDecl_stage (out : WithinV2 C R p) (s : RawStmt) (vs : List (Option (RawTy × String))) (r : RawExpr) (st memo)
    (slice : slicedDecode? (.tupleDecl vs r) = none)
    (decode : Undecoded C sc st.1 r)
    (declared : ∀ r', Prepared C sc st.1 (.tupleDecl vs r) (.tupleDecl vs r') →
      ∀ T x, some (T, x) ∈ vs → (smallerThan s) (.stmt (.decl T x none)))
    (low : ∀ r', Prepared C sc st.1 (.tupleDecl vs r) (.tupleDecl vs r') →
      ArmBounds C R sc (vs.map fun v => v.map fun (_, x) => .name x) p (p (.stmt s) sc) r') :
    Below C (knotWith (ElabV3.weightedRank C p) C) (Under C p s sc)
      (fun K => elabStmtPWith C (callBodyRec C K) (.tupleDecl vs r)) sc st memo := by
  unfold elabStmtPWith
  refine Below.known rfl ?_
  split
  · cases ‹RawStmt.tupleDecl _ _ = RawStmt.tupleAssign _ _›
  · cases ‹RawStmt.tupleDecl _ _ = RawStmt.tupleDecl _ _›; cases slice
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
    bypass_abi_decode RawStmt.tupleDecl decode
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
    have prep : Prepared C sc st.1 (.tupleDecl vs r) (.tupleDecl vs r₄) :=
      ⟨_, _, _, first, second, third, last⟩
    have own := low _ prep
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
      exact Prod.Lex.right _ (declared r₄ prep T x inside)
    · exact .bind (armBelow out _ _ true _ _ own) fun _ _ _ _ => .const _ _ _ _

/-- Ordinary tuple assignment after the four preprocessing passes, with a call or
conditional at the reached tuple arm. -/
theorem tupleAssign (out : WithinV2 C R p) (ts : List (Option RawExpr)) (r : RawExpr) (st memo)
    (slice : slicedDecode? (.tupleAssign ts r) = none)
    (decode : Undecoded C sc st.1 r)
    (low : ∀ ts' r', Prepared C sc st.1 (.tupleAssign ts r) (.tupleAssign ts' r') →
      ArmBounds C R sc ts' p (p (.stmt (.tupleAssign ts r)) sc) r') :
    StmtSelectedDecreasesAt C p (.tupleAssign ts r) sc st memo :=
  Below.transfer (fun K => elabStmtPClosedWith_fallback _ _ _ _ (by simp) slice _ _)
    (tupleAssign_stage out _ ts r st memo slice decode low)

/-- Ordinary tuple declaration after the four preprocessing passes. Its prelude
declares the variables before the tuple arm reads the resulting typing context. -/
theorem tupleDecl (out : WithinV2 C R p) (vs : List (Option (RawTy × String))) (r : RawExpr) (st memo)
    (slice : slicedDecode? (.tupleDecl vs r) = none)
    (decode : Undecoded C sc st.1 r)
    (declared : ∀ r', Prepared C sc st.1 (.tupleDecl vs r) (.tupleDecl vs r') →
      ∀ T x, some (T, x) ∈ vs → (smallerThan (.tupleDecl vs r)) (.stmt (.decl T x none)))
    (low : ∀ r', Prepared C sc st.1 (.tupleDecl vs r) (.tupleDecl vs r') →
      ArmBounds C R sc (vs.map fun v => v.map fun (_, x) => .name x)
        p (p (.stmt (.tupleDecl vs r)) sc) r') :
    StmtSelectedDecreasesAt C p (.tupleDecl vs r) sc st memo :=
  Below.transfer (fun K => elabStmtPClosedWith_fallback _ _ _ _ (by simp) slice _ _)
    (tupleDecl_stage out _ vs r st memo slice decode declared low)

/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementTupleCallTernary.tupleAssign' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms tupleAssign

/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementTupleCallTernary.tupleDecl' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms tupleDecl

end Solidity.ElabKnotLaws.RankClosed.StatementTupleCallTernary

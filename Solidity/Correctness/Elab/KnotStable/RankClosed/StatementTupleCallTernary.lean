import Solidity.Correctness.Elab.KnotStable.RankClosed.AnyHoistV2
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementLiteralTuples
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementTupleDispatch
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementTupleEntry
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
open StatementTupleEntry (AfterAbi BeforeAbi Targets abiSelector)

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
private theorem ordinaryOfSlice {targets : Targets} {r : RawExpr}
    (slice : slicedDecode? (targets.stmt r) = none) :
    ∀ view rest, r ≠ .call "#sliceDecode" (view :: rest) := by
  intro view rest hit
  subst r
  cases targets <;> cases slice

omit [FreshNames] in
private theorem rhsRun {targets : Targets} {r : RawExpr} {s : RawStmt}
    {f : RawExpr → Except String RawExpr} (run : (targets.stmt r).mapExprsM f = .ok s) :
    ∃ (targets' : Targets) (rhs : RawExpr), f r = .ok rhs ∧ s = targets'.stmt rhs := by
  cases targets with
  | decl vs =>
    obtain ⟨rhs, pass, finish⟩ := bind_ok run
    exact ⟨.decl vs, rhs, pass, by cases finish; rfl⟩
  | assign ts =>
    obtain ⟨ts', _, tail⟩ := bind_ok run
    obtain ⟨rhs, pass, finish⟩ := bind_ok tail
    exact ⟨.assign ts', rhs, pass, by cases finish; rfl⟩

private theorem abiImpossible {orig targets : Targets} {r rhs d : RawExpr} {ts : List RawExpr} {Γ : ECtx}
    (decode : Undecoded C sc Γ r) (before : BeforeAbi C sc Γ (orig.stmt r) targets rhs)
    (hit : abiSelector (targets.stmt rhs) = some (d, ts)) (free : sc.funs.all (·.1 != "abi.decode") = true) :
    False := by
  obtain ⟨_, first, second⟩ := before
  obtain ⟨_, ordered, order, rfl⟩ := rhsRun first
  obtain ⟨typedTargets, typed, fn, same⟩ := rhsRun second
  have rhsEq : rhs = typed := by cases targets <;> cases typedTargets <;> cases same <;> rfl
  have shaped : ∃ d' ts', rhs = .call "abi.decode" [d', .tuple ts'] := by
    unfold abiSelector at hit
    split at hit
    · rename_i vs data tys eq
      exact ⟨data, tys, by cases targets <;> cases eq <;> rfl⟩
    · rename_i ls data tys eq
      exact ⟨data, tys, by cases targets <;> cases eq <;> rfl⟩
    · cases hit
  obtain ⟨d', ts', form⟩ := shaped
  exact decode free ordered typed order fn d' ts' (rhsEq.symm.trans form)

private theorem preparedAfter {Γ : ECtx} {source result : RawStmt}
    (h : AfterAbi C sc Γ source result) : Prepared C sc Γ source result := by
  obtain ⟨targets, rhs, bytes, ⟨ordered, order, fn⟩, _, bytePass, narrow⟩ := h
  exact ⟨ordered, targets.stmt rhs, bytes, order, fn, bytePass, narrow⟩

omit [FreshNames] [DecidableRel (WellFoundedRelation.rel (α := α))] in
private theorem declarationBound {vs : List (Option (RawTy × String))} {t : RawStmt}
    (low : ∀ T x, some (T, x) ∈ vs → (smallerThan s) (.stmt (.decl T x none)))
    (member : t ∈ (Targets.decl vs).declarations) : (smallerThan s) (.stmt t) := by
  obtain ⟨_, inside, eq⟩ := List.mem_filterMap.mp member
  obtain ⟨⟨T, x⟩, rfl, rfl⟩ := Option.map_eq_some_iff.mp eq
  exact low T x inside

/-- Ordinary tuple assignment after the four preprocessing passes, with a call or
conditional at the reached tuple arm. -/
theorem tupleAssign (out : WithinV2 C R p) (ts : List (Option RawExpr)) (r : RawExpr) (st memo)
    (slice : slicedDecode? (.tupleAssign ts r) = none)
    (decode : Undecoded C sc st.1 r)
    (low : ∀ ts' r', Prepared C sc st.1 (.tupleAssign ts r) (.tupleAssign ts' r') →
      ArmBounds C R sc ts' p (p (.stmt (.tupleAssign ts r)) sc) r') :
    StmtSelectedDecreasesAt C p (.tupleAssign ts r) sc st memo := by
  by_cases literal : ∃ values, r = .tuple values
  · obtain ⟨values, rfl⟩ := literal
    refine StatementLiteralTuples.tupleAssign ts values sc st memo out ?_
    intro ts' values' prep
    cases low ts' (.tuple values') prep
  · refine StatementTupleEntry.tupleAssign ts r sc st memo
      (fun values same => literal ⟨values, same⟩)
      (ordinaryOfSlice (targets := .assign ts) slice) out ?_ ?_
    · intro _ _ _ _ _ before hit free
      exact (abiImpossible (orig := .assign ts) decode before hit free).elim
    · exact fun within ts' rhs pass => armBelow within ts' rhs false st memo (low ts' rhs (preparedAfter pass))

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
    StmtSelectedDecreasesAt C p (.tupleDecl vs r) sc st memo := by
  by_cases literal : ∃ values, r = .tuple values
  · obtain ⟨values, rfl⟩ := literal
    refine StatementLiteralTuples.tupleDecl vs values sc st memo out ?_ ?_
    · exact fun es prep _ t member => declarationBound (declared (.tuple es) prep) member
    · intro es prep
      cases low (.tuple es) prep
  · refine StatementTupleEntry.tupleDecl vs r sc st memo
      (fun values same => literal ⟨values, same⟩)
      (ordinaryOfSlice (targets := .decl vs) slice) out ?_ ?_ ?_
    · exact fun rhs pass t member => declarationBound (declared rhs (preparedAfter pass)) member
    · intro _ _ _ _ _ before hit free
      exact (abiImpossible (orig := .decl vs) decode before hit free).elim
    · intro within rhs pass _ _ _ _ reached rm _
      exact armBelow within _ rhs true reached rm (low rhs (preparedAfter pass))

/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementTupleCallTernary.tupleAssign' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms tupleAssign

/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementTupleCallTernary.tupleDecl' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms tupleDecl

end Solidity.ElabKnotLaws.RankClosed.StatementTupleCallTernary

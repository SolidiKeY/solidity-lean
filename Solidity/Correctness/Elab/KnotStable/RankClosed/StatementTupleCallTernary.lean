import Solidity.Correctness.Elab.KnotStable.RankClosed.AnyHoistV2
import Solidity.Correctness.Elab.KnotStable.StmtDecreases.Tuple
import Solidity.Correctness.Elab.KnotStable.HoistCallTailDecreasesV2.Preparation

/-! Ordinary tuple declarations and assignments whose prepared right-hand sides reach the
call or ternary arm. `tupleAssign` and `tupleDecl` certify these entries in any well-founded
order. `CallBounds` distinguishes the ordinary, captured and internal call routes, and
`DispatchBounds` bounds the captures and emitted test chain of the latter two routes. -/
namespace Solidity.ElabKnotLaws.RankClosed.StatementTupleCallTernary
open Semantics ElabV2 ElabAgree StmtTraceExistence ElabControlProof
open ElabAgree.StmtDecreases
open ElabAgree.StmtArmConditional (StmtSelectedDecreasesAt)
open ElabAgree.HoistCallTailDecreases (Requests)
open ElabKnotLaws.CallArm (Candidates Capture Operand internalCandidates_out shape_captures freshCapture_out seName)
open AnyHoistV2 (WithinV2)

variable {C : Contract} [FreshNames]

/-- The conditional chain emitted by tuple dispatch, in candidate order. -/
def tupleChain (tag : RawExpr) (ts : List (Option RawExpr)) (args : List RawExpr)
    (fail : RawStmt) (cands : List (String × Nat)) : RawStmt :=
  cands.foldr (fun (g, t) rest => .ite (.binop .eqB tag (.num t)) [.tupleAssign ts (.call g args)] [rest]) fail

/-- The internal function signature accepted by tuple dispatch. -/
def DispatchSignature (C : Contract) (ty : String) (params returns : Nat) : Prop :=
  ∃ ps rs, fnParts? ty = some (ps, rs, false) ∧ ps.length = params ∧ rs.length = returns ∧
    ps.find? (fun c => (fnRefElem? C c).isNone && (fnRefStruct? C c).isNone && (fnCompTy? C c).isNone) = none ∧
    rs.find? (fun c => (fnCompTy? C c).isNone && !fnMemRet C c) = none

/-- Dispatch requests at the current reader after the signature checks have succeeded. -/
structure DispatchBounds (C : Contract) (sc : ElabScope) (ts : List (Option RawExpr))
    (ty : String) (args : List RawExpr) (P : Call → Prop) : Prop where
  capture : DispatchSignature C ty args.length ts.length →
    ∀ s, Capture (Operand args) s → P (.stmt s)
  tree : DispatchSignature C ty args.length ts.length →
    ∀ z (ys : List String) cands, ys.length = args.length → Candidates C sc cands →
      P (.stmt (tupleChain (.name z) ts (ys.map .name)
        (if sc.selfFrame || sc.retainFailureData then CallArm.panicRevert else .revert) cands))

variable {k : DecodeKnot C} {B : DecodeSite → Prop}

section Dispatch
attribute [local irreducible] fnParts? fnRefElem? fnRefStruct? fnCompTy? fnInternal
  FunDecl.sigTy? fnReachable fnTaken fnMemRet dispatchCaptures

private theorem tupleDispatch (ts : List (Option RawExpr)) (h ty : String) (args : List RawExpr) (sc st memo)
    (own : DispatchBounds C sc ts ty args fun i => ∀ st memo, B ⟨i, sc, st, memo⟩) :
    Below C k B (fun K => fnTupleDispatchWith C (ElabRefine.prodOf K) ts h ty args) sc st memo := by
  unfold fnTupleDispatchWith
  split
  case h_2 => exact .const _ _ _ _
  rename_i ps rs parts
  refine .ite (fun arity => .known rfl ?_) fun _ => .refused _ _ _ _ _
  refine .ite (fun returns => .known rfl ?_) fun _ => .refused _ _ _ _ _
  have arity' : ps.length = args.length := by simpa using arity
  have returns' : rs.length = ts.length := by simpa using returns
  dsimp only
  split
  · exact .refused _ _ _ _ _
  rename_i supportedParams
  refine .known rfl ?_
  split
  · exact .refused _ _ _ _ _
  rename_i supportedReturns
  have signature : DispatchSignature C ty args.length ts.length :=
    ⟨ps, rs, parts, arity', returns', Option.eq_none_iff_forall_ne_some.mpr supportedParams,
      Option.eq_none_iff_forall_ne_some.mpr supportedReturns⟩
  refine .known rfl (.known (v := sc) rfl ?_)
  refine .bind (.const _ _ _ _) fun cands st' memo' scan => ?_
  have found : Candidates C sc cands := by
    refine internalCandidates_out C (f := h) (ty := ty) ⟨st, memo, st', memo', ?_⟩
    simpa only [internalDispatchCandidates, bind_pure] using scan
  refine .bind (.const _ _ _ _) fun cap _ _ run => ?_
  have shape := dispatchCaptures_shape C sc (.name h) ty ps args cap ⟨_, _, _, _, run⟩
  obtain ⟨names, len, _⟩ := shape.bounds
  have captures := shape_captures shape (Operand args) (.inr ⟨h, rfl⟩)
    (fun _ => .inl) (fun z => .inr ⟨z, rfl⟩)
  have named : ∃ z, cap.2.1 = .name z := by
    obtain ⟨_, _, _, tag, _⟩ := shape
    unfold DispatchTag at tag
    split at tag
    · obtain ⟨z, _, eq⟩ := tag
      exact ⟨z, eq⟩
    · exact ⟨h, tag.2⟩
  obtain ⟨z, tag⟩ := named
  obtain ⟨ys, actuals⟩ := names_of names
  rw [tag, actuals]
  have count : ys.length = args.length := by rw [actuals] at len; simpa [arity'] using len
  refine .known (v := sc) rfl (.known (v := sc) rfl ?_)
  refine stmts_below _ sc _ _ fun s m st memo => ?_
  rcases List.mem_append.mp m with m | m
  · exact own.capture signature s (captures.1 s m) st memo
  · cases List.mem_singleton.mp m
    exact own.tree signature z ys cands count found st memo
end Dispatch

/-- The non-name callee capture did not apply at the current typing context. -/
def CaptureSkipped (C : Contract) (Γ : ECtx) (f : String) (args : List RawExpr) : Prop :=
  ∀ h rest ty, f = callValueName → args = h :: rest → fnTyOfExpr C Γ h = some ty → False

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

/-- The three call routes, guarded by their dispatch tests at the reader and typing context
of the tuple arm. -/
structure CallBounds (C : Contract) (R : RawExpr → RawExpr → Prop) (sc : ElabScope)
    (ts : List (Option RawExpr)) (f : String) (args : List RawExpr) (P : Call → Prop) : Prop where
  ordinary : ∀ Γ, CaptureSkipped C Γ f args →
    (sc.funs.all (·.1 != f) = true → ∀ ty, fnTyOf? C Γ f = some ty → False) → (castTy? f).isNone = true →
    OrdinaryBounds C R sc ts f args P
  captured : ∀ Γ h rest ty, f = callValueName → args = h :: rest → fnTyOfExpr C Γ h = some ty →
    ∀ n, P (.stmt (.decl (.named ty) (seName n) (some h))) ∧ DispatchBounds C sc ts ty rest P
  internal : ∀ Γ ty, CaptureSkipped C Γ f args → sc.funs.all (·.1 != f) = true →
    fnTyOf? C Γ f = some ty → DispatchBounds C sc ts ty args P

/-- The outcome of preprocessing in this branch, together with the request comparisons
for the reached call or conditional. -/
inductive ArmBounds (C : Contract) (R : RawExpr → RawExpr → Prop) (sc : ElabScope)
    (ts : List (Option RawExpr)) (P : Call → Prop) : RawExpr → Prop
  | call {f args} : CallBounds C R sc ts f args P → ArmBounds C R sc ts P (.call f args)
  | ternary {c a b} : P (.stmt (.ite c [.tupleAssign ts a] [.tupleAssign ts b])) →
      ArmBounds C R sc ts P (.ternary c a b)

variable {α : Type} [WellFoundedRelation α] [DecidableRel (WellFoundedRelation.rel (α := α))]
  {p : Call → ElabScope → α} {R : RawExpr → RawExpr → Prop} {s : RawStmt} {sc : ElabScope}

local notation "measured" => knotWith (ElabV3.weightedRank C p) C
local notation "smallerThan " parent:max => fun i => WellFoundedRelation.rel (p i sc) (p (Call.stmt parent) sc)

private theorem argumentsBelow (out : WithinV2 C R p) {ts f args}
    (own : OrdinaryBounds C R sc ts f args (smallerThan s)) (st memo) :
    Below C measured (Under C p s sc) (fun K => (callBodyRec C K).hoistCallArgs f args) sc st memo := by
  have outputs e sc st memo o st' memo' run := out e sc o ⟨st, memo, st', memo', run⟩
  obtain ⟨sites, trace, all⟩ := HoistCallTailDecreases.arguments_coveredV2
    (P := Under C p s sc) (sc := sc) (fun K => (callBodyRec C K).hoist) f args st memo
    (fun a ha st memo => (HoistCallTailDecreases.hoist_covered outputs a sc st memo).mono
      fun ⟨i, _, _, _⟩ ⟨same, request⟩ => by
        cases same
        exact ReceiverPushDecreasesV2.underV2_request request (own.argument a ha i request))
    (fun order declared T y x _ _ => Prod.Lex.right _ (own.lateCopy order declared T y x))
  exact ⟨sites, .ofV1 trace, all⟩

private theorem dispatchBelow (ts : List (Option RawExpr)) (h ty : String) (args : List RawExpr) (st memo)
    (own : DispatchBounds C sc ts ty args (smallerThan s)) :
    Below C measured (Under C p s sc) (fun K => fnTupleDispatchWith C (ElabRefine.prodOf K) ts h ty args)
      sc st memo :=
  tupleDispatch ts h ty args sc st memo
    ⟨fun signature t ht _ _ => Prod.Lex.right _ (own.capture signature t ht),
      fun signature z ys cs len found _ _ => Prod.Lex.right _ (own.tree signature z ys cs len found)⟩

private theorem writeMember {ts : List (Option RawExpr)} {rs : List (Var × LocalTy)}
    {reverse : Bool} {s : RawStmt}
    (m : s ∈ (if reverse then (ts.zip rs).reverse else ts.zip rs).filterMap fun x =>
      x.1.map fun t => .assign t (.name (toString x.2.1))) :
    ∃ t r u, (some t, (r, u)) ∈ ts.zip rs ∧ s = .assign t (.name (toString r)) := by
  obtain ⟨⟨t, r, u⟩, m, eq⟩ := List.mem_filterMap.mp m
  obtain ⟨t, ht, same⟩ := Option.map_eq_some_iff.mp eq
  cases ht
  exact ⟨t, r, u, by split at m <;> simpa using m, same.symm⟩

private theorem preparedArgs (out : WithinV2 C R p) (f : String) (args : List RawExpr) :
    Obs ((callBodyRec C measured).hoistCallArgs f args)
      (fun v => HoistCallTailDecreases.Prepared R args v.2 ∧ v.2.length ≤ args.length) :=
  fun sc st memo v st' memo' run =>
    ⟨HoistCallTailDecreases.prepared_of_outputs
      (fun e sc st memo o st' memo' run => out e sc o ⟨st, memo, st', memo', run⟩)
        _ f args sc st memo v st' memo' run,
      HoistCallTailDecreases.prepared_length _ _ f args sc st memo v st' memo' run⟩

section Call
attribute [local irreducible] fnTyOfExpr fnTyOf? castTy?

-- The anonymous suffix of the production call arm, matched by definitional equality below.
private def ordinaryCall (K : DecodeKnot C) (ts : List (Option RawExpr)) (f : String)
    (args : List RawExpr) (reverseWrites : Bool) : ElabM (SProg C) := do
  unless (castTy? f).isNone do
    throw s!"{f}(…): the right-hand side of a tuple assignment is a call of a function"
  let (P, args) ← (callBodyRec C K).hoistCallArgs f args
  let (Q, _, rs) ← (ElabRefine.prodOf K).elabCallRet f args none (targets := true)
  unless rs.length == ts.length do throw s!"{f} returns {rs.length} values, not {ts.length}"
  for (r, t) in rs do declare C (toString r) t
  let pairs := if reverseWrites then (ts.zip rs).reverse else ts.zip rs
  let R ← (ElabRefine.prodOf K).elabStmtsP (pairs.filterMap fun (t, (r, _)) =>
    t.map fun t => .assign t (.name (toString r)))
  pure (P ++ Q ++ R)

private theorem ordinaryBelow (out : WithinV2 C R p) (ts : List (Option RawExpr)) (f : String)
    (args : List RawExpr) (reverseWrites : Bool) (st memo)
    (own : (castTy? f).isNone = true → OrdinaryBounds C R sc ts f args (smallerThan s)) :
    Below C measured (Under C p s sc)
      (fun K => ordinaryCall K ts f args reverseWrites) sc st memo := by
  unfold ordinaryCall
  refine .ite (fun cast => .known rfl ?_) fun _ => .refused _ _ _ _ _
  have bounds := own cast
  refine .bind (argumentsBelow out bounds _ _) fun v st₁ m₁ run => ?_
  have prep := preparedArgs out f args sc st memo v st₁ m₁ run
  refine .bind (.call (.callRet f v.2 none 256 true false false false) _ _ _
    (Prod.Lex.right _ (bounds.result _ prep.1 prep.2))) fun _ _ _ _ => ?_
  refine .ite (fun arity => .known rfl ?_) fun _ => .refused _ _ _ _ _
  refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
  refine .bind (stmts_below _ _ _ _ fun t mem _ _ => ?_) fun _ _ _ _ => .const _ _ _ _
  obtain ⟨u, r, ty, hu, rfl⟩ := writeMember mem
  exact Prod.Lex.right _ (bounds.write _ (by simpa using arity) u r ty hu)

private theorem localOrOrdinary (out : WithinV2 C R p) (ts : List (Option RawExpr)) (f : String)
    (args : List RawExpr) (reverseWrites : Bool) (st : ECtx × Nat) (memo : CallMemo)
    (own : CallBounds C R sc ts f args (smallerThan s)) (skipped : CaptureSkipped C st.1 f args) :
    Below C measured (Under C p s sc) (fun K => do
      if (← read).funs.all (·.1 != f) then
        if let some ty := fnTyOf? C (← ctx) f then
          return ← fnTupleDispatchWith C (ElabRefine.prodOf K) ts f ty args
      ordinaryCall K ts f args reverseWrites) sc st memo := by
  refine .known (v := sc) rfl ?_
  refine .ite (fun free => ?_) fun shadowed => .known rfl ?_
  · refine .known (v := st.1) rfl ?_
    dsimp only
    split
    · rename_i ty present
      exact .bind (dispatchBelow ts f ty args _ _ (own.internal st.1 ty skipped free present))
        fun _ _ _ _ => .const _ _ _ _
    · rename_i absent
      exact .known rfl (ordinaryBelow out ts f args reverseWrites st memo
        (own.ordinary st.1 skipped (fun _ => absent)))
  · exact ordinaryBelow out ts f args reverseWrites st memo
      (own.ordinary st.1 skipped (fun free => (shadowed free).elim))

private theorem callBelow (out : WithinV2 C R p) (ts : List (Option RawExpr)) (f : String)
    (args : List RawExpr) (direct : Bool) (st memo) (own : CallBounds C R sc ts f args (smallerThan s)) :
    Below C measured (Under C p s sc) (fun K => (callBodyRec C K).elabTuple ts (.call f args) direct)
      sc st memo := by
  change Below C measured (Under C p s sc)
    (fun K => elabTupleWith C (callBodyRec C K) (ElabRefine.prodOf K) ts (.call f args) direct) sc st memo
  unfold elabTupleWith
  refine .bind (.const _ _ _ _) fun ⟨_, _⟩ checked memo' _ => ?_
  refine .ite (fun _ => .refused _ _ _ _ _) fun _ => .known rfl ?_
  refine .ite (fun _ => .known rfl ?_) fun _ => .refused _ _ _ _ _
  dsimp only
  refine .ite (fun reserved => ?_) fun ordinary => .known rfl ?_
  · cases args with
    | nil =>
      exact .known rfl (localOrOrdinary out ts f [] _ checked memo' own (fun _ _ _ _ eq => nomatch eq))
    | cons h rest =>
      refine .known (v := checked.1) rfl ?_
      dsimp only
      split
      · rename_i ty present
        refine .bind (.const _ _ _ _) fun y _ _ fresh => ?_
        have freshRun : ElabAgree.Out sc (freshCapture "se") y := ⟨_, _, _, _, fresh⟩
        obtain ⟨n, rfl⟩ := freshCapture_out freshRun
        have reached := own.captured checked.1 h rest ty (by simpa using reserved) rfl present n
        refine .bind (stmts_below _ sc _ _ fun t mem _ _ => ?_) fun _ _ _ _ => ?_
        · cases List.mem_singleton.mp mem
          exact Prod.Lex.right _ reached.1
        · exact .bind (dispatchBelow ts _ ty rest _ _ reached.2) fun _ _ _ _ => .const _ _ _ _
      · rename_i absent
        refine .known rfl (localOrOrdinary out ts f (h :: rest) _ checked memo' own ?_)
        intro h' rest' ty _ eq typed
        cases eq
        exact absent ty typed
  · exact localOrOrdinary out ts f args _ checked memo' own
      (fun _ _ _ eq _ => (ordinary (by simp [eq])).elim)
end Call

private theorem ternaryBelow (ts : List (Option RawExpr)) (c a b : RawExpr) (direct : Bool) (st memo)
    (low : (smallerThan s) (.stmt (.ite c [.tupleAssign ts a] [.tupleAssign ts b]))) :
    Below C measured (Under C p s sc)
      (fun K => (callBodyRec C K).elabTuple ts (.ternary c a b) direct) sc st memo := by
  change Below C measured (Under C p s sc)
    (fun K => elabTupleWith C (callBodyRec C K) (ElabRefine.prodOf K) ts (.ternary c a b) direct) sc st memo
  unfold elabTupleWith
  tuple_checks
  refine stmts_below _ sc _ _ fun t mem _ _ => ?_
  cases List.mem_singleton.mp mem
  exact Prod.Lex.right _ low

private theorem armBelow (out : WithinV2 C R p) (ts : List (Option RawExpr)) (rhs : RawExpr)
    (direct : Bool) (st memo) (own : ArmBounds C R sc ts (smallerThan s) rhs) :
    Below C measured (Under C p s sc) (fun K => (callBodyRec C K).elabTuple ts rhs direct) sc st memo := by
  cases own with
  | call bounds => exact callBelow out ts _ _ direct st memo bounds
  | ternary low => exact ternaryBelow ts _ _ _ direct st memo low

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
def BypassesAbiDecode (C : Contract) (sc : ElabScope) (Γ : ECtx) (r : RawExpr) : Prop :=
  sc.funs.all (·.1 != "abi.decode") = true → ∀ r₁ r₂, r.orderNamed sc.funs = .ok r₁ → fnPure C Γ r₁ = .ok r₂ →
    ∀ d ts, r₂ ≠ .call "abi.decode" [d, .tuple ts]

-- Both tuple statements meet the same ABI gate between function and byte preprocessing.
local macro "bypass_abi_decode " form:ident decode:ident : tactic => `(tactic|
  (cases ‹$form _ _ = $form _ _›
   refine .known rfl ?_
   refine .ite (fun free => absurd rfl ($decode free _ _)) fun _ => ?_))

/-- The production stage of `(l, m) = r;`, below any statement `s` that pays for it. -/
private theorem tupleAssign_stage (out : WithinV2 C R p) (s : RawStmt) (ts : List (Option RawExpr)) (r : RawExpr) (st memo)
    (slice : slicedDecode? (.tupleAssign ts r) = none)
    (decode : BypassesAbiDecode C sc st.1 r)
    (low : ∀ ts' r', Prepared C sc st.1 (.tupleAssign ts r) (.tupleAssign ts' r') →
      ArmBounds C R sc ts' (smallerThan s) r') :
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
    (decode : BypassesAbiDecode C sc st.1 r)
    (declared : ∀ r', Prepared C sc st.1 (.tupleDecl vs r) (.tupleDecl vs r') →
      ∀ T x, some (T, x) ∈ vs → (smallerThan s) (.stmt (.decl T x none)))
    (low : ∀ r', Prepared C sc st.1 (.tupleDecl vs r) (.tupleDecl vs r') →
      ArmBounds C R sc (vs.map fun v => v.map fun (_, x) => .name x) (smallerThan s) r') :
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
    (decode : BypassesAbiDecode C sc st.1 r)
    (low : ∀ ts' r', Prepared C sc st.1 (.tupleAssign ts r) (.tupleAssign ts' r') →
      ArmBounds C R sc ts' (smallerThan (.tupleAssign ts r)) r') :
    StmtSelectedDecreasesAt C p (.tupleAssign ts r) sc st memo :=
  Below.transfer (fun K => elabStmtPClosedWith_fallback _ _ _ _ (by simp) slice _ _)
    (tupleAssign_stage out _ ts r st memo slice decode low)

/-- Ordinary tuple declaration after the four preprocessing passes. Its prelude
declares the variables before the tuple arm reads the resulting typing context. -/
theorem tupleDecl (out : WithinV2 C R p) (vs : List (Option (RawTy × String))) (r : RawExpr) (st memo)
    (slice : slicedDecode? (.tupleDecl vs r) = none)
    (decode : BypassesAbiDecode C sc st.1 r)
    (declared : ∀ r', Prepared C sc st.1 (.tupleDecl vs r) (.tupleDecl vs r') →
      ∀ T x, some (T, x) ∈ vs → (smallerThan (.tupleDecl vs r)) (.stmt (.decl T x none)))
    (low : ∀ r', Prepared C sc st.1 (.tupleDecl vs r) (.tupleDecl vs r') →
      ArmBounds C R sc (vs.map fun v => v.map fun (_, x) => .name x) (smallerThan (.tupleDecl vs r)) r') :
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

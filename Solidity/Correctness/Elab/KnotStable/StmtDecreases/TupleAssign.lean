import Solidity.Correctness.Elab.KnotStable.StmtDecreases.TupleCall

/-! `(l, m) = r;` and `(T x, U y) = r;` for every right-hand side that is no `abi.decode`,
which production splits into one declaration or assignment per component. The hoists are
assumed `Within` a chosen relation, as in `Assign`; a prepared argument list is bounded in its
elements and its length, not position by position. `abi.decode` is `Decode`'s. -/
namespace Solidity.ElabAgree.StmtDecreases
open Semantics ElabV2 StmtTraceExistence ElabControlProof

variable {C : Contract} [FreshNames] {k : DecodeKnot C} {B : DecodeSite → Prop}

/-- What binding a tuple to `r` requests, by the form of `r`. -/
structure TupleBelow (C : Contract) (R : RawExpr → RawExpr → Prop) (sc : ElabScope) (direct : Bool)
    (ts : List (Option RawExpr)) (r : RawExpr) (P : Call → Prop) : Prop where
  parts : ∀ es, r = .tuple es → ∀ s, Component direct ts es s → P (.stmt s)
  either : ∀ c a b, r = .ternary c a b → P (.stmt (.ite c [.tupleAssign ts a] [.tupleAssign ts b]))
  args : ∀ f as, r = .call f as → ∀ i, ArgReaches C R as i → P i
  call : ∀ f as, r = .call f as →
    TupleCallBelow C sc ts f as (fun as' => HoistCallTailDecreases.Prepared R as as' ∧ as'.length ≤ as.length) P

omit [FreshNames] in
theorem map_tuple {ts : List (Option RawExpr)} {r : RawExpr} {f : RawExpr → Except String RawExpr} {s' : RawStmt}
    (h : (RawStmt.tupleAssign ts r).mapExprsM f = .ok s') : ∃ ts' r', s' = .tupleAssign ts' r' ∧ f r = .ok r' := by
  obtain ⟨_, _, eq⟩ := bind_ok h
  obtain ⟨_, own, eq⟩ := bind_ok eq
  cases eq
  exact ⟨_, _, rfl, own⟩

theorem bytes_tuple {Γ : ECtx} {ts : List (Option RawExpr)} {r : RawExpr} {s' : RawStmt}
    (h : bytesStmt C Γ (.tupleAssign ts r) = .ok s') : ∃ ts' r', s' = .tupleAssign ts' r' := by
  obtain ⟨_, step, eq⟩ := bind_ok h
  obtain ⟨_, _, rfl, _⟩ := map_tuple step
  cases eq
  exact ⟨_, _, rfl⟩

section Potential
variable {R : RawExpr → RawExpr → Prop} {p : Call → ElabScope → Nat} {s : RawStmt} {sc : ElabScope}

/-- Binding a tuple to any right-hand side. -/
theorem tuple_below (out : Within C R p) (ts : List (Option RawExpr)) (r : RawExpr) (direct : Bool) (st memo)
    (own : TupleBelow C R sc direct ts r fun i => p i sc < p (.stmt s) sc) :
    Below C (knotWith (ElabV3.weightedRank C p) C) (Under C p s sc)
      (fun K => (callBodyRec C K).elabTuple ts r direct) sc st memo := by
  have under {t} (h : p (.stmt t) sc < p (.stmt s) sc) (st memo) : Under C p s sc ⟨.stmt t, sc, st, memo⟩ :=
    Prod.Lex.right _ h
  cases r with
  | tuple es => exact tuple_literal _ _ _ _ _ _ fun t part => under (own.parts es rfl t part)
  | ternary c a b => exact tuple_ternary _ _ _ _ _ _ _ _ (under (own.either c a b rfl))
  | call f as =>
    have call := own.call f as rfl
    refine tuple_call ts f as direct sc st memo
      (fun as' => HoistCallTailDecreases.Prepared R as as' ∧ as'.length ≤ as.length) (args_low out f as (own.args f as rfl))
      (fun _ _ _ _ _ _ run => ⟨HoistCallTailDecreases.prepared_of_outputs (outputs_of out) _ f as _ _ _ _ _ _ run,
        prepared_count _ _ f as _ _ _ _ _ _ run⟩) ?_
    exact ⟨fun as prep _ _ => Prod.Lex.right _ (call.result as prep), fun t x m => under (call.write t x m),
      fun h rest name eq ty y => ⟨under (call.callee h rest name eq ty y).1,
        fun T z e t m n => under ((call.callee h rest name eq ty y).2.capture T z e t m n),
        fun z fail ys cands a b c d => under ((call.callee h rest name eq ty y).2.tree z fail ys cands a b c d)⟩,
      fun free => ⟨fun T z e t m n => under ((call.local_ free).capture T z e t m n),
        fun z fail ys cands a b c d => under ((call.local_ free).tree z fail ys cands a b c d)⟩⟩
  | _ =>
    obtain ⟨rb, shape, _⟩ := tuple_shape C
    refine .transfer (fun K => by rw [shape]) ?_
    unfold elabTupleWith
    tuple_checks
    exact .const _ _ _ _

/-- Production does not treat the tuple from `r` as a decoding: a function in scope is named
`abi.decode`, or the passes leave another shape than `abi.decode(d, (T, U))`. -/
def Undecoded (C : Contract) (sc : ElabScope) (Γ : ECtx) (r : RawExpr) : Prop :=
  sc.funs.all (·.1 != "abi.decode") = true → ∀ r₁ r₂, r.orderNamed sc.funs = .ok r₁ → fnPure C Γ r₁ = .ok r₂ →
    ∀ d ts, r₂ ≠ .call "abi.decode" [d, .tuple ts]

/-- A tuple is decoded or not, by the one outcome of the passes. -/
theorem decode_cases (C : Contract) (sc : ElabScope) (Γ : ECtx) (r : RawExpr) :
    Undecoded C sc Γ r ∨ sc.funs.all (·.1 != "abi.decode") = true ∧
      ∀ r₁ r₂, r.orderNamed sc.funs = .ok r₁ → fnPure C Γ r₁ = .ok r₂ → ∃ d ts, r₂ = .call "abi.decode" [d, .tuple ts] := by
  refine (Classical.em (Undecoded C sc Γ r)).imp_right fun h => ?_
  simp only [Undecoded, Classical.not_forall, Classical.not_not] at h
  obtain ⟨free, r₁, r₂, one, two, d, ts, rfl⟩ := h
  exact ⟨free, fun _ _ a b => by cases one.symm.trans a; cases two.symm.trans b; exact ⟨d, ts, rfl⟩⟩

/-- The production stage of `(l, m) = r;`, below any statement `s` that pays for it. -/
theorem tupleAssign_stage (out : Within C R p) (s : RawStmt) (ts : List (Option RawExpr)) (r : RawExpr) (st memo)
    (slice : slicedDecode? (.tupleAssign ts r) = none)
    (decode : Undecoded C sc st.1 r)
    (low : ∀ ts' r', Prepared C sc st.1 (.tupleAssign ts r) (.tupleAssign ts' r') →
      TupleBelow C R sc false ts' r' fun i => p i sc < p (.stmt s) sc) :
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
    cases ‹RawStmt.tupleAssign _ _ = RawStmt.tupleAssign _ _›
    refine .bind (.const _ _ _ _) fun _ _ _ here => ?_
    cases here
    refine .ite (fun free => absurd rfl (decode free _ _)) fun _ => ?_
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
      cases keeps_loop _ (fun _ _ => by
        dsimp only
        split
        · exact keeps_bind (keeps_throw _) fun _ => keeps_pure _
        · exact keeps_bind (keeps_pure _) fun _ => keeps_pure _) _ _ _ _ _ _ _ _ run
      clear run
    case' h_12 => exact (‹∀ (l : List (Option RawExpr)) (v : RawExpr),
      RawStmt.tupleAssign ts₃ r₃ = .tupleAssign l v → False› _ _ rfl).elim
    all_goals
      repeat refine Below.known rfl ?_
      refine Below.bind (Below.const _ _ _ _) fun _ _ _ run => ?_
      obtain ⟨last, same⟩ := lift_ok run; cases same; clear run
      obtain ⟨ts₄, r₄, rfl, _⟩ := map_tuple last
      have own := low _ _ ⟨_, _, _, first, second, third, last⟩
      refine .bind (.transfer (fun K => by
        rw [StmtConditional.statementPrepare_eq]; unfold hoistStmtWith; rfl) (.const (pure ([], _)) _ _ _))
        fun _ _ _ run => ?_
      cases run
      refine .bind (.const _ _ _ _) fun _ _ _ _ => .bind (.const _ _ _ _) fun _ _ _ _ => ?_
      refine .bind (.transfer (fun K => by rw [StmtConditional.statementFinal_eq]; rfl)
        (tuple_below out _ _ false _ _ own)) fun _ _ _ _ => .const _ _ _ _

/-- **`(l, m) = r;`**, where production decodes no `abi.decode` (`Undecoded`) and `r` is not its slice form. -/
theorem anyTupleAssign (out : Within C R p) (ts : List (Option RawExpr)) (r : RawExpr) (st memo)
    (slice : slicedDecode? (.tupleAssign ts r) = none)
    (decode : Undecoded C sc st.1 r)
    (low : ∀ Γ, Undecoded C sc Γ r → ∀ ts' r', Prepared C sc Γ (.tupleAssign ts r) (.tupleAssign ts' r') →
      TupleBelow C R sc false ts' r' fun i => p i sc < p (.stmt (.tupleAssign ts r)) sc) :
    StmtArmConditional.StmtSelectedDecreasesAt C p (.tupleAssign ts r) sc st memo :=
  Below.transfer (fun K => elabStmtPClosedWith_fallback _ _ _ _ (by simp) slice _ _)
    (tupleAssign_stage out _ ts r st memo slice decode (low _ decode))

/-- The production stage of `(T x, U y) = r;`, below any statement `s` that pays for it. -/
theorem tupleDecl_stage (out : Within C R p) (s : RawStmt) (vs : List (Option (RawTy × String))) (r : RawExpr) (st memo)
    (slice : slicedDecode? (.tupleDecl vs r) = none)
    (decode : Undecoded C sc st.1 r)
    (declared : ∀ T x, some (T, x) ∈ vs → p (.stmt (.decl T x none)) sc < p (.stmt s) sc)
    (low : ∀ r', Prepared C sc st.1 (.tupleDecl vs r) (.tupleDecl vs r') →
      TupleBelow C R sc true (vs.map fun v => v.map fun (_, x) => .name x) r'
        fun i => p i sc < p (.stmt s) sc) :
    Below C (knotWith (ElabV3.weightedRank C p) C) (Under C p s sc)
      (fun K => elabStmtPWith C (callBodyRec C K) (.tupleDecl vs r)) sc st memo := by
  unfold elabStmtPWith
  refine Below.known rfl ?_
  split
  · cases ‹RawStmt.tupleDecl _ _ = RawStmt.tupleAssign _ _›
  · cases ‹RawStmt.tupleDecl _ _ = RawStmt.tupleDecl _ _›; cases slice
  repeat refine Below.known rfl ?_
  refine Below.bind (Below.const _ _ _ _) fun _ _ _ run => ?_
  obtain ⟨first, same⟩ := lift_ok run; cases same; clear run
  obtain ⟨r₁, one, eq⟩ := bind_ok first; cases eq
  repeat refine Below.known rfl ?_
  refine Below.bind (Below.const _ _ _ _) fun _ _ _ run => ?_
  obtain ⟨second, same⟩ := lift_ok run; cases same; clear run
  obtain ⟨r₂, two, eq⟩ := bind_ok second; cases eq
  have decode := fun free => decode free _ _ one two
  dsimp -zeta -zetaHave -iota only
  split
  case h_2 => cases ‹RawStmt.tupleDecl _ _ = RawStmt.tupleAssign _ _›
  case' h_1 =>
    cases ‹RawStmt.tupleDecl _ _ = RawStmt.tupleDecl _ _›
    refine .bind (.const _ _ _ _) fun _ _ _ here => ?_
    cases here
    refine .ite (fun free => absurd rfl (decode free _ _)) fun _ => ?_
  all_goals
    repeat refine Below.known rfl ?_
    refine Below.bind (Below.const _ _ _ _) fun _ _ _ run => ?_
    obtain ⟨third, same⟩ := lift_ok run; cases same; clear run
    obtain ⟨_, step, eq⟩ := bind_ok third
    obtain ⟨r₃, _, eq'⟩ := bind_ok step; cases eq'; cases eq
    refine .bind (.const _ _ _ _) fun _ _ _ here => ?_
    cases here
    refine (fun tail => .ite (fun _ => tail) fun _ => .known rfl tail) ?_
    repeat' first
      | refine Below.known rfl ?_
      | (refine Below.ite (fun test => ?_) (fun test => ?_) <;> try (cases test; done))
    refine Below.bind (Below.const _ _ _ _) fun _ _ _ run => ?_
    obtain ⟨last, same⟩ := lift_ok run; cases same; clear run
    obtain ⟨r₄, _, eq⟩ := bind_ok last; cases eq
    have own := low _ ⟨_, _, _, first, second, third, last⟩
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
    · exact .bind (tuple_below out _ _ true _ _ own) fun _ _ _ _ => .const _ _ _ _

/-- **`(T x, U y) = r;`**, likewise: the variables are declared, then assigned directly. -/
theorem anyTupleDecl (out : Within C R p) (vs : List (Option (RawTy × String))) (r : RawExpr) (st memo)
    (slice : slicedDecode? (.tupleDecl vs r) = none)
    (decode : Undecoded C sc st.1 r)
    (declared : ∀ T x, some (T, x) ∈ vs → p (.stmt (.decl T x none)) sc < p (.stmt (.tupleDecl vs r)) sc)
    (low : ∀ Γ, Undecoded C sc Γ r → ∀ r', Prepared C sc Γ (.tupleDecl vs r) (.tupleDecl vs r') →
      TupleBelow C R sc true (vs.map fun v => v.map fun (_, x) => .name x) r'
        fun i => p i sc < p (.stmt (.tupleDecl vs r)) sc) :
    StmtArmConditional.StmtSelectedDecreasesAt C p (.tupleDecl vs r) sc st memo :=
  Below.transfer (fun K => elabStmtPClosedWith_fallback _ _ _ _ (by simp) slice _ _)
    (tupleDecl_stage out _ vs r st memo slice decode declared (low _ decode))

end Potential

end Solidity.ElabAgree.StmtDecreases

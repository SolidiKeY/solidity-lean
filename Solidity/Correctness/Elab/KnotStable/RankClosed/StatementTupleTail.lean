import Solidity.Correctness.Elab.KnotStable.StmtDecreases.Tuple
import Solidity.Correctness.Elab.KnotStable.HoistCallTailDecreasesV2.Preparation

/-! Ordinary result calls and ternaries in tuple elaboration. The comparisons
are at the requests' readers. The final statement rank supplies the comparisons
and combines these certificates with the dispatch and literal branches. -/
namespace Solidity.ElabKnotLaws.RankClosed.StatementTupleTail
open Semantics ElabV2 ElabAgree StmtTraceExistence StmtDecreases

variable {C : Contract} [FreshNames] {k : DecodeKnot C}
variable {α : Type} [WellFoundedRelation α] {p : Call → ElabScope → α} {bound : α}

/-- The ordinary result request has no result slot and enables tuple targets. -/
abbrev resultRequest (f : String) (args : List RawExpr) : Call :=
  .callRet f args none 256 true false false false

/-- The order on callback sites. -/
abbrev Low (p : Call → ElabScope → α) (bound : α) (site : DecodeSite) : Prop :=
  WellFoundedRelation.rel (p site.entry site.scope) bound

/-- Site comparisons for the actual argument preparation, result call and
assignments. The latter two requests keep the tuple reader. -/
structure CallComparisons (k : DecodeKnot C) (p : Call → ElabScope → α)
    (bound : α) (ts : List (Option RawExpr)) (f : String) (args : List RawExpr)
    (sc : ElabScope) : Prop where
  preparation : ∀ st memo,
    Below C k (Low p bound) (fun K => (callBodyRec C K).hoistCallArgs f args) sc st memo
  result : ∀ st memo P prepared next nextMemo,
    (callBodyRec C k).hoistCallArgs f args sc st memo = .ok (((P, prepared), next), nextMemo) →
    WellFoundedRelation.rel (p (resultRequest f prepared) sc) bound
  write : ∀ prepared st memo Q place rs next nextMemo,
    k (resultRequest f prepared) sc st memo = .ok (((Q, place, rs), next), nextMemo) →
    rs.length = ts.length →
    ∀ t r ty, (some t, (r, ty)) ∈ ts.zip rs →
    WellFoundedRelation.rel (p (.stmt (.assign t (.name (toString r)))) sc) bound

/-- Preparation can be certified by comparing sites of the landed v2 trace at
their recorded readers. -/
theorem preparation_of_reached (f : String) (args : List RawExpr) (sc st memo)
    (low : ∀ site, DecodeReachedV2 k (fun K => (callBodyRec C K).hoistCallArgs f args)
      sc st memo site → Low p bound site) :
    Below C k (Low p bound) (fun K => (callBodyRec C K).hoistCallArgs f args) sc st memo := by
  obtain ⟨sites, traced⟩ := hoistCallArgs_trace_v2 C k f args sc st memo
  exact ⟨sites, traced, fun site member => low site ⟨sites, traced, member⟩⟩

open HoistCallTailDecreases (Requests)

/-- The syntax-directed preparation comparisons cover each operand's requests
and the deferred memory-copy declarations. Both keep the tuple reader. -/
theorem preparation_of_requests {R : RawExpr → RawExpr → Prop}
    (f : String) (args : List RawExpr) (sc st memo)
    (outputs : ∀ e, ElabControlProof.Obs ((callBodyRec C k).hoist e) (fun out => R e out.2))
    (operand : ∀ e ∈ args, ∀ i, Requests C R e i → WellFoundedRelation.rel (p i sc) bound)
    (deferredCopy : C.evalOrder.binaryLeftToRight = true →
      f = "constructor" ∨ sc.funs.any (·.1 == f) = true → ∀ T y x, WellFoundedRelation.rel
      (p (.stmt (.declMemory T y (some (.name x)))) sc) bound) :
    Below C k (Low p bound) (fun K => (callBodyRec C K).hoistCallArgs f args) sc st memo := by
  obtain ⟨sites, traced, low⟩ := HoistCallTailDecreases.arguments_coveredV2
    (P := Low p bound) (fun K => (callBodyRec C K).hoist) f args st memo
    (fun e he state store =>
      (HoistCallTailDecreases.hoist_covered outputs e sc state store).mono (by
        rintro ⟨i, _, _, _⟩ ⟨rfl, request⟩
        exact operand e he i request))
    (fun order declared T y x _ _ => deferredCopy order declared T y x)
  exact ⟨sites, .ofV1 traced, low⟩

/-- A tuple branch described by its reached sites can use the existing tuple
trace when assembling certificates at the final rank. -/
theorem of_reached (ts : List (Option RawExpr)) (rhs : RawExpr) (direct : Bool)
    (sc st memo)
    (low : ∀ site, DecodeReachedV2 k (fun K => (callBodyRec C K).elabTuple ts rhs direct)
      sc st memo site → Low p bound site) :
    Below C k (Low p bound) (fun K => (callBodyRec C K).elabTuple ts rhs direct) sc st memo := by
  obtain ⟨sites, traced⟩ := tuple_trace_v2 C k ts rhs direct sc st memo
  exact ⟨sites, traced, fun site member => low site ⟨sites, traced, member⟩⟩

/-- Both production dispatch probes miss at the context left by the target
checks. Empty indirect arguments satisfy the first field vacuously. -/
structure FallThrough (C : Contract) (sc : ElabScope) (Γ : ECtx)
    (f : String) (args : List RawExpr) : Prop where
  value : (f == callValueName) = true → ∀ h rest, args = h :: rest → fnTyOfExpr C Γ h = none
  named : sc.funs.all (·.1 != f) = true → fnTyOf? C Γ f = none

private def ordinaryRun (K : DecodeKnot C) (ts : List (Option RawExpr))
    (f : String) (args : List RawExpr) (reverseWrites : Bool) : ElabM (SProg C) := do
  unless (castTy? f).isNone do
    throw s!"{f}(…): the right-hand side of a tuple assignment is a call of a function"
  let (P, prepared) ← (callBodyRec C K).hoistCallArgs f args
  let (Q, _, rs) ← K (resultRequest f prepared)
  unless rs.length == ts.length do throw s!"{f} returns {rs.length} values, not {ts.length}"
  for (r, ty) in rs do declare C (toString r) ty
  let pairs := if reverseWrites then (ts.zip rs).reverse else ts.zip rs
  let R ← elabStmtsPWith C (fun s => K (.stmt s)) (pairs.filterMap fun (t, (r, _)) =>
    t.map fun t => .assign t (.name (toString r)))
  pure (P ++ Q ++ R)

private theorem ordinary
    (bounds : ∀ Γ, FallThrough C sc Γ f args → (castTy? f).isNone = true →
      CallComparisons k p bound ts f args sc)
    (reverseWrites : Bool) (st : ECtx × Nat) (memo) (fall : FallThrough C sc st.1 f args) :
    Below C k (Low p bound) (fun K => ordinaryRun K ts f args reverseWrites) sc st memo := by
  unfold ordinaryRun
  refine .ite (fun allowed => .known rfl ?_) fun _ => .refused _ _ _ _ _
  have b := bounds st.1 fall allowed
  refine .bind (b.preparation st memo)
    fun ⟨P, prepared⟩ afterPrep prepMemo prep => ?_
  refine .bind (.call (resultRequest f prepared) sc afterPrep prepMemo (b.result _ _ _ _ _ _ prep))
    fun ⟨Q, place, rs⟩ afterCall callMemo returned => ?_
  refine .ite (fun arity => .known rfl ?_) fun _ => .refused _ _ _ _ _
  refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
  refine .bind (stmts_below _ sc _ _ fun s member _ _ => ?_) fun _ _ _ _ => .const _ _ _ _
  obtain ⟨⟨target, r, ty⟩, paired, emitted⟩ := List.mem_filterMap.mp member
  cases target with
  | none => cases emitted
  | some t =>
    cases emitted
    apply b.write prepared afterPrep prepMemo Q place rs afterCall callMemo returned (by simpa using arity)
    split at paired
    · exact List.mem_reverse.mp paired
    · exact paired

private theorem namedTail
    (ts : List (Option RawExpr)) (f : String) (args : List RawExpr) (reverseWrites : Bool)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (bounds : ∀ Γ, FallThrough C sc Γ f args → (castTy? f).isNone = true →
      CallComparisons k p bound ts f args sc)
    (valueMiss : (f == callValueName) = true →
      ∀ h rest, args = h :: rest → fnTyOfExpr C st.1 h = none)
    (dispatch : ∀ ty, sc.funs.all (·.1 != f) = true → fnTyOf? C st.1 f = some ty →
      Below C k (Low p bound)
        (fun K => fnTupleDispatchWith C (ElabRefine.prodOf K) ts f ty args) sc st memo) :
    Below C k (Low p bound) (fun K => do
      if (← read).funs.all (·.1 != f) then
        if let some ty := fnTyOf? C (← ctx) f then
          return ← fnTupleDispatchWith C (ElabRefine.prodOf K) ts f ty args
      ordinaryRun K ts f args reverseWrites) sc st memo := by
  refine Below.known (F := read) rfl ?_
  refine .ite (fun free => ?_) fun declared => ?_
  · refine Below.known (F := ctx) rfl ?_
    cases found : fnTyOf? C st.1 f with
    | none =>
      exact .known rfl (ordinary bounds reverseWrites st memo ⟨valueMiss, fun _ => found⟩)
    | some ty =>
      exact .bind (dispatch ty free found) fun _ _ _ _ => .const _ _ _ _
  · exact .known rfl (ordinary bounds reverseWrites st memo ⟨valueMiss, fun h => (declared h).elim⟩)

/-- The call-shaped tuple branch. Each dispatch certificate covers its
production continuation. On fall-through the cast test precedes preparation. -/
theorem call (ts : List (Option RawExpr)) (f : String) (args : List RawExpr) (direct : Bool)
    (sc st memo) (bounds : ∀ Γ, FallThrough C sc Γ f args → (castTy? f).isNone = true →
      CallComparisons k p bound ts f args sc)
    (valueDispatch : ∀ h rest ty, f = callValueName → args = h :: rest →
      ∀ (st : ECtx × Nat) memo, fnTyOfExpr C st.1 h = some ty →
      Below C k (Low p bound) (fun K => do
        let y := toString (← freshCapture "se")
        let P ← elabStmtsPWith C (fun s => K (.stmt s)) [.decl (.named ty) y (some h)]
        return P ++ (← fnTupleDispatchWith C (ElabRefine.prodOf K) ts y ty rest)) sc st memo)
    (namedDispatch : ∀ ty (st : ECtx × Nat) memo, sc.funs.all (·.1 != f) = true →
      fnTyOf? C st.1 f = some ty →
      Below C k (Low p bound)
        (fun K => fnTupleDispatchWith C (ElabRefine.prodOf K) ts f ty args) sc st memo) :
    Below C k (Low p bound) (fun K => (callBodyRec C K).elabTuple ts (.call f args) direct)
      sc st memo := by
  change Below C k (Low p bound)
    (fun K => elabTupleWith C (callBodyRec C K) (ElabRefine.prodOf K) ts (.call f args) direct)
    sc st memo
  unfold elabTupleWith
  tuple_checks
  rename_i checkedState checkedMemo nonLocal primitive aliasOK distinctOK
  let reverseWrites := primitive && (ts.filterMap id).all elabTupleWith.stableTarget &&
    (nonLocal > 1 || ((ts.filterMap id).map (·.toStr)).eraseDups.length != (ts.filterMap id).length)
  refine .ite (fun reserved => ?_) fun other => ?_
  · cases args with
    | nil =>
      exact Below.known (F := pure PUnit.unit) rfl (namedTail ts f [] reverseWrites sc checkedState checkedMemo bounds (by simp)
        (fun ty => namedDispatch ty checkedState checkedMemo))
    | cons h rest =>
      refine Below.known (F := ctx) rfl ?_
      cases found : fnTyOfExpr C checkedState.1 h with
      | none =>
        have miss : (f == callValueName) = true → ∀ a as, h :: rest = a :: as →
            fnTyOfExpr C checkedState.1 a = none := by
          intro _ a as same
          cases same
          exact found
        exact Below.known (F := pure PUnit.unit) rfl (namedTail ts f (h :: rest) reverseWrites sc checkedState checkedMemo bounds miss
          (fun ty => namedDispatch ty checkedState checkedMemo))
      | some ty =>
        exact valueDispatch h rest ty (eq_of_beq reserved) rfl checkedState checkedMemo found
  · exact Below.known (F := pure PUnit.unit) rfl (namedTail ts f args reverseWrites sc checkedState checkedMemo bounds
      (fun h => (other h).elim) (fun ty => namedDispatch ty checkedState checkedMemo))

/-- After target validation, both function-value probes miss. The ordinary
comparisons are required only if the cast check succeeds. -/
theorem callOrdinary (ts : List (Option RawExpr)) (f : String) (args : List RawExpr)
    (direct : Bool) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (fall : FallThrough C sc st.1 f args)
    (bounds : (castTy? f).isNone = true → CallComparisons k p bound ts f args sc) :
    Below C k (Low p bound) (fun K => (callBodyRec C K).elabTuple ts (.call f args) direct)
      sc st memo := by
  have synthKeeps (e : RawExpr) : Keeps (synthM C e) := by
    refine keeps_bind ?_ fun _ => keeps_bind ?_ fun _ => keeps_pure _
    · intro _ _ _ _ _ _ run
      cases run
      rfl
    · intro _ _ _ _ _ _ run
      exact (lift_ok run).2
  change Below C k (Low p bound)
    (fun K => elabTupleWith C (callBodyRec C K) (ElabRefine.prodOf K) ts (.call f args) direct)
    sc st memo
  unfold elabTupleWith
  refine .bind (.const _ _ _ _) fun counts checkedState checkedMemo checks => ?_
  have same := keeps_loop _ (fun _ _ => by
    repeat' first
      | exact keeps_pure _
      | exact keeps_throw _
      | exact synthKeeps _
      | (refine keeps_loop _ (fun _ _ => ?_) _ _)
      | (refine keeps_bind ?_ fun _ => ?_)
      | dsimp only
      | split) _ _ _ _ _ _ _ _ checks
  cases same
  obtain ⟨nonLocal, primitive⟩ := counts
  refine .ite (fun _ => .refused _ _ _ _ _) fun _ => .known rfl ?_
  refine .ite (fun _ => .known rfl ?_) fun _ => .refused _ _ _ _ _
  dsimp only
  let reverseWrites := primitive && (ts.filterMap id).all elabTupleWith.stableTarget &&
    (nonLocal > 1 || ((ts.filterMap id).map (·.toStr)).eraseDups.length != (ts.filterMap id).length)
  have noNamed : ∀ ty, sc.funs.all (·.1 != f) = true → fnTyOf? C st.1 f = some ty →
      False := fun _ free hit => by rw [fall.named free] at hit; cases hit
  have suffix := namedTail (k := k) (p := p) (bound := bound) ts f args reverseWrites sc st checkedMemo
    (fun _ _ => bounds) fall.value
    (fun ty free hit => (noNamed ty free hit).elim)
  refine .ite (fun reserved => ?_) fun _ => .known rfl suffix
  cases args with
  | nil => exact .known rfl suffix
  | cons h rest =>
    refine Below.known (F := ctx) rfl ?_
    simp only [fall.value reserved h rest rfl]
    exact .known rfl suffix

/-- After the common target checks, the ternary requests a single conditional
with the original targets in both branches, at the tuple's own reader. -/
theorem ternary (ts : List (Option RawExpr)) (c a b : RawExpr) (direct : Bool)
    (sc st memo) (conditional : WellFoundedRelation.rel
      (p (.stmt (.ite c [.tupleAssign ts a] [.tupleAssign ts b])) sc) bound) :
    Below C k (Low p bound)
      (fun K => (callBodyRec C K).elabTuple ts (.ternary c a b) direct) sc st memo := by
  change Below C k (Low p bound)
    (fun K => elabTupleWith C (callBodyRec C K) (ElabRefine.prodOf K) ts (.ternary c a b) direct)
    sc st memo
  unfold elabTupleWith
  tuple_checks
  exact stmts_below _ sc _ _ fun _ member _ _ => List.mem_singleton.mp member ▸ conditional

/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementTupleTail.callOrdinary' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms callOrdinary

/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementTupleTail.call' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms call

/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementTupleTail.ternary' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ternary

end Solidity.ElabKnotLaws.RankClosed.StatementTupleTail

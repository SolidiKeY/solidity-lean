import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementTupleCallReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementTupleSites

/-!
# Comparisons at the two guarded tuple dispatch routes

`capture_le` bounds a capture at the original parent and reader. `tree_iff`
identifies the exact candidate bound using the scan and capture outputs.
`namedDrops` and `valueDrops` give the corresponding cases of
`StatementTupleSites.Drops` using strict-descent transfers at those sites.
Assembling tuple fields via `StatementTupleSites.fields` still takes
`AnyHoistV2.WithinV2` at the chosen potential and drops for the other sites.
-/
namespace Solidity.ElabKnotLaws.RankClosed.TupleDispatchComparisons
open Semantics ElabV2 ElabV3 ElabAgree ElabAgree.CallDispatchConditional CallArm DispatchReserve
open ElabAgree.StmtDecreases (Prepared)
open EntryStatementTuples (Assigns Runs Weighs)
open LoopCodings (peak_le)
open StatementTupleDispatch (Miss Signature failure tree)
open StatementTupleEntry (AfterAbi)
open StatementTupleSites (Arrives Dispatch Routed)

variable [FreshNames] {C : Contract} {R : RawExpr → RawExpr → Prop} {S : ElabScope → Scheme}
  {sc : ElabScope} {s : RawStmt} {direct : Bool} {ts : List (Option RawExpr)} {st : ECtx × Nat}
  {f h ty : String} {args rest actuals : List RawExpr} {ps rs : List String} {cands : List (String × Nat)}
  {pre : List RawStmt} {tag : RawExpr} {i : Call}

private theorem prepared {r : RawExpr} (arrives : Arrives C sc s direct ts st r) :
    ∃ Γ s', Prepared C sc Γ s s' ∧ Assigns s' direct ts r := by
  have after {Γ s s'} : AfterAbi C sc Γ s s' → Prepared C sc Γ s s' :=
    fun ⟨_, _, _, ⟨_, order, fn⟩, _, bytes, narrow⟩ => ⟨_, _, _, order, fn, bytes, narrow⟩
  cases arrives with
  | decl _ _ passes => exact ⟨_, _, after passes, .decl _ _⟩
  | assign _ _ passes => exact ⟨_, _, after passes, .assign _ _⟩

/-- Captures cost no more than the original tuple statement. -/
theorem capture_le (W : Weighs C R S sc) (arrives : Arrives C sc s direct ts st (.call f args))
    (runs : Runs C sc f args h ty rest)
    (captured : ElabAgree.Out sc (dispatchCaptures C (.name h) ty ps rest) (pre, tag, actuals))
    {t : RawStmt} (member : t ∈ pre) :
    value S (.stmt t) sc ≤ value S (.stmt s) sc := by
  obtain ⟨_, _, prep, form⟩ := prepared arrives
  have rhs := (peak_le.mp (W.passes prep)).1 (.call f args) (by cases form <;> simp [RawStmt.exprs])
  have shape := dispatchCaptures_shape C sc _ ty ps rest _ captured
  have captures := shape_captures shape (Operand rest) (.inr ⟨h, rfl⟩)
    (fun _ => .inl) (fun x => .inr ⟨x, rfl⟩)
  have arguments : exprPotentials (S sc).w rest ≤ exprPotentials (S sc).w args :=
    potentials_le _ _ _ fun a m => argument_le _ (by cases runs <;> first | exact m | exact .tail _ m)
  calc
    value S (.stmt t) sc ≤ exprPotentials (S sc).w rest :=
      DispatchReserve.capture_le W.light (captures.1 t member)
    _ ≤ exprPotentials (S sc).w args := arguments
    _ ≤ exprPotential (S sc).w (.call f args) := Nat.le_add_left _ _
    _ ≤ LoopCodings.peak (exprPotential (S sc).w) s := rhs
    _ ≤ value S (.stmt s) sc :=
      Nat.le_trans (Nat.le_add_right _ _) (statement_le_iff.mp (Nat.le_refl _)).1

/-- Each candidate's call charge fits the source tuple statement at the dispatch reader. -/
def CandidateBound (S : ElabScope → Scheme) (s : RawStmt) (sc : ElabScope)
    (cands : List (String × Nat)) : Prop :=
  ∀ c ∈ cands, (S sc).w.call c.1 ≤ value S (.stmt s) sc

/-- At the original parent, the actual dispatch tree stays exactly when each scanned candidate fits. -/
theorem tree_iff (W : Weighs C R S sc) (arrives : Arrives C sc s direct ts st (.call f args))
    (runs : Runs C sc f args h ty rest) (_signature : Signature C ty ts rest ps rs)
    (_scan : ElabAgree.Out sc (internalDispatchCandidates C sc h ty) cands)
    (captured : ElabAgree.Out sc (dispatchCaptures C (.name h) ty ps rest) (pre, tag, actuals)) :
    value S (.stmt (tree ts tag actuals cands (failure sc))) sc ≤ value S (.stmt s) sc ↔
      CandidateBound S s sc cands := by
  obtain ⟨_, _, prep, form⟩ := prepared arrives
  exact StatementTupleCallReserve.chain_iff W prep form runs captured

/-- Candidate bounds supplied at successful scans and captures of a typed dispatch. -/
def Bounds (C : Contract) (S : ElabScope → Scheme) (s : RawStmt) (sc : ElabScope)
    (ts : List (Option RawExpr)) (h ty : String) (args : List RawExpr) : Prop :=
  ∀ {ps rs cands pre tag actuals}, Signature C ty ts args ps rs →
    ElabAgree.Out sc (internalDispatchCandidates C sc h ty) cands →
    ElabAgree.Out sc (dispatchCaptures C (.name h) ty ps args) (pre, tag, actuals) →
    CandidateBound S s sc cands

private theorem dispatch_le (W : Weighs C R S sc) (arrives : Arrives C sc s direct ts st (.call f args))
    (runs : Runs C sc f args h ty rest) (bounds : Bounds C S s sc ts h ty rest)
    (q : Dispatch C sc ts h ty rest i) :
    value S i sc ≤ value S (.stmt s) sc := by
  cases q with
  | capture _ _ captured member => exact capture_le W arrives runs captured member
  | tree sig scan captured => exact (tree_iff W arrives runs sig scan captured).mpr (bounds sig scan captured)

variable {α : Type} [WellFoundedRelation α] {p : Call → ElabScope → α}

/-- Transfer a non-rise to strict descent at this arrived and routed pair. -/
abbrev Transfer (S : ElabScope → Scheme) (p : Call → ElabScope → α) (s : RawStmt) (sc : ElabScope)
    (i : Call) : Prop :=
  value S i sc ≤ value S (.stmt s) sc → WellFoundedRelation.rel (p i sc) (p (.stmt s) sc)

/-- The named-dispatch case of `StatementTupleSites.Drops`. -/
theorem namedDrops (W : Weighs C R S sc) (arrives : Arrives C sc s direct ts st (.call f args))
    (miss : Miss C st.1 f args) (free : sc.funs.all (·.1 != f) = true)
    (typed : fnTyOf? C st.1 f = some ty) (bounds : Bounds C S s sc ts f ty args)
    (transfer : Routed C sc st direct ts (.call f args) i → Transfer S p s sc i)
    (q : Dispatch C sc ts f ty args i) :
    WellFoundedRelation.rel (p i sc) (p (.stmt s) sc) :=
  transfer (.namedDispatch miss free typed q) (dispatch_le W arrives (.named free typed) bounds q)

/-- The computed-dispatch case of `StatementTupleSites.Drops`. -/
theorem valueDrops {callee : RawExpr}
    (W : Weighs C R S sc) (arrives : Arrives C sc s direct ts st (.call callValueName (callee :: rest)))
    (typed : fnTyOfExpr C st.1 callee = some ty)
    (bounds : Bounds C S s sc ts (CallArm.seName st.2) ty rest)
    (transfer : Routed C sc st direct ts (.call callValueName (callee :: rest)) i → Transfer S p s sc i)
    (q : Dispatch C sc ts (CallArm.seName st.2) ty rest i) :
    WellFoundedRelation.rel (p i sc) (p (.stmt s) sc) :=
  transfer (.valueDispatch typed q) (dispatch_le W arrives (.value st.2 typed) bounds q)

section Held
open StatementTupleCallReserve (dispatcher dispatch_rises here pairTy pointers source)
open StatementTupleEntry (Targets)

private abbrev places : List (Option RawExpr) := [some (.name "x"), some (.name "y")]
private abbrev candidates : List (String × Nat) := [(callValueName, 1)]
/-- The request of the singleton named-dispatch witness. -/
abbrev heldRequest : Call := .stmt (tree places (.name "f") [] candidates (failure here))

private theorem arrival :
    Arrives dispatcher here source false places (pointers, 0) (.call "f" []) := by
  refine .assign (by intro es eq; cases eq) (by
    intro view rest eq
    have name := congrArg (fun | .call f _ => f | _ => "") eq
    exact (by decide : "f" ≠ "#sliceDecode") name)
    ⟨Targets.assign places, .call "f" [], source, ⟨source, rfl, ?_⟩, ?_, ?_, ?_⟩
  · simp only [Targets.stmt, RawStmt.mapExprsM, List.mapM_cons, List.mapM_nil, Option.mapM]
    rw [(fnPure_other dispatcher pointers).2.1, (fnPure_other dispatcher pointers).2.1, fnPure_call_nil]
    rfl
  · intro d ts selected
    cases selected
  · simp only [source, Targets.stmt, bytesStmt, RawStmt.mapExprsM, List.mapM_cons, List.mapM_nil, Option.mapM]
    rw [(bytesPure_other dispatcher pointers).2.1, (bytesPure_other dispatcher pointers).2.1,
      bytesPure_call dispatcher pointers _ _ (by decide)]
    rfl
  · simp only [RawStmt.mapExprsM, List.mapM_cons, List.mapM_nil, Option.mapM]
    rw [(narrowPure_other dispatcher here.unchecked pointers).2.1,
      (narrowPure_other dispatcher here.unchecked pointers).2.1, narrowPure_call]
    rfl

private theorem request_tree (canon : canonFnTy [] pairTy = pairTy) :
    Dispatch dispatcher here places "f" pairTy [] heldRequest := by
  have parts : fnParts? pairTy = some ([], ["uint", "uint"], false) :=
    Correctness.Lowering.Total.FunctionTypeParserLaws.fnParts?_fnTyStr false (by simp) (by decide)
  have modelled : (fnCompTy? dispatcher "uint").isNone = false := by
    rw [fnCompTy?, show fnTy? "uint" = false from rfl,
      show PrimTy.ofName? "uint" = some .uint by decide, if_neg (by decide)]
    split <;> simp_all
  refine .tree ⟨parts, rfl, rfl, rfl, ?_⟩ ⟨(pointers, 0), {}, (pointers, 0), {}, ?_⟩
    ⟨(pointers, 0), {}, (pointers, 0), {}, rfl⟩
  · simp only [List.find?, modelled, Bool.false_and]
  · have one : dispatcher.funs.zipIdx =
        [((callValueName, { params := [], rets := [("a", .prim .uint), ("b", .prim .uint)], body := [] }), 0)] := rfl
    have sig : FunDecl.sigTy? dispatcher
        { params := [], rets := [("a", .prim .uint), ("b", .prim .uint)], body := [] } = some pairTy := by
      simp only [FunDecl.sigTy?, List.mapM_nil, List.mapM_cons]
      exact congrArg some canon
    have scan : (fnInternal dispatcher callValueName && some pairTy == some pairTy &&
        fnReachable dispatcher callValueName) = true := by
      rw [show fnInternal dispatcher callValueName = true by decide,
        show fnReachable dispatcher callValueName = true by decide]
      simp
    unfold internalDispatchCandidates
    simp only [one, List.forIn_cons, List.forIn_nil, sig, scan]
    rfl

/-- At `(x, y) = f()`, the named route requests the tree with tag test
`f == 1`, success branch `(x, y) = #callValue()`, and failure branch
`revert`. The singleton candidate must fit the original assignment at
`here`. Both held components rise at this guarded pair. The separately
landed `dispatch_rises` supplies the typing and rise and also proves a
`Reached` witness. The arrival and routed pair are proved here. -/
theorem held_named_rises (canon : canonFnTy [] pairTy = pairTy) (rc : PanicProducerRec dispatcher) :
    StatementTupleSites.Related dispatcher R source here heldRequest here ∧
      value leading (.stmt source) here < value leading heldRequest here ∧
      value payment (.stmt source) here < value payment heldRequest here := by
  obtain ⟨free, typed, _, _, lead, pay⟩ := dispatch_rises (R := R) canon rc 0 {}
  exact ⟨.direct (.routed arrival (.namedDispatch (by intro h rest _ eq; cases eq) free typed
    (request_tree canon))), lead, pay⟩

end Held

/-- info: 'Solidity.ElabKnotLaws.RankClosed.TupleDispatchComparisons.capture_le' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms capture_le

/-- info: 'Solidity.ElabKnotLaws.RankClosed.TupleDispatchComparisons.tree_iff' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms tree_iff

/-- info: 'Solidity.ElabKnotLaws.RankClosed.TupleDispatchComparisons.namedDrops' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms namedDrops

/-- info: 'Solidity.ElabKnotLaws.RankClosed.TupleDispatchComparisons.valueDrops' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms valueDrops

/-- info: 'Solidity.ElabKnotLaws.RankClosed.TupleDispatchComparisons.held_named_rises' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms held_named_rises

end Solidity.ElabKnotLaws.RankClosed.TupleDispatchComparisons

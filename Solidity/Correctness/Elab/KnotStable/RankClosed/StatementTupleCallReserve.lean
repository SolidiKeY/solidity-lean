import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryStatementTuples
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryStatementWrites

/-!
# Tuple statements without a decode, at the reserved rank

`EntryStatementTuples.Reached` lists what a tuple statement whose right side does not decode requests, and
`reached_le` compares each request with the statement at a scheme that meets `Weighs` and `Covers`. Here
are both conditions at `DispatchReserve.leading` and `payment`, where only `#callValue` has a reserve and
every other head is free. `EntryStatementTuples.entry_le` has other schemes, whose heads cost what
their calls do. The lemmas hold for every reserve `r` and scope-dependent charge `u` with `Charges r u`.

| Request of a tuple statement | Comparison |
|---|---|
| any in `Reached`, if `Covers` holds | `weighs` with `reached_le`; the pair of components: `rank_reached` |
| a hoist request of an argument, or a capture, if the call is charged | strict: `operand_drops` |
| the `.callRet`, if its name is charged and is not `#callValue` | strict: `result_drops` |
| the chain of a dispatch through any name | exactly if no candidate costs more: `chain_iff` |
| the chain of a dispatch through `#callValue` | no condition: `callValue_covers` |

**The named hypothesis** `OutputsKeep`: a value that the relation `R` gives costs no more than its source.

**The residual** is `Covers` at a name other than `#callValue`, which `held` does not make pay for the
candidates. `covers_held` has it where they are free, and `Free` gives that at both components: none is
named `#callValue`, `#slice` or `#sliceCopy`. Without a condition the comparison is false
(`dispatch_rises`, given that `canonFnTy` keeps `pairTy`): a dispatch in `Reached` costs more than its
statement at both components. The dispatch writes that chain, but the checks of the targets are not run
there. Its contract is raw syntax; that a parsed source can name a function so is not claimed.

Not here: `Solidity.Goals.elabKernelTotal` is not proved. The decoding forms are left out, and so is a last
component where both components tie. No strict drop here comes from a loop unit.
-/
namespace Solidity.ElabKnotLaws.RankClosed.StatementTupleCallReserve
open Semantics ElabV2 ElabV3 ElabAgree ElabAgree.CallDispatchConditional CallArm DispatchReserve
open ElabAgree.StmtDecreases (Prepared)
open ElabAgree.HoistCallTailDecreases (Requests)
open EntryStatementTuples (Assigns Runs Reached Weighs Dispatched Covers reached_le chain_below)
open LoopCodings (peak_le)
open OutputCodings (count)
open LoopPayment (hoistWeights)
open SlicePayment (sliced)
open StatementLexLift (Stays stays_nat_iff)
open StatementTupleDispatch (Signature tree failure)
open StatementTupleTail (resultRequest)
open TryPushCodings (Written)

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {S : ElabScope → Scheme} {sc : ElabScope}
  {r : Nat} {u : ElabScope → String → Nat} {p : Part} {ts : List (Option RawExpr)}
  {rhs : RawExpr} {direct : Bool} {i : Call} {f : String} {args : List RawExpr}

/-- The conditions on a scope-dependent charge `u`: the names that the passes write are free, and the
reserve `r` bounds it. -/
structure Charges (r : Nat) (u : ElabScope → String → Nat) : Prop where
  free : ∀ sc f, Written f → u sc f = 0
  low : ∀ sc f, u sc f ≤ r

/-- The charge of `DispatchReserve.leading`. -/
theorem leading_charges : Charges 1 LeadingCount.lead :=
  ⟨fun _ _ h => LeadingCount.lead_other (PassCodings.coding_unwritten h), fun _ f => (charges_low f).1⟩

/-- The charge of `DispatchReserve.payment`. -/
theorem payment_charges : Charges 3 fun _ => sliced hoistWeights.call where
  free _ f h := if lit : f = bytesLitName then lit ▸ by decide else
    PassPaymentCharges.sliced_free.free f h lit
  low sc f := (charges_low (sc := sc) f).2

/-- **The hypothesis on the output relation**: a hoisted value costs no more than its source. -/
abbrev OutputsKeep (S : Scheme) (R : RawExpr → RawExpr → Prop) : Prop :=
  ∀ e a, R e a → exprPotential S.w a ≤ exprPotential S.w e

/-- The reserve leaves the names that the passes write free. -/
theorem Charges.reserved_free (H : Charges r u) (sc : ElabScope) {f : String} (h : Written f) :
    charge (· = callValueName) r (u sc) f = 0 :=
  (if_neg fun eq => callable_written f h (.inl eq)).trans (H.free sc f h)

variable [FreshNames] {Γ : ECtx} {s s' : RawStmt}

/-- **The reserved schemes meet the conditions of `reached_le`**, given the hypothesis on outputs. -/
theorem weighs (H : Charges r u) (keep : OutputsKeep (held r u p sc) R) : Weighs C R (held r u p) sc where
  light := scheme_light ..
  enter f := by
    by_cases eq : f = callValueName
    · subst eq; exact Nat.le_of_eq held_enter.symm
    · simp only [held, scheme_call, if_neg eq]; exact Nat.zero_le _
  literal := by simpa only [held, scheme_call] using H.reserved_free sc (.fixed (by decide))
  passes prep := match p with
    | .leading => PassCodings.prepared_peak (g := count (charge (· = callValueName) r (u sc)))
        (TryPushCodings.count_conditions fun f h => H.reserved_free sc h) prep
    | .payment => PassPaymentCharges.prepared_peak (u := charge (· = callValueName) r (u sc))
        ⟨fun f h _ => H.reserved_free sc h⟩ prep
  asks {a i} q := by
    have shape := EntryStatementWrites.requests_shape q
    cases p with
    | leading =>
      refine Nat.le_trans (Nat.le_of_eq ?_) (TryPushCodings.requests_le (g := count (charge _ r (u sc)))
        (TryPushCodings.count_conditions fun f h => H.reserved_free sc h) keep q)
      rcases shape with ⟨e, rfl⟩ | ⟨s, rfl, none⟩
      · rfl
      · simp only [value, Scheme.weight, none, LoopCodings.most, held, scheme, Nat.zero_mul, Nat.add_zero,
          Nat.max_zero, TryPushCodings.asked]
    | payment =>
      have same : value (held r u .payment) i sc = value (held r (fun _ => u sc) .payment) i sc := by
        cases i <;> rfl
      rw [same, (general (u sc) i sc).2 shape]
      exact stays_nat_iff.mp (LoopPaymentCharges.requests_stays (sc := sc) (C := C)
        (H.reserved_free sc (.fixed (by decide))) keep q)
  keeps := keep

/-- The prepared right side costs no more than the statement. -/
private theorem source_le (W : Weighs C R S sc) (prep : Prepared C sc Γ s s') (form : Assigns s' direct ts rhs) :
    exprPotential (S sc).w rhs ≤ value S (.stmt s) sc :=
  Nat.le_trans ((peak_le.mp (W.passes prep)).1 rhs (by cases form <;> simp [RawStmt.exprs]))
    (Nat.le_trans (Nat.le_add_right _ _) (statement_le_iff.mp (Nat.le_refl _)).1)

/-! ## The chain of a dispatch -/

/-- **The chain of a dispatch, exactly**: at a scheme with these conditions it costs no more than the
tuple statement if and only if no candidate does. -/
theorem chain_iff (W : Weighs C R S sc) {h ty : String} {rest as pre ps rs tag cands}
    (prep : Prepared C sc Γ s s') (form : Assigns s' direct ts (.call f args))
    (runs : Runs C sc f args h ty rest) (sig : Signature C ty ts rest ps rs)
    (scan : ElabAgree.Out sc (internalDispatchCandidates C sc h ty) cands)
    (run : ElabAgree.Out sc (dispatchCaptures C (.name h) ty ps rest) (pre, tag, as)) :
    value S (.stmt (tree ts tag as cands (failure sc))) sc ≤ value S (.stmt s) sc ↔
      ∀ c ∈ cands, (S sc).w.call c.1 ≤ value S (.stmt s) sc := by
  constructor
  · intro low
    clear scan
    replace low := Nat.le_trans (Nat.le_add_right _ _) low
    induction cands with
    | nil => exact nofun
    | cons c cs ih =>
      have blocks := (weight_le.mp low).2.2
      simp only [List.foldr_cons, RawStmt.blocks, List.forall_mem_cons, List.not_mem_nil,
        false_implies, implies_true, and_true] at blocks
      refine List.forall_mem_cons.mpr ⟨?_, ih blocks.2⟩
      exact Nat.le_trans (Nat.le_add_right _ _)
        ((weight_le.mp blocks.1).1 (.call c.1 as) (List.mem_append_right _ (.head _)))
  · intro calls
    have own e he := Nat.le_trans ((peak_le.mp (W.passes prep)).1 e he)
      (Nat.le_trans (Nat.le_add_right _ _) (statement_le_iff.mp (Nat.le_refl (value S (.stmt s) sc))).1)
    refine chain_below W run (Nat.le_trans (potentials_le _ _ _ fun a ha => argument_le _ ?_)
      (Nat.le_trans (Nat.le_add_left _ _) (source_le W prep form))) (fun t m => ?_) calls
    · cases runs <;> first | exact ha | exact .tail _ ha
    · cases form with
      | assign => exact own t (by simp [RawStmt.exprs, m])
      | decl =>
        obtain ⟨v, _, eq⟩ := List.mem_map.mp m
        cases v <;> cases eq
        exact Nat.le_trans (Nat.le_of_eq W.light.atom) (Nat.zero_le _)

/-- **A dispatch through `#callValue`** is covered: the reserve bounds every candidate. -/
theorem callValue_covers (H : Charges r u) (keep : OutputsKeep (held r u p sc) R) {cands}
    (d : Dispatched C sc Γ s ts callValueName args cands) :
    ∀ c ∈ cands, (held r u p sc).w.call c.1 ≤ value (held r u p) (.stmt s) sc := fun c _ => by
  obtain ⟨_, _, _, _, _, prep, form, _⟩ := d
  exact Nat.le_trans (held_declared (H.low sc c.1)) (Nat.le_trans (Nat.le_add_right _ _)
    (source_le (weighs H keep) prep form))

/-- **`Covers` at the reserved schemes**, where the candidates of every other name are free. -/
theorem covers_held (H : Charges r u) (keep : OutputsKeep (held r u p sc) R)
    (free : ∀ ts f args cands, Dispatched C sc Γ s ts f args cands → f ≠ callValueName →
      ∀ c ∈ cands, c.1 ≠ callValueName ∧ u sc c.1 = 0) : Covers C (held r u p) sc Γ s := by
  intro ts f args cands d c m
  by_cases eq : f = callValueName
  · subst eq; exact callValue_covers H keep d c m
  · obtain ⟨other, zero⟩ := free ts f args cands d eq c m
    simp only [held, scheme_call, charge, if_neg other, zero]; exact Nat.zero_le _

/-- The condition on names: no candidate of a dispatch through another name than `#callValue` has one of
the three names that the two components charge in scope. -/
def Free (C : Contract) (sc : ElabScope) (Γ : ECtx) (s : RawStmt) : Prop :=
  ∀ ts f args cands, Dispatched C sc Γ s ts f args cands → f ≠ callValueName →
    ∀ c ∈ cands, c.1 ≠ callValueName ∧ c.1 ≠ "#slice" ∧ c.1 ≠ "#sliceCopy"

/-- **The pair of the two components** does not rise from a tuple statement to any of its requests. -/
theorem rank_reached (first : OutputsKeep (leading sc) R) (second : OutputsKeep (payment sc) R)
    (free : Free C sc Γ s) (q : Reached C R sc Γ s i) :
    Stays (StatementLexLift.pair (value leading) (value payment)) i sc
      (value leading (.stmt s) sc, value payment (.stmt s) sc) :=
  NestedOrdinaryOutside.stays_pair_iff.mpr (.inr
    ⟨reached_le (weighs leading_charges first) (covers_held leading_charges first
        fun ts f args cands d other c m => ⟨(free ts f args cands d other c m).1, by
          obtain ⟨_, _, _, _, _, _, _, _, scan⟩ := d
          exact LeadingCount.lead_declared ((internalCandidates_out C scan).2 c m)⟩) q,
      reached_le (weighs payment_charges second) (covers_held payment_charges second
        fun ts f args cands d other c m => by
          obtain ⟨no, slice, copy⟩ := free ts f args cands d other c m
          exact ⟨no, by simp only [sliced, if_neg slice, hoistWeights, if_neg copy]⟩) q⟩)

/-! ## Strict drops at a charged call -/

/-- **A strict drop** to what a call of positive charge asks for its arguments and its captures. -/
theorem operand_drops (H : Charges r u) (keep : OutputsKeep (held r u p sc) R)
    (prep : Prepared C sc Γ s s') (form : Assigns s' direct ts (.call f args))
    (paid : 0 < (held r u p sc).w.call f)
    (ask : (∃ a ∈ args, Requests C R a i) ∨ ∃ s, i = .stmt s ∧ Capture (Operand args) s) :
    value (held r u p) i sc < value (held r u p) (.stmt s) sc := by
  have W := weighs (C := C) H keep
  have source := source_le W prep form
  have : value (held r u p) i sc ≤ exprPotentials (held r u p sc).w args := by
    rcases ask with ⟨a, ha, q⟩ | ⟨s, rfl, capture⟩
    · exact Nat.le_trans (W.asks q) (argument_le _ ha)
    · exact capture_le (S := held r u p) W.light capture
  simp only [exprPotential] at source; omega

/-- **A strict drop** to the `.callRet` of a name of positive charge other than `#callValue`. -/
theorem result_drops (H : Charges r u) (keep : OutputsKeep (held r u p sc) R)
    (prep : Prepared C sc Γ s s') (form : Assigns s' direct ts (.call f args))
    (other : f ≠ callValueName) (paid : 0 < (held r u p sc).w.call f) {args' : List RawExpr}
    (given : HoistCallTailDecreases.Prepared R args args') :
    value (held r u p) (resultRequest f args') sc < value (held r u p) (.stmt s) sc := by
  have source := source_le (weighs H keep) prep form
  have low : exprPotentials (held r u p sc).w args' ≤ exprPotentials (held r u p sc).w args :=
    potentials_le _ _ _ fun b hb => by
      rcases given b hb with hb | ⟨a, ha, ⟨x, rfl⟩ | out⟩
      · exact argument_le _ hb
      · exact Nat.le_trans (Nat.le_of_eq (scheme_light ..).atom) (Nat.zero_le _)
      · exact Nat.le_trans (keep a b out) (argument_le _ ha)
  have head : (held r u p sc).head f = 0 := by simp only [held, scheme_call, if_neg other]
  simp only [exprPotential] at source
  change (held r u p sc).head f + exprPotentials (held r u p sc).w args' < _
  omega

/-! ## The original guards reach a rise -/

private def pairFn : FunDecl :=
  { params := [], rets := [("a", .prim .uint), ("b", .prim .uint)], body := [] }
/-- A contract whose only function is named `#callValue`. -/
def dispatcher : Contract := { vars := [], funs := [(callValueName, pairFn)] }
/-- The type `function() returns (uint, uint)`. -/
abbrev pairTy : String := fnTyStr [] ["uint", "uint"] false
/-- Locals: `f` of type `pairTy`, and two integers. -/
def pointers : ECtx :=
  [("f", .val .uint 256 [("#" ++ pairTy, 1)]), ("x", .val .uint), ("y", .val .uint)]
/-- The scope of `dispatcher`. -/
abbrev here : ElabScope := { funs := dispatcher.funs }
/-- `(x, y) = f()`. -/
abbrev source : RawStmt := .tupleAssign [some (.name "x"), some (.name "y")] (.call "f" [])

omit [FreshNames] in private theorem typed (canon : canonFnTy [] pairTy = pairTy) :
    fnTyOf? dispatcher pointers "f" = some pairTy := by
  have row : fnRow? [("#" ++ pairTy, 1)] "" = some pairTy := by
    have h : ("#" ++ pairTy).startsWith "#function(" = true :=
      (Correctness.Lowering.Total.FunctionTypeParserLaws.Str.startsWith_mk
        ("#" ++ pairTy).data "#function(".data).trans (by decide)
    simp only [fnRow?, List.findSome?, show "" ++ "#function(" = "#function(" from rfl, h, if_true]
    decide +kernel
  simp only [fnTyOf?, localFn?, pointers, lookupBy]
  change ((fnRow? [("#" ++ pairTy, 1)] "").map (canonFnTy [])) = _
  rw [row]; exact congrArg some canon

omit [FreshNames] in private theorem found : dispatcher.funs.zipIdx = [((callValueName, pairFn), 0)] := rfl

omit [FreshNames] in private theorem parts : fnParts? pairTy = some ([], ["uint", "uint"], false) :=
  Correctness.Lowering.Total.FunctionTypeParserLaws.fnParts?_fnTyStr false (by simp) (by decide)

omit [FreshNames] in private theorem uint : (fnCompTy? dispatcher "uint").isNone = false := by
  rw [fnCompTy?, show fnTy? "uint" = false from rfl,
    show PrimTy.ofName? "uint" = some .uint by decide, if_neg (by decide)]
  split <;> simp_all

omit [FreshNames] in private theorem scan (canon : canonFnTy [] pairTy = pairTy) :
    (fnInternal dispatcher callValueName && FunDecl.sigTy? dispatcher pairFn == some pairTy &&
      fnReachable dispatcher callValueName) = true := by
  have sig : FunDecl.sigTy? dispatcher pairFn = some pairTy := by
    simp only [FunDecl.sigTy?, pairFn, List.mapM_nil, List.mapM_cons]; exact congrArg some canon
  rw [sig, show fnInternal dispatcher callValueName = true by decide,
    show fnReachable dispatcher callValueName = true by decide]; simp

private theorem run (canon : canonFnTy [] pairTy = pairTy) (n : Nat) (memo : CallMemo)
    (rc : PanicProducerRec dispatcher) {ts : List (Option RawExpr)} (two : ts.length = 2) :
    fnTupleDispatchWith dispatcher rc ts "f" pairTy [] here (pointers, n) memo =
      rc.elabStmtsP [tree ts (.name "f") [] [(callValueName, 1)] (failure here)] here
        (pointers, n) memo := by
  unfold fnTupleDispatchWith
  simp only [parts, two, List.find?, uint, Bool.false_and, found, List.forIn_cons, List.forIn_nil, scan canon]
  rfl

private theorem prep (Γ : ECtx) : Prepared dispatcher here Γ source source := by
  refine ⟨source, source, source, by exact rfl, ?_, ?_, ?_⟩ <;>
    simp only [source, bytesStmt, RawStmt.mapExprsM, List.mapM_cons, List.mapM_nil, Option.mapM]
  · rw [(fnPure_other dispatcher Γ).2.1, (fnPure_other dispatcher Γ).2.1, fnPure_call_nil]; rfl
  · rw [(bytesPure_other dispatcher Γ).2.1, (bytesPure_other dispatcher Γ).2.1,
      bytesPure_call dispatcher Γ _ _ (by decide)]; rfl
  · rw [(narrowPure_other dispatcher here.unchecked Γ).2.1,
      (narrowPure_other dispatcher here.unchecked Γ).2.1, narrowPure_call]; rfl

/-- What the dispatch at `f` reads: the signature, its one candidate, and no captures. -/
private theorem reads (canon : canonFnTy [] pairTy = pairTy) :
    Signature dispatcher pairTy [some (.name "x"), some (.name "y")] [] [] ["uint", "uint"] ∧
      ElabAgree.Out here (internalDispatchCandidates dispatcher here "f" pairTy) [(callValueName, 1)] ∧
      ElabAgree.Out here (dispatchCaptures dispatcher (.name "f") pairTy [] []) ([], .name "f", []) := by
  refine ⟨⟨parts, rfl, rfl, rfl, ?_⟩, ⟨(pointers, 0), {}, (pointers, 0), {}, ?_⟩,
    ⟨(pointers, 0), {}, (pointers, 0), {}, rfl⟩⟩
  · simp only [List.find?, uint, Bool.false_and]
  · unfold internalDispatchCandidates
    simp only [found, List.forIn_cons, List.forIn_nil, scan canon]
    rfl

/-- **`held` does not pay at another name of function type, and the guards of the dispatch reach the rise**:
`f` is not in scope and has a function type, the dispatch at `f` runs one chain with the candidate
`#callValue`, that chain is a request of `(x, y) = f()` in `Reached`, and it costs more than the statement
at both components. `canon` is about a partial function; the `#guard` below evaluates it. -/
theorem dispatch_rises (canon : canonFnTy [] pairTy = pairTy)
    (rc : PanicProducerRec dispatcher) (k : Nat) (memo : CallMemo) :
    let ts := [some (RawExpr.name "x"), some (.name "y")]
    let chain := tree ts (.name "f") [] [(callValueName, 1)] (failure here)
    here.funs.all (·.1 != "f") = true ∧ fnTyOf? dispatcher pointers "f" = some pairTy ∧
      fnTupleDispatchWith dispatcher rc ts "f" pairTy [] here (pointers, k) memo =
        rc.elabStmtsP [chain] here (pointers, k) memo ∧
      Reached dispatcher R here pointers source (.stmt chain) ∧
      value leading (.stmt source) here < value leading (.stmt chain) here ∧
      value payment (.stmt source) here < value payment (.stmt chain) here := by
  obtain ⟨sig, scan, captures⟩ := reads canon
  have runs : Runs dispatcher here "f" [] "f" pairTy [] := .named (by decide) (typed canon)
  have rises {r u p} (H : Charges r u) (free : u here "f" = 0) (pos : 0 < r) :
      value (held r u p) (.stmt source) here < value (held r u p) (.stmt (tree
        [some (.name "x"), some (.name "y")] (.name "f") [] [(callValueName, 1)] (failure here))) here := by
    have W : Weighs dispatcher (fun _ _ => False) (held r u p) here := weighs H nofun
    have at_f : (held r u p here).w.call "f" = 0 := by
      simp only [held, scheme_call]; rw [charge, if_neg (by decide), free]
    have zero : value (held r u p) (.stmt source) here = 0 := Nat.le_zero.mp <| Fits.value
      ⟨rfl, weight_le.mpr ⟨fun e he => by
        have : e = .name "x" ∨ e = .name "y" ∨ e = .call "f" [] := by simpa [RawStmt.exprs] using he
        rcases this with rfl | rfl | rfl
        iterate 2 exact Nat.le_of_eq W.light.atom
        simp only [exprPotential, exprPotentials, at_f, Nat.le_refl], Nat.zero_le _, nofun⟩⟩
    refine Nat.not_le.mp fun low => ?_
    have := (chain_iff W (prep pointers) (.assign ..) runs sig scan captures).mp low _ (.head _)
    simp only [zero, held, scheme_call, charge, if_true] at this
    omega
  exact ⟨by decide, typed canon, run canon k memo rc rfl,
    .request (prep _) (.assign ..) (.chain runs sig scan captures),
    rises leading_charges (by decide) Nat.one_pos, rises payment_charges (by decide) (by decide)⟩

#guard canonFnTy [] pairTy == pairTy

/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementTupleCallReserve.rank_reached' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rank_reached
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementTupleCallReserve.operand_drops' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms operand_drops
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementTupleCallReserve.result_drops' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms result_drops
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementTupleCallReserve.dispatch_rises' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms dispatch_rises

end Solidity.ElabKnotLaws.RankClosed.StatementTupleCallReserve

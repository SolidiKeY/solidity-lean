import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryStatementTuples
import Solidity.Correctness.Elab.KnotStable.RankClosed.RaisedStatementTuples
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementPushPopReserve

/-!
# Tuple statements without a decode, at the reserved rank

`EntryStatementTuples.Reached` lists what a tuple statement whose right side does not decode requests, and
`reached_le` compares each request with the statement at a scheme that meets `Weighs` and `Covers`. Here
are both conditions at `DispatchReserve.leading` and `payment`, where only `#callValue` has a reserve and
every other head is free. At the schemes of `EntryStatementTuples.entry_le` and of
`RaisedStatementTuples.raised_le` other heads cost something too.

| Request of a tuple statement | Comparison |
|---|---|
| any in `Reached`, given `Free` | neither component rises: `rank_reached` |
| a hoist request of an argument, or a capture, if the call is charged | strict: `operand_drops` |
| a hoist request of an operand of a `**` that is an argument | strict at the payment: `loop_unit_drops` |
| the `.callRet`, if its head costs less than the call | strict: `result_drops` |
| the chain of a dispatch through any name | does not rise exactly if no candidate costs more: `chain_iff` |
| the chain of a dispatch through `#callValue` | does not rise: `chain_iff` with `callValue_covers` |
| the same, if targets and candidates cost less than the reserve | strict: `callValue_drops` |

**The named hypothesis** is the landed `StatementPushPopReserve.Outputs`: a value that the relation `R`
gives costs no more than its source, at both components.

**The residual** is `Covers` at a name other than `#callValue`, which `held` does not make pay for the
candidates. `covers_held` has it where they are free, and `Free` gives that at both components: none is
named `#callValue`, `#slice` or `#sliceCopy`. Without a condition the comparison is false
(`dispatch_rises`, given that `canonFnTy` keeps `pairTy`): a dispatch in `Reached` costs more than its
statement at both components. `RaisedStatementTuples.dispatch_rises` is its neighbour at the raised
schemes. A `#guard` runs `elabTupleWith` there, with a stub for the recursion: it passes the checks of the
targets and requests that chain. The contract is raw syntax; that a parsed source can name a function so is
not claimed.

Not here: `Solidity.Goals.elabKernelTotal` is not proved. The decoding forms are left out, and so is a last
component where both components tie. For a chain through `#callValue` where neither component meets the
premises of `callValue_drops`, no drop is claimed, and none for a `**` deeper in an argument.
-/
namespace Solidity.ElabKnotLaws.RankClosed.StatementTupleCallReserve
open Semantics ElabV2 ElabV3 ElabAgree ElabAgree.CallDispatchConditional CallArm DispatchReserve
open ElabAgree.StmtDecreases (Prepared)
open ElabAgree.HoistCallTailDecreases (Requests)
open EntryStatementTuples (Assigns Runs Reached Weighs Dispatched Covers reached_le chain_below)
open LoopCodings (peak_le)
open LoopPayment (hoistWeights)
open SlicePayment (sliced)
open StatementLexLift (Stays)
open StatementPushPopReserve (Keeps Outputs reserved_keeps)
open StatementTupleDispatch (Signature tree failure)
open StatementTupleTail (resultRequest)

variable [FreshNames] {C : Contract} {R : RawExpr → RawExpr → Prop} {S : ElabScope → Scheme}
  {sc : ElabScope} {Γ : ECtx} {s s' : RawStmt} {r : Nat} {u : ElabScope → String → Nat} {p : Part}
  {ts : List (Option RawExpr)} {rhs : RawExpr} {direct : Bool} {i : Call} {f : String}
  {args : List RawExpr}

/-! ## The conditions of `reached_le` -/

/-- **The two reserved components meet the conditions of `reached_le`**, given the hypothesis on outputs. -/
theorem weighs (out : Outputs R sc) : Weighs C R leading sc ∧ Weighs C R payment sc := by
  have make {S : ElabScope → Scheme} (K : Keeps C R S sc) (literal : (S sc).w.call bytesLitName = 0) :
      Weighs C R S sc := { K with literal, asks := K.request, keeps := K.output }
  have K := reserved_keeps (C := C) out
  refine ⟨make K.1 ?_, make K.2 ?_⟩ <;> simp only [held, scheme_call, charge] <;> rw [if_neg (by decide)]
  · exact LeadingCount.lead_other (PassCodings.coding_unwritten (.fixed (by decide)))
  · decide

/-- What the passes leave costs no more than the statement. -/
private theorem own_le (W : Weighs C R S sc) (prep : Prepared C sc Γ s s') {e : RawExpr} (he : e ∈ s'.exprs) :
    exprPotential (S sc).w e ≤ value S (.stmt s) sc :=
  Nat.le_trans ((peak_le.mp (W.passes prep)).1 e he)
    (Nat.le_trans (Nat.le_add_right _ _) (statement_le_iff.mp (Nat.le_refl _)).1)

private theorem source_le (W : Weighs C R S sc) (prep : Prepared C sc Γ s s') (form : Assigns s' direct ts rhs) :
    exprPotential (S sc).w rhs ≤ value S (.stmt s) sc :=
  own_le W prep (by cases form <;> simp [RawStmt.exprs])

/-- **`Covers` at a dispatch through `#callValue`**: the reserve bounds every candidate. -/
theorem callValue_covers (W : Weighs C R (held r u p) sc) (low : ∀ g, u sc g ≤ r) {cands}
    (d : Dispatched C sc Γ s ts callValueName args cands) :
    ∀ c ∈ cands, (held r u p sc).w.call c.1 ≤ value (held r u p) (.stmt s) sc := fun c _ => by
  obtain ⟨_, _, _, _, _, prep, form, _⟩ := d
  exact Nat.le_trans (held_declared (low c.1)) (Nat.le_trans (Nat.le_add_right _ _) (source_le W prep form))

/-- **`Covers` at the reserved schemes**, where the candidates of every other name are free. The landed
`covers_reserved` is for schemes whose heads cost what their calls do; here only that of `#callValue` costs anything. -/
theorem covers_held (W : Weighs C R (held r u p) sc) (low : ∀ g, u sc g ≤ r)
    (free : ∀ ts f args cands, Dispatched C sc Γ s ts f args cands → f ≠ callValueName →
      ∀ c ∈ cands, c.1 ≠ callValueName ∧ u sc c.1 = 0) : Covers C (held r u p) sc Γ s := by
  intro ts f args cands d c m
  by_cases eq : f = callValueName
  · subst eq; exact callValue_covers W low d c m
  · obtain ⟨other, zero⟩ := free ts f args cands d eq c m
    simp only [held, scheme_call, charge, if_neg other, zero]; exact Nat.zero_le _

/-- The condition on names: no candidate of a dispatch through another name than `#callValue` has one of
these three names, the only ones that the two components can charge at a function in scope. -/
def Free (C : Contract) (sc : ElabScope) (Γ : ECtx) (s : RawStmt) : Prop :=
  ∀ ts f args cands, Dispatched C sc Γ s ts f args cands → f ≠ callValueName →
    ∀ c ∈ cands, c.1 ≠ callValueName ∧ c.1 ≠ "#slice" ∧ c.1 ≠ "#sliceCopy"

/-- **The pair of the two components** does not rise from a tuple statement to any of its requests. -/
theorem rank_reached (out : Outputs R sc) (free : Free C sc Γ s) (q : Reached C R sc Γ s i) :
    Stays (StatementLexLift.pair (value leading) (value payment)) i sc
      (value leading (.stmt s) sc, value payment (.stmt s) sc) :=
  have W := weighs (C := C) out
  NestedOrdinaryOutside.stays_pair_iff.mpr (.inr
    ⟨reached_le W.1 (covers_held W.1 (fun g => (charges_low g).1) fun ts f args cands d other c m =>
        ⟨(free ts f args cands d other c m).1, by
          obtain ⟨_, _, _, _, _, _, _, _, scan⟩ := d
          exact LeadingCount.lead_declared ((internalCandidates_out C scan).2 c m)⟩) q,
      reached_le W.2 (covers_held W.2 (fun g => (charges_low (sc := sc) g).2)
        fun ts f args cands d other c m => by
          obtain ⟨no, slice, copy⟩ := free ts f args cands d other c m
          exact ⟨no, by simp only [sliced, if_neg slice, hoistWeights, if_neg copy]⟩) q⟩)

/-! ## The chain of a dispatch -/

section Chain
variable {h ty : String} {rest as : List RawExpr} {pre : List RawStmt} {ps : List String} {tag : RawExpr}
  {cands : List (String × Nat)}

/-- **The chain of a dispatch, exactly**: at a scheme with these conditions it costs no more than the
tuple statement if and only if no candidate does. The forward half is `RaisedStatementTuples.chain_call`. -/
theorem chain_iff (W : Weighs C R S sc)
    (prep : Prepared C sc Γ s s') (form : Assigns s' direct ts (.call f args)) (runs : Runs C sc f args h ty rest)
    (run : ElabAgree.Out sc (dispatchCaptures C (.name h) ty ps rest) (pre, tag, as)) :
    value S (.stmt (tree ts tag as cands (failure sc))) sc ≤ value S (.stmt s) sc ↔
      ∀ c ∈ cands, (S sc).w.call c.1 ≤ value S (.stmt s) sc := by
  refine ⟨RaisedStatementTuples.chain_call, fun calls => ?_⟩
  refine chain_below W run (Nat.le_trans (potentials_le _ _ _ fun a ha => argument_le _
      (by cases runs <;> first | exact ha | exact .tail _ ha))
    (Nat.le_trans (Nat.le_add_left _ _) (source_le W prep form))) (fun t m => ?_) calls
  cases form with
  | assign => exact own_le W prep (by simp [RawStmt.exprs, m])
  | decl =>
    obtain ⟨v, _, eq⟩ := List.mem_map.mp m
    cases v <;> cases eq
    exact Nat.le_trans (Nat.le_of_eq W.light.atom) (Nat.zero_le _)

/-- **A strict drop** to the chain of a dispatch through `#callValue`, where the targets and the
candidates cost less than the reserve. The targets of a declaration are names, which cost nothing. -/
theorem callValue_drops (W : Weighs C R (held r u p) sc)
    (prep : Prepared C sc Γ s s') (form : Assigns s' direct ts (.call callValueName args))
    (runs : Runs C sc callValueName args h ty rest)
    (run : ElabAgree.Out sc (dispatchCaptures C (.name h) ty ps rest) (pre, tag, as)) (pos : 0 < r)
    (targets : ∀ t, some t ∈ ts → exprPotential (held r u p sc).w t < r)
    (free : ∀ c ∈ cands, c.1 ≠ callValueName ∧ u sc c.1 < r) :
    value (held r u p) (.stmt (tree ts tag as cands (failure sc))) sc < value (held r u p) (.stmt s) sc := by
  have source := source_le W prep form
  have inside : ∀ a ∈ rest, a ∈ args := by
    generalize callValueName = g at runs; cases runs <;> simp_all
  have paid : r ≤ (held r u p sc).w.call callValueName := by
    simp only [held, scheme_call, charge, if_true]; omega
  simp only [exprPotential] at source
  refine Nat.lt_of_le_of_lt (chain_below W run
    (n := (held r u p sc).w.call callValueName + exprPotentials (held r u p sc).w args - 1)
    (potentials_le _ _ _ fun a ha => ?_) (fun t m => ?_) fun c m => ?_) (by omega)
  · have := argument_le (held r u p sc).w (inside a ha); omega
  · have := targets t m; omega
  · obtain ⟨other, less⟩ := free c m
    have : (held r u p sc).w.call c.1 = u sc c.1 := by simp only [held, scheme_call, charge, if_neg other]
    omega
end Chain

/-! ## Strict drops at the call path -/

section Drops
variable (W : Weighs C R S sc) (prep : Prepared C sc Γ s s') (form : Assigns s' direct ts (.call f args))
include W prep form

/-- **A strict drop** to what a call of positive charge asks for its arguments and its captures. -/
theorem operand_drops (paid : 0 < (S sc).w.call f)
    (ask : (∃ a ∈ args, Requests C R a i) ∨ ∃ s, i = .stmt s ∧ Capture (Operand args) s) :
    value S i sc < value S (.stmt s) sc := by
  have source := source_le W prep form
  have : value S i sc ≤ exprPotentials (S sc).w args := by
    rcases ask with ⟨a, ha, q⟩ | ⟨s, rfl, capture⟩
    · exact Nat.le_trans (W.asks q) (argument_le _ ha)
    · exact capture_le W.light capture
  simp only [exprPotential] at source; omega

/-- **A strict drop** to the `.callRet` of a name whose head costs less than its call: at `held`, a name of
positive charge other than `#callValue`. -/
theorem result_drops (less : (S sc).head f < (S sc).w.call f) {args' : List RawExpr}
    (given : HoistCallTailDecreases.Prepared R args args') :
    value S (resultRequest f args') sc < value S (.stmt s) sc := by
  have source := source_le W prep form
  have low : exprPotentials (S sc).w args' ≤ exprPotentials (S sc).w args :=
    potentials_le _ _ _ fun b hb => by
      rcases given b hb with hb | ⟨a, ha, ⟨x, rfl⟩ | out⟩
      · exact argument_le _ hb
      · exact Nat.le_trans (Nat.le_of_eq W.light.atom) (Nat.zero_le _)
      · exact Nat.le_trans (W.keeps a b out) (argument_le _ ha)
  simp only [exprPotential] at source
  change (S sc).head f + exprPotentials (S sc).w args' < _
  omega
end Drops

/-- **The payment drops** at the operands of a `**` that is an argument, by the unit of the loop that the
`**` writes. -/
theorem loop_unit_drops (out : Outputs R sc) (prep : Prepared C sc Γ s s')
    (form : Assigns s' direct ts (.call f args)) {a k e : RawExpr} (power : .binop .pow a k ∈ args)
    (he : e ∈ [a, k]) (q : Requests C R e i) : value payment i sc < value payment (.stmt s) sc := by
  have W := (weighs (C := C) out).2
  have source := source_le W prep form
  have asked := W.asks q
  have own := argument_le (payment sc).w power
  have unit : 0 < (payment sc).w.binary .pow := Nat.one_pos
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;> simp only [exprPotential] at source own <;> omega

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
at both components. `canon` is about a partial function; the first `#guard` below evaluates it. -/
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
  have rises {S : ElabScope → Scheme} (W : Weighs dispatcher (fun _ _ => False) S here)
      (free : (S here).w.call "f" = 0) (pos : 0 < (S here).w.call callValueName) :
      value S (.stmt source) here < value S (.stmt (tree
        [some (.name "x"), some (.name "y")] (.name "f") [] [(callValueName, 1)] (failure here))) here := by
    have zero : value S (.stmt source) here = 0 := Nat.le_zero.mp <| Fits.value
      ⟨rfl, weight_le.mpr ⟨fun e he => by
        have : e = .name "x" ∨ e = .name "y" ∨ e = .call "f" [] := by simpa [RawStmt.exprs] using he
        rcases this with rfl | rfl | rfl
        iterate 2 exact Nat.le_of_eq W.light.atom
        simp only [exprPotential, exprPotentials, free, Nat.le_refl], Nat.zero_le _, nofun⟩⟩
    refine Nat.not_le.mp fun low => ?_
    exact absurd (zero ▸ (chain_iff W (prep pointers) (.assign ..) runs captures).mp low _ (.head _))
      (Nat.not_le.mpr pos)
  have W := weighs (C := dispatcher) (R := fun _ _ => False) (sc := here) ⟨nofun, nofun⟩
  refine ⟨by decide, typed canon, run canon k memo rc rfl,
    .request (prep _) (.assign ..) (.chain runs sig scan captures), rises W.1 ?_ ?_, rises W.2 ?_ ?_⟩ <;>
    simp only [held, scheme_call, charge] <;>
    first | (rw [if_neg (by decide)]; decide) | (rw [if_pos trivial]; omega)

#guard canonFnTy [] pairTy == pairTy

-- `elabTupleWith`, run on `(x, y) = f();` at `pointers`: past the checks of the targets it requests the chain.
#guard
  let stop {α : Type} (m : String) : ElabM α := throw m
  let pr : PanicProducerRec dispatcher := ⟨fun _ _ _ _ _ _ _ _ => stop "", fun
    | [.ite (.binop .eqB (.name "f") (.num 1)) [.tupleAssign _ (.call g [])] [.revert]] => stop g
    | _ => stop "", fun _ _ => stop "", fun _ _ _ _ _ _ _ _ => stop ""⟩
  match elabTupleWith dispatcher default pr [some (.name "x"), some (.name "y")] (.call "f" []) false here
      (pointers, 0) {} with
  | .error e => e == callValueName
  | .ok _ => false

/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementTupleCallReserve.rank_reached' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rank_reached
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementTupleCallReserve.callValue_drops' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms callValue_drops
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementTupleCallReserve.operand_drops' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms operand_drops
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementTupleCallReserve.result_drops' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms result_drops
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementTupleCallReserve.loop_unit_drops' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms loop_unit_drops
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementTupleCallReserve.dispatch_rises' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms dispatch_rises

end Solidity.ElabKnotLaws.RankClosed.StatementTupleCallReserve

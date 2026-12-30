import Solidity.Correctness.Elab.KnotStable.RankClosed.DispatchReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementTupleDispatch
import Solidity.Correctness.Elab.KnotStable.StmtDecreases.Assign

/-!
# Tuple statements without a decode, at the reserved rank

The value of a tuple statement against that of each request of its arms, for the components `leading` and
`payment` of `DispatchReserve`, at the original reader and after the original passes (`Prepared`). The
lemmas hold for every reserve and scope-dependent charge with `Charges` (`leading_charges`, `payment_charges`).

| Request of a tuple statement | Comparison |
|---|---|
| a component of a literal tuple, a branch of a ternary, the call path, a write | `request_le` |
| the arguments and the captures, if the call is charged | strict: `operand_drops` |
| the `.callRet`, if its name is charged and is not `#callValue` | strict: `result_drops` |
| the chain of a dispatch through `#callValue` | `callValue_chain` |
| the chain of a dispatch through any name | exactly under `Room`: `chain_iff` |
| a declaration placed before the assignment | costs nothing: `declared_free` |

`flat_le` bounds the component statements and the writes, `operands_le` the captures. `rank_stays` has
`request_le` for the pair of components and `rank_chain` the chain. The `.callRet` comes from a tuple
statement, not from a call statement: hence `hoist_callRet_iff`, not `statement_callRet`.

**The named hypothesis** `OutputsKeep`: a value that the relation `R` gives costs no more than its source.

**The residual** `Room`: at `held` only `#callValue` pays for the candidates of a dispatch.
`room_leading` has `Room` where every candidate is in scope and none is named `#callValue`,
`room_payment` where none is named `#callValue`, `#slice` or `#sliceCopy`. Without a condition the
comparison is false (`dispatch_rises`, given that `canonFnTy` keeps `pairTy`): both guards of the
dispatch at a name hold, it writes the chain, and both components rise. The checks of the targets are
not run there. Its contract is raw syntax; that a parsed source can name a function so is not claimed.

Not here: `Solidity.Goals.elabKernelTotal` is not proved. `Asks` and the landed `tree` give the shapes of
the requests; that a run makes no other is left to the family theorems. The decoding forms are left out,
and so is a last component where both components tie. No strict drop here comes from a loop unit.
-/
namespace Solidity.ElabKnotLaws.RankClosed.StatementTupleCallReserve
open Semantics ElabV2 ElabV3 ElabAgree ElabAgree.CallDispatchConditional CallArm DispatchReserve
open ElabAgree.StmtDecreases (Prepared Component ArgReaches)
open ElabAgree.HoistCallTailDecreases (Requests Generated powerBlock Output)
open ElabLoopMeasure (stmtCount)
open LoopCodings (most peak peak_le most_le)
open OutputCodings (count)
open LoopPayment (hoistWeights)
open SlicePayment (sliced)
open StatementTupleDispatch (tree)
open StatementLexLift (Stays pair stays_nat_iff)
open TryPushCodings (Written asked)

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {S : ElabScope → Scheme} {sc : ElabScope}
  {r n : Nat} {u : ElabScope → String → Nat} {p : Part} {ts : List (Option RawExpr)}
  {rhs : RawExpr} {direct : Bool} {i : Call} {f z : String}
  {args as : List RawExpr} {fail : RawStmt} {cands : List (String × Nat)}

/-- The targets and the right side that `elabTuple` gets from a tuple statement: an assignment passes
its targets, a declaration its names, assigned directly. -/
inductive Form : RawStmt → List (Option RawExpr) → RawExpr → Bool → Prop
  | assign (ts e) : Form (.tupleAssign ts e) ts e false
  | decl (vs e) : Form (.tupleDecl vs e) (vs.map (·.map fun v => .name v.2)) e true

/-- **The requests of the arms of `elabTupleWith` without a decode**, apart from the chain of a
dispatch, at targets `ts` and by the right side. `argument` and `result` are the call path, the one also
of `#callValue` at a callee without a function type; `capture` is the callee of `#callValue` and what
`dispatchCaptures` writes. -/
inductive Asks (C : Contract) (R : RawExpr → RawExpr → Prop) (direct : Bool)
    (ts : List (Option RawExpr)) : RawExpr → Call → Prop
  | component {es s} : Component direct ts es s → Asks C R direct ts (.tuple es) (.stmt s)
  | branches (c a b) : Asks C R direct ts (.ternary c a b)
      (.stmt (.ite c [.tupleAssign ts a] [.tupleAssign ts b]))
  | argument {f args i} : ArgReaches C R args i → Asks C R direct ts (.call f args) i
  | capture {f args s} : Capture (Operand args) s → Asks C R direct ts (.call f args) (.stmt s)
  | result {f args args'} : HoistCallTailDecreases.Prepared R args args' →
      Asks C R direct ts (.call f args) (.callRet f args' none 256 true false false false)
  | write {f args t} (x : String) : some t ∈ ts →
      Asks C R direct ts (.call f args) (.stmt (.assign t (.name x)))

/-- **A run of `dispatchCaptures` at a name** writes captures of the arguments and of names, tests a
name, and passes names on: the premises of `Asks.capture` and of the bounds of the chain. -/
theorem dispatch_captured [FreshNames] {ty : String} {ps : List String}
    {out : List RawStmt × RawExpr × List RawExpr}
    (run : ElabAgree.Out sc (dispatchCaptures C (.name f) ty ps args) out) :
    (∀ s ∈ out.1, Capture (Operand args) s) ∧ (∃ z, out.2.1 = .name z) ∧ DispatchNames out.2.2 := by
  have shape := dispatchCaptures_shape C sc _ ty ps args out run
  refine ⟨(shape_captures shape (Operand args) (.inr ⟨f, rfl⟩) (fun a h => .inl h)
    fun z => .inr ⟨z, rfl⟩).1, ?_, shape.bounds.1⟩
  obtain ⟨_, _, _, tag, _⟩ := shape
  unfold DispatchTag at tag
  split at tag
  · obtain ⟨t, _, eq⟩ := tag; exact ⟨t, eq⟩
  · exact ⟨f, tag.2⟩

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

/-- **The hypothesis on the output relation**: a hoisted value costs no more than its source, in
every scope. -/
abbrev OutputsKeep (S : ElabScope → Scheme) (R : RawExpr → RawExpr → Prop) : Prop :=
  ∀ sc e v, R e v → exprPotential (S sc).w v ≤ exprPotential (S sc).w e

/-- The reserve leaves the names that the passes write free. -/
theorem Charges.reserved_free (H : Charges r u) (sc : ElabScope) {f : String} (h : Written f) :
    charge (· = callValueName) r (u sc) f = 0 :=
  (if_neg fun eq => callable_written f h (.inl eq)).trans (H.free sc f h)

/-- **Preprocessing**: a prepared expression costs at most the source statement. -/
theorem Charges.prepared_le [FreshNames] (H : Charges r u) {Γ : ECtx} {s s' : RawStmt}
    (prep : Prepared C sc Γ s s') {e : RawExpr} (he : e ∈ s'.exprs) :
    exprPotential (held r u p sc).w e ≤ value (held r u p) (.stmt s) sc := by
  have keep : peak (exprPotential (held r u p sc).w) s' ≤ peak (exprPotential (held r u p sc).w) s :=
    match p with
    | .leading => PassCodings.prepared_peak (g := count (charge (· = callValueName) r (u sc)))
        (TryPushCodings.count_conditions fun f h => H.reserved_free sc h) prep
    | .payment => PassPaymentCharges.prepared_peak (u := charge (· = callValueName) r (u sc))
        ⟨fun f h _ => H.reserved_free sc h⟩ prep
  exact Nat.le_trans ((peak_le.mp keep).1 e he)
    (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_add_right _ _))

private theorem requests_shape (q : Requests C R rhs i) :
    (∃ e, i = .hoist e) ∨ ∃ s, i = .stmt s ∧ s.flatMapDeep roots = [] := by
  induction q with
  | call | named => exact .inl ⟨_, rfl⟩
  | operand _ _ ih => exact ih
  | generated g =>
    refine .inr ⟨_, rfl, ?_⟩
    cases g
    case power hs | shortCircuit hs | ternary hs =>
      simp only [powerBlock, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;> simp [RawStmt.flatMapDeep, roots]
    all_goals simp [RawStmt.flatMapDeep, roots]

/-- **What hoisting an expression requests** costs no more than it, at the reserved form. -/
theorem requests_le (H : Charges r u) (keep : OutputsKeep (held r u p) R)
    {e : RawExpr} (q : Requests C R e i) :
    value (held r u p) i sc ≤ exprPotential (held r u p sc).w e := by
  have shape := requests_shape q
  cases p with
  | leading =>
    refine Nat.le_trans (Nat.le_of_eq ?_) (TryPushCodings.requests_le (g := count (charge _ r (u sc)))
      (TryPushCodings.count_conditions fun f h => H.reserved_free sc h) (keep sc) q)
    rcases shape with ⟨e, rfl⟩ | ⟨s, rfl, none⟩
    · rfl
    · simp only [value, Scheme.weight, none, most, held, scheme, Nat.zero_mul, Nat.add_zero,
        Nat.max_zero, asked]
  | payment =>
    have same : value (held r u .payment) i sc = value (held r (fun _ => u sc) .payment) i sc := by
      cases i <;> rfl
    rw [same, (general (u sc) i sc).2 shape]
    exact stays_nat_iff.mp (LoopPaymentCharges.requests_stays (sc := sc) (C := C)
      (H.reserved_free sc (.fixed (by decide))) (fun e v h => keep sc e v h) q)

/-! ## One bound for what the arms write -/

/-- **The bound shared by the component statements and the writes**: without a source loop, a call
statement or a block, a statement costs exactly its costliest expression. -/
theorem flat_le {s : RawStmt} (count : stmtCount s = 0) (none : roots s = [])
    (blocks : s.blocks = []) :
    value S (.stmt s) sc ≤ n ↔ ∀ e ∈ s.exprs, exprPotential (S sc).w e ≤ n := by
  rw [value, count, Nat.mul_zero, Nat.add_zero, weight_le, none, blocks]
  exact ⟨(·.1), fun h => ⟨h, Nat.zero_le _, nofun⟩⟩

/-- **The declarations placed before the assignment** cost nothing. -/
theorem declared_free (T : RawTy) (x : String) : value S (.stmt (.decl T x none)) sc = 0 :=
  Nat.le_zero.mp ((flat_le rfl rfl rfl).mpr nofun)

/-- A tuple assignment costs no more than a bound of its targets and of its right side. -/
theorem tuple_le {e : RawExpr} (targets : ∀ t, some t ∈ ts → exprPotential (S sc).w t ≤ n)
    (he : exprPotential (S sc).w e ≤ n) : (S sc).weight (.tupleAssign ts e) ≤ n :=
  weight_le.mpr ⟨fun x hx => by
    rcases List.mem_append.mp hx with hx | hx
    · exact targets x (by simpa using hx)
    · cases List.mem_singleton.mp hx; exact he, Nat.zero_le _, nofun⟩

section Arms
variable (H : Charges r u) (keep : OutputsKeep (held r u p) R)
include H keep

/-- Hoisting the arguments of a call and capturing them costs no more than the arguments. -/
theorem operands_le (ask : ArgReaches C R args i ∨ ∃ s, i = .stmt s ∧ Capture (Operand args) s) :
    value (held r u p) i sc ≤ exprPotentials (held r u p sc).w args := by
  rcases ask with (⟨a, ha, q⟩ | ⟨T, y, x, rfl⟩) | ⟨s, rfl, capture⟩
  · exact Nat.le_trans (requests_le H keep q) (argument_le _ ha)
  · exact capture_le (S := held r u p) (scheme_light ..) ⟨_, T, y, .inr ⟨x, rfl⟩, .inr (.inl rfl)⟩
  · exact capture_le (S := held r u p) (scheme_light ..) capture

omit H in
/-- Prepared arguments cost no more than the source ones, as in `prepared_cost` at the payment. -/
theorem prepared_args {args' : List RawExpr} (prep : HoistCallTailDecreases.Prepared R args args') :
    exprPotentials (held r u p sc).w args' ≤ exprPotentials (held r u p sc).w args :=
  potentials_le _ _ _ fun b hb => by
    rcases prep b hb with hb | ⟨a, ha, ⟨x, rfl⟩ | out⟩
    · exact argument_le _ hb
    · exact Nat.le_trans (Nat.le_of_eq (scheme_light ..).atom) (Nat.zero_le _)
    · exact Nat.le_trans (keep sc a b out) (argument_le _ ha)

end Arms

/-- **The residual of a dispatch**: the call of each candidate costs at most `n`. -/
abbrev Room (S : ElabScope → Scheme) (sc : ElabScope) (cands : List (String × Nat)) (n : Nat) : Prop :=
  ∀ c ∈ cands, (S sc).w.call c.1 ≤ n

section Statement
variable [FreshNames] (H : Charges r u) {Γ : ECtx} {s s' : RawStmt}
include H

/-- The targets and the prepared right side cost at most the source statement. -/
theorem form_le (form : Form s' ts rhs direct) (prep : Prepared C sc Γ s s') :
    (∀ t, some t ∈ ts → exprPotential (held r u p sc).w t ≤ value (held r u p) (.stmt s) sc) ∧
      exprPotential (held r u p sc).w rhs ≤ value (held r u p) (.stmt s) sc := by
  have own {e} (he : e ∈ s'.exprs) := H.prepared_le (p := p) prep he
  cases form with
  | assign => exact ⟨fun t h => own (by simp [RawStmt.exprs, h]), own (by simp [RawStmt.exprs])⟩
  | decl vs e =>
    refine ⟨fun t h => ?_, own (by simp [RawStmt.exprs])⟩
    obtain ⟨v, _, eq⟩ := List.mem_map.mp h
    cases v <;> cases eq
    exact Nat.le_trans (Nat.le_of_eq (scheme_light ..).atom) (Nat.zero_le _)

/-- **From a tuple statement to each request of `Asks`** the value does not rise. -/
theorem request_le (keep : OutputsKeep (held r u p) R) (form : Form s' ts rhs direct)
    (prep : Prepared C sc Γ s s') (ask : Asks C R direct ts rhs i) :
    value (held r u p) i sc ≤ value (held r u p) (.stmt s) sc := by
  obtain ⟨targets, source⟩ := form_le (p := p) H form prep
  generalize value (held r u p) (.stmt s) sc = n at *
  have atom (x : String) : exprPotential (held r u p sc).w (.name x) ≤ n :=
    Nat.le_trans (Nat.le_of_eq (scheme_light ..).atom) (Nat.zero_le _)
  have write (t : RawExpr) (x : String) (h : some t ∈ ts) :
      value (held r u p) (.stmt (.assign t (.name x))) sc ≤ n :=
    (flat_le rfl rfl rfl).mpr (by simpa [RawStmt.exprs] using ⟨targets t h, atom x⟩)
  cases ask with
  | @component es _ part =>
    have own {t e} (m : (t, e) ∈ ts.zip es) : exprPotential (held r u p sc).w e ≤ n :=
      Nat.le_trans (argument_le _ (List.of_mem_zip m).2)
        (Nat.le_trans (by simp only [exprPotential]; omega) source)
    cases part with
    | direct m => exact (flat_le rfl rfl rfl).mpr
                    (by simpa [RawStmt.exprs] using ⟨targets _ (List.of_mem_zip m).1, own m⟩)
    | write x m => exact write _ x (List.of_mem_zip m).1
    | value _ _ m | memory _ _ m | storage _ _ m | drop m =>
      exact (flat_le rfl rfl rfl).mpr (by simpa [RawStmt.exprs] using own m)
  | branches c a b =>
    simp only [exprPotential] at source
    refine Fits.value ⟨rfl, weight_le.mpr ⟨fun e he => ?_, Nat.zero_le _, ?_⟩⟩
    · cases List.mem_singleton.mp he; omega
    · simp only [RawStmt.blocks, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true]
      exact ⟨tuple_le targets (by omega), tuple_le targets (by omega)⟩
  | argument h =>
    have := operands_le (sc := sc) H keep (.inl h)
    simp only [exprPotential] at source; omega
  | capture h =>
    have := operands_le (C := C) (sc := sc) H keep (.inr ⟨_, rfl, h⟩)
    simp only [exprPotential] at source; omega
  | @result f args args' prep =>
    refine Nat.le_trans ?_ source
    have := prepared_args (p := p) (u := u) (r := r) (sc := sc) keep prep
    have head : (held r u p sc).head f ≤ (held r u p sc).w.call f := by
      by_cases eq : f = callValueName
      · subst eq; exact Nat.le_of_eq held_enter.symm
      · simp only [held, scheme_call, if_neg eq]; exact Nat.zero_le _
    exact Nat.le_trans (hoist_callRet_iff.mpr head) (by simp only [value, exprPotential]; omega)
  | write x h => exact write _ x h

/-- **A strict drop** to what a call of positive charge asks for its arguments and its captures. -/
theorem operand_drops (keep : OutputsKeep (held r u p) R) (form : Form s' ts (.call f args) direct)
    (prep : Prepared C sc Γ s s') (paid : 0 < (held r u p sc).w.call f)
    (ask : ArgReaches C R args i ∨ ∃ s, i = .stmt s ∧ Capture (Operand args) s) :
    value (held r u p) i sc < value (held r u p) (.stmt s) sc := by
  have := operands_le (sc := sc) H keep ask
  have := (form_le (p := p) H form prep).2
  simp only [exprPotential] at this; omega

/-- **A strict drop** to the `.callRet` of a name of positive charge other than `#callValue`. -/
theorem result_drops (keep : OutputsKeep (held r u p) R) (form : Form s' ts (.call f args) direct)
    (prep : Prepared C sc Γ s s') (other : f ≠ callValueName)
    (paid : 0 < (held r u p sc).w.call f) {args' : List RawExpr}
    (given : HoistCallTailDecreases.Prepared R args args') :
    value (held r u p) (.callRet f args' none 256 true false false false) sc <
      value (held r u p) (.stmt s) sc := by
  have := prepared_args (sc := sc) (p := p) (u := u) (r := r) keep given
  have := (form_le (p := p) H form prep).2
  have head : (held r u p sc).head f = 0 := by simp only [held, scheme_call, if_neg other]
  simp only [exprPotential] at this
  change (held r u p sc).head f + exprPotentials (held r u p sc).w args' < _
  omega

/-- **From a tuple statement to the chain of a dispatch**, for any name: the value does not rise
exactly if there is `Room` for the candidates. -/
theorem chain_iff (form : Form s' ts rhs direct) (prep : Prepared C sc Γ s s')
    (names : DispatchNames as) (h : fail = .revert ∨ fail = panicRevert) :
    value (held r u p) (.stmt (tree ts (.name z) as cands fail)) sc ≤
        value (held r u p) (.stmt s) sc ↔
      Room (held r u p) sc cands (value (held r u p) (.stmt s) sc) := by
  have targets := (form_le (p := p) H form prep).1
  generalize value (held r u p) (.stmt s) sc = n at *
  have L : Light (held r u p sc) := scheme_light ..
  have free : exprPotentials (held r u p sc).w as = 0 := Nat.le_zero.mp <|
    potentials_le _ _ _ fun e he => by obtain ⟨_, rfl⟩ := names e he; exact Nat.le_of_eq L.atom
  constructor
  · intro low
    replace low := Nat.le_trans (Nat.le_add_right _ _) low
    induction cands with
    | nil => exact nofun
    | cons c cs ih =>
      have blocks := (weight_le.mp low).2.2
      simp only [List.foldr_cons, RawStmt.blocks, List.forall_mem_cons, List.not_mem_nil,
        false_implies, implies_true, and_true] at blocks
      refine List.forall_mem_cons.mpr ⟨?_, ih blocks.2⟩
      have := (weight_le.mp blocks.1).1 (.call c.1 as) (List.mem_append_right _ (.head _))
      simpa only [exprPotential, free] using this
  · refine fun room => chain_le (S := held r u p) L (body := fun g => .tupleAssign ts (.call g as))
      (by rw [exprPotential, L.atom]; exact Nat.zero_le _) cands (fun c hc => ⟨rfl, tuple_le targets
        (by simpa only [exprPotential, free] using room c hc)⟩) (fail_le L ?_ h)
    simp only [held, scheme_call,
      H.reserved_free (f := bytesLitName) sc (.fixed (by decide)), Nat.zero_le]

/-- **From a tuple statement of `#callValue` to the chain** the value does not rise. -/
theorem callValue_chain (form : Form s' ts (.call callValueName args) direct)
    (prep : Prepared C sc Γ s s') (names : DispatchNames as) (h : fail = .revert ∨ fail = panicRevert) :
    value (held r u p) (.stmt (tree ts (.name z) as cands fail)) sc ≤
      value (held r u p) (.stmt s) sc :=
  (chain_iff H form prep names h).mpr fun c _ => by
    have := held_declared (p := p) (H.low sc c.1)
    have := (form_le (p := p) H form prep).2
    simp only [exprPotential] at this; omega

end Statement

/-- **`Room` at the leading component**: candidates in scope cost nothing if none is `#callValue`. -/
theorem room_leading (scope : ∀ c ∈ cands, sc.funs.any (·.1 == c.1) = true)
    (free : ∀ c ∈ cands, c.1 ≠ callValueName) : Room leading sc cands n := fun c hc => by
  simp only [held, scheme_call, charge, if_neg (free c hc), LeadingCount.lead_declared (scope c hc),
    Nat.zero_le]

/-- **`Room` at the payment**: a candidate costs nothing unless it has one of these three names. -/
theorem room_payment
    (free : ∀ c ∈ cands, c.1 ≠ callValueName ∧ c.1 ≠ "#slice" ∧ c.1 ≠ "#sliceCopy") :
    Room payment sc cands n := fun c hc => by
  obtain ⟨a, b, d⟩ := free c hc
  simp only [held, scheme_call, charge, if_neg a, sliced, if_neg b, hoistWeights, if_neg d,
    Nat.zero_le]

variable [FreshNames] {Γ : ECtx} {s s' : RawStmt}

/-- **The pair of the two components** does not rise from a tuple statement to a request of `Asks`. -/
theorem rank_stays (first : OutputsKeep leading R) (second : OutputsKeep payment R)
    (form : Form s' ts rhs direct) (prep : Prepared C sc Γ s s') (ask : Asks C R direct ts rhs i) :
    Stays (pair (value leading) (value payment)) i sc
      (value leading (.stmt s) sc, value payment (.stmt s) sc) :=
  NestedOrdinaryOutside.stays_pair_iff.mpr (.inr
    ⟨request_le leading_charges first form prep ask, request_le payment_charges second form prep ask⟩)

/-- **The pair at the chain of a dispatch** through any name, under the condition on the candidates. -/
theorem rank_chain (form : Form s' ts rhs direct) (prep : Prepared C sc Γ s s') (names : DispatchNames as)
    (h : fail = .revert ∨ fail = panicRevert)
    (scope : ∀ c ∈ cands, sc.funs.any (·.1 == c.1) = true)
    (free : ∀ c ∈ cands, c.1 ≠ callValueName ∧ c.1 ≠ "#slice" ∧ c.1 ≠ "#sliceCopy") :
    Stays (pair (value leading) (value payment))
      (.stmt (tree ts (.name z) as cands fail)) sc
      (value leading (.stmt s) sc, value payment (.stmt s) sc) :=
  NestedOrdinaryOutside.stays_pair_iff.mpr (.inr
    ⟨(chain_iff leading_charges form prep names h).mpr (room_leading scope fun c hc => (free c hc).1),
      (chain_iff payment_charges form prep names h).mpr (room_payment free)⟩)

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

private theorem run (canon : canonFnTy [] pairTy = pairTy) (n : Nat) (memo : CallMemo)
    (rc : PanicProducerRec dispatcher) {ts : List (Option RawExpr)} (two : ts.length = 2) :
    fnTupleDispatchWith dispatcher rc ts "f" pairTy [] here (pointers, n) memo =
      rc.elabStmtsP [tree ts (.name "f") [] [(callValueName, 1)] .revert] here
        (pointers, n) memo := by
  have parts : fnParts? pairTy = some ([], ["uint", "uint"], false) :=
    Correctness.Lowering.Total.FunctionTypeParserLaws.fnParts?_fnTyStr false (by simp) (by decide)
  have found : dispatcher.funs.zipIdx = [((callValueName, pairFn), 0)] := rfl
  have uint : (fnCompTy? dispatcher "uint").isNone = false := by
    rw [fnCompTy?, show fnTy? "uint" = false from rfl,
      show PrimTy.ofName? "uint" = some .uint by decide, if_neg (by decide)]
    split <;> simp_all
  have sig : FunDecl.sigTy? dispatcher pairFn = some pairTy := by
    simp only [FunDecl.sigTy?, pairFn, List.mapM_nil, List.mapM_cons]; exact congrArg some canon
  have scan : (fnInternal dispatcher callValueName && FunDecl.sigTy? dispatcher pairFn == some pairTy &&
      fnReachable dispatcher callValueName) = true := by
    rw [sig, show fnInternal dispatcher callValueName = true by decide,
      show fnReachable dispatcher callValueName = true by decide]; simp
  unfold fnTupleDispatchWith
  simp only [parts, two, List.find?, uint, Bool.false_and, found, List.forIn_cons, List.forIn_nil, scan]
  rfl

private theorem prep (Γ : ECtx) : Prepared dispatcher here Γ source source := by
  refine ⟨source, source, source, by exact rfl, ?_, ?_, ?_⟩ <;>
    simp only [source, bytesStmt, RawStmt.mapExprsM, List.mapM_cons, List.mapM_nil, Option.mapM]
  · rw [(fnPure_other dispatcher Γ).2.1, (fnPure_other dispatcher Γ).2.1, fnPure_call_nil]; rfl
  · rw [(bytesPure_other dispatcher Γ).2.1, (bytesPure_other dispatcher Γ).2.1,
      bytesPure_call dispatcher Γ _ _ (by decide)]; rfl
  · rw [(narrowPure_other dispatcher here.unchecked Γ).2.1,
      (narrowPure_other dispatcher here.unchecked Γ).2.1, narrowPure_call]; rfl

private theorem rises (H : Charges r u) (free : u here "f" = 0) (pos : 0 < r) :
    value (held r u p) (.stmt source) here < value (held r u p) (.stmt
      (tree [some (.name "x"), some (.name "y")] (.name "f") []
        [(callValueName, 1)] .revert)) here := by
  have zero : value (held r u p) (.stmt source) here = 0 := Nat.le_zero.mp <|
    (flat_le rfl rfl rfl).mpr fun e he => by
      have at_f : (held r u p here).w.call "f" = 0 := by
        simp only [held, scheme_call]; rw [charge, if_neg (by decide), free]
      have : e = .name "x" ∨ e = .name "y" ∨ e = .call "f" [] := by simpa [RawStmt.exprs] using he
      rcases this with rfl | rfl | rfl
      iterate 2 exact Nat.le_of_eq (scheme_light ..).atom
      · simp only [exprPotential, exprPotentials, at_f, Nat.le_refl]
  refine Nat.not_le.mp fun low => ?_
  have := (chain_iff H (.assign ..) (prep pointers) (by simp [DispatchNames]) (.inl rfl)).mp low _ (.head _)
  simp only [zero, held, scheme_call, charge, if_true] at this
  omega

/-- **`held` does not pay at another name of function type, and the guards of the dispatch reach the rise**:
`f` is not in scope and has a function type, the passes keep `(x, y) = f()`, the dispatch at `f` is one
chain with the candidate `#callValue`, and that chain costs more than the statement at both components.
`canon` is about a partial function; the `#guard` below evaluates it. -/
theorem dispatch_rises (canon : canonFnTy [] pairTy = pairTy)
    (rc : PanicProducerRec dispatcher) (k : Nat) (memo : CallMemo) :
    let ts := [some (RawExpr.name "x"), some (.name "y")]
    let chain := tree ts (.name "f") [] [(callValueName, 1)] .revert
    here.funs.all (·.1 != "f") = true ∧ fnTyOf? dispatcher pointers "f" = some pairTy ∧
      Prepared dispatcher here pointers source source ∧
      fnTupleDispatchWith dispatcher rc ts "f" pairTy [] here (pointers, k) memo =
        rc.elabStmtsP [chain] here (pointers, k) memo ∧
      value leading (.stmt source) here < value leading (.stmt chain) here ∧
      value payment (.stmt source) here < value payment (.stmt chain) here :=
  ⟨by decide, typed canon, prep _, run canon k memo rc rfl,
    rises leading_charges (by decide) Nat.one_pos, rises payment_charges (by decide) (by decide)⟩

#guard canonFnTy [] pairTy == pairTy

/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementTupleCallReserve.dispatch_captured' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms dispatch_captured
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementTupleCallReserve.declared_free' depends on
  axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms declared_free
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementTupleCallReserve.operand_drops' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms operand_drops
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementTupleCallReserve.result_drops' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms result_drops
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementTupleCallReserve.callValue_chain' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms callValue_chain
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementTupleCallReserve.rank_stays' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rank_stays
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementTupleCallReserve.rank_chain' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rank_chain
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementTupleCallReserve.dispatch_rises' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms dispatch_rises

end Solidity.ElabKnotLaws.RankClosed.StatementTupleCallReserve

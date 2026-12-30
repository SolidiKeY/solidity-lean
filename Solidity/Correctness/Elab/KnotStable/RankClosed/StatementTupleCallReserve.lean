import Solidity.Correctness.Elab.KnotStable.RankClosed.DispatchReserve
import Solidity.Correctness.Elab.KnotStable.StmtDecreases.Assign
import Solidity.Correctness.Elab.KnotStable.StmtDecreases.Tuple

namespace Solidity.ElabKnotLaws.RankClosed.StatementTupleCallReserve
open Semantics ElabV2 ElabV3 ElabAgree ElabAgree.CallDispatchConditional CallArm
open ElabAgree.StmtDecreases (Prepared Component ArgReaches)
open ElabAgree.HoistCallTailDecreases (Requests Generated powerBlock Output)
open ElabLoopMeasure (stmtCount)
open LoopCodings (most peak peak_le most_le)
open OutputCodings (count)
open LoopPayment (hoistWeights)
open SlicePayment (sliced)
open StatementLexLift (Stays pair stays_nat_iff)
open TryPushCodings (Written asked)
open DispatchReserve

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {S : ElabScope → Scheme} {sc : ElabScope}
  {r n : Nat} {u : ElabScope → String → Nat} {p : Part} {ts : List (Option RawExpr)}
  {rhs : RawExpr} {direct : Bool} {i : Call} {f : String} {args : List RawExpr}

/-! ## The requests -/

/-- The targets and the right side that `elabTuple` gets from a tuple statement: an assignment passes
its targets, a declaration its names, assigned directly. -/
inductive Form : RawStmt → List (Option RawExpr) → RawExpr → Bool → Prop
  | assign (ts e) : Form (.tupleAssign ts e) ts e false
  | decl (vs e) : Form (.tupleDecl vs e) (vs.map (·.map fun v => .name v.2)) e true

/-- **What the arms of `elabTupleWith` without a decode may request**, apart from the chain of a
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

/-- The chain of `fnTupleDispatchWith`: one tuple assignment for each candidate. -/
abbrev dispatchChain (tag : RawExpr) (ts : List (Option RawExpr)) (as : List RawExpr)
    (fail : RawStmt) (cands : List (String × Nat)) : RawStmt :=
  cands.foldr (fun (g, t) rest =>
    .ite (.binop .eqB tag (.num t)) [.tupleAssign ts (.call g as)] [rest]) fail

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

/-! ## The charges -/

/-- The conditions on a scope-dependent charge `u`: the names that the passes write are free, and the
reserve `r` bounds it. -/
structure Charges (r : Nat) (u : ElabScope → String → Nat) : Prop where
  free : ∀ sc f, Written f → u sc f = 0
  low : ∀ sc f, u sc f ≤ r

/-- The charge of `DispatchReserve.leading`. -/
theorem leading_charges : Charges 1 LeadingCount.lead :=
  ⟨fun _ _ h => LeadingCount.lead_other (PassCodings.coding_unwritten h),
    fun _ f => (charges_low f).1⟩

/-- The charge of `DispatchReserve.payment`. -/
theorem payment_charges : Charges 3 fun _ => sliced hoistWeights.call where
  free _ f h := by
    by_cases lit : f = bytesLitName
    · subst lit; decide
    · exact PassPaymentCharges.sliced_free.free f h lit
  low sc f := (charges_low (sc := sc) f).2

/-- **The hypothesis on the output relation**: a hoisted value costs no more than its source, in
every scope. -/
abbrev OutputsKeep (S : ElabScope → Scheme) (R : RawExpr → RawExpr → Prop) : Prop :=
  ∀ sc e v, R e v → exprPotential (S sc).w v ≤ exprPotential (S sc).w e

namespace Charges
variable (H : Charges r u)
include H

/-- The reserve leaves the names that the passes write free. -/
theorem reserved_free (sc : ElabScope) {f : String} (h : Written f) :
    charge (· = callValueName) r (u sc) f = 0 :=
  (if_neg fun eq => callable_written f h (.inl eq)).trans (H.free sc f h)

/-- **Preprocessing**: a prepared expression costs at most the source statement. -/
theorem prepared_le [FreshNames] {Γ : ECtx} {s s' : RawStmt} (prep : Prepared C sc Γ s s')
    {e : RawExpr} (he : e ∈ s'.exprs) :
    exprPotential (held r u p sc).w e ≤ value (held r u p) (.stmt s) sc := by
  have keep : peak (exprPotential (held r u p sc).w) s' ≤ peak (exprPotential (held r u p sc).w) s := by
    cases p with
    | leading =>
      exact PassCodings.prepared_peak (g := count (charge (· = callValueName) r (u sc)))
        (TryPushCodings.count_conditions fun f h => H.reserved_free sc h) prep
    | payment =>
      exact PassPaymentCharges.prepared_peak (u := charge (· = callValueName) r (u sc))
        ⟨fun f h _ => H.reserved_free sc h⟩ prep
  exact Nat.le_trans ((peak_le.mp keep).1 e he)
    (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_add_right _ _))

end Charges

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
    refine Nat.le_trans (Nat.le_of_eq ?_) (TryPushCodings.requests_le (g := count
      (charge (· = callValueName) r (u sc)))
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

/-- **The bound shared by the captures and writes of all arms**: without a source loop, a call
statement or a block, a statement costs exactly its costliest expression. -/
theorem flat_le {s : RawStmt} (count : stmtCount s = 0) (none : roots s = [])
    (blocks : s.blocks = []) :
    value S (.stmt s) sc ≤ n ↔ ∀ e ∈ s.exprs, exprPotential (S sc).w e ≤ n := by
  rw [value, count, Nat.mul_zero, Nat.add_zero, weight_le, none, blocks]
  exact ⟨(·.1), fun h => ⟨h, Nat.zero_le _, nofun⟩⟩

/-- **The declarations placed before the assignment** cost nothing. -/
theorem declared_free (T : RawTy) (x : String) : value S (.stmt (.decl T x none)) sc = 0 :=
  Nat.le_zero.mp ((flat_le rfl rfl rfl).mpr nofun)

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
/-- Prepared arguments cost no more than the source ones. -/
theorem prepared_args {args' : List RawExpr} (prep : HoistCallTailDecreases.Prepared R args args') :
    exprPotentials (held r u p sc).w args' ≤ exprPotentials (held r u p sc).w args :=
  potentials_le _ _ _ fun b hb => by
    rcases prep b hb with hb | ⟨a, ha, ⟨x, rfl⟩ | out⟩
    · exact argument_le _ hb
    · exact Nat.le_trans (Nat.le_of_eq (scheme_light ..).atom) (Nat.zero_le _)
    · exact Nat.le_trans (keep sc a b out) (argument_le _ ha)

/-- **Every request of `Asks` is below any bound of the targets and the right side.** -/
theorem asks_le (targets : ∀ t, some t ∈ ts → exprPotential (held r u p sc).w t ≤ n)
    (source : exprPotential (held r u p sc).w rhs ≤ n) (ask : Asks C R direct ts rhs i) :
    value (held r u p) i sc ≤ n := by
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
    | direct m =>
      exact (flat_le rfl rfl rfl).mpr
        (by simpa [RawStmt.exprs] using ⟨targets _ (List.of_mem_zip m).1, own m⟩)
    | write x m => exact write _ x (List.of_mem_zip m).1
    | value _ _ m | memory _ _ m | storage _ _ m | drop m =>
      exact (flat_le rfl rfl rfl).mpr (by simpa [RawStmt.exprs] using own m)
  | branches c a b =>
    simp only [exprPotential] at source
    have branch (e : RawExpr) (he : exprPotential (held r u p sc).w e ≤ n) :
        (held r u p sc).weight (.tupleAssign ts e) ≤ n :=
      weight_le.mpr ⟨fun x hx => by
        rcases List.mem_append.mp hx with hx | hx
        · exact targets x (by simpa using hx)
        · cases List.mem_singleton.mp hx; exact he, Nat.zero_le _, nofun⟩
    refine Fits.value ⟨rfl, weight_le.mpr ⟨fun e he => ?_, Nat.zero_le _, ?_⟩⟩
    · cases List.mem_singleton.mp he; omega
    · simp only [RawStmt.blocks, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true]
      exact ⟨branch a (by omega), branch b (by omega)⟩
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

end Arms

/-! ## The chain of a dispatch -/

/-- **The residual of a dispatch**: the call of each candidate costs at most `n`. -/
abbrev Room (S : ElabScope → Scheme) (sc : ElabScope) (cands : List (String × Nat)) (n : Nat) : Prop :=
  ∀ c ∈ cands, (S sc).w.call c.1 ≤ n

section Chain
variable (H : Charges r u) {z : String} {as : List RawExpr} {fail : RawStmt}
  {cands : List (String × Nat)}
include H

/-- **The chain, exactly**: where `n` bounds the targets, it bounds the chain if and only if it bounds
the call of each candidate. -/
theorem chain_le_iff (names : DispatchNames as) (h : fail = .revert ∨ fail = panicRevert)
    (targets : ∀ t, some t ∈ ts → exprPotential (held r u p sc).w t ≤ n) :
    value (held r u p) (.stmt (dispatchChain (.name z) ts as fail cands)) sc ≤ n ↔
      Room (held r u p) sc cands n := by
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
  · intro room
    refine chain_le (S := held r u p) L (body := fun g => .tupleAssign ts (.call g as))
      (by rw [exprPotential, L.atom]; exact Nat.zero_le _) cands (fun c hc => ⟨rfl, ?_⟩)
      (fail_le L ?_ h)
    · refine weight_le.mpr ⟨fun e he => ?_, Nat.zero_le _, nofun⟩
      rcases List.mem_append.mp he with he | he
      · exact targets e (by simpa using he)
      · cases List.mem_singleton.mp he
        simpa only [exprPotential, free] using room c hc
    · rw [show (held r u p sc).w.call bytesLitName = 0 by
        simp only [held, scheme_call]; exact H.reserved_free sc (.fixed (by decide))]
      exact Nat.zero_le _

end Chain

/-! ## From the source statement -/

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
    value (held r u p) i sc ≤ value (held r u p) (.stmt s) sc :=
  have low := form_le H form prep
  asks_le H keep low.1 low.2 ask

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

variable {z : String} {as : List RawExpr} {fail : RawStmt} {cands : List (String × Nat)}

/-- **From a tuple statement to the chain of a dispatch**, for any name: the value does not rise
exactly if there is `Room` for the candidates. -/
theorem chain_iff (form : Form s' ts rhs direct) (prep : Prepared C sc Γ s s')
    (names : DispatchNames as) (h : fail = .revert ∨ fail = panicRevert) :
    value (held r u p) (.stmt (dispatchChain (.name z) ts as fail cands)) sc ≤
        value (held r u p) (.stmt s) sc ↔
      Room (held r u p) sc cands (value (held r u p) (.stmt s) sc) :=
  chain_le_iff H names h (form_le H form prep).1

/-- **From a tuple statement of `#callValue` to the chain** the value does not rise. -/
theorem callValue_chain (form : Form s' ts (.call callValueName args) direct)
    (prep : Prepared C sc Γ s s') (names : DispatchNames as)
    (scope : ∀ c ∈ cands, sc.funs.any (·.1 == c.1) = true)
    (h : fail = .revert ∨ fail = panicRevert) :
    value (held r u p) (.stmt (dispatchChain (.name z) ts as fail cands)) sc ≤
      value (held r u p) (.stmt s) sc := by
  have low := form_le (p := p) H form prep
  have L : Light (held r u p sc) := scheme_light ..
  refine tupleChain_le (S := held r u p) L ?_ names (fun e he => low.1 e (by simpa using he))
    (fun g hg => ?_) scope h
  · rw [exprPotential, L.atom]; exact Nat.zero_le _
  · have := (held_pays (p := p) fun g _ => H.low sc g).call g hg
    rw [← held_enter] at this
    have := low.2
    simp only [exprPotential] at this; omega

end Statement
end Solidity.ElabKnotLaws.RankClosed.StatementTupleCallReserve

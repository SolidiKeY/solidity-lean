import Solidity.Correctness.Elab.KnotStable.RankClosed.DispatchReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementAssignGeneralOrder

/-!
# Initialized declarations and assignments at the reserved rank

`StatementAssignGeneralOrder.declInit` and `assign` ask that each request at the prepared right-hand
side is below the statement. Here the two leading components of the reserved rank,
`DispatchReserve.value` at `leading` and at `payment`, are compared at those requests, at the reader,
guards and preprocessing of the two theorems.

* `Carries C R S sc` lists what the comparisons use of a scheme `S` at the reader `sc`.
  `carries_scheme` has it for any charges that meet `Charges`, which may depend on the scope;
  `held_carries` for `held r u`, and `leading_carries` and `payment_carries` for the two components.
* `Carries.low`: no request in `Requests` or `Reaches` of a prepared expression rises above the
  statement. `Carries.callRet`: nor does the `.callRet` of a call that is left on the right.
* `Carries.capture` and `Carries.tree`: nor do the captures and, given `Candidates`, the test chain of
  a memory dispatch of that call. `Carries.called` collects the three in `CallBelow`.
* Strict drops: `Carries.callRet_drops`, `argument_drops` and `capture_drops` at a call that is
  charged, `power_drops` at the operands of `**`. `leading_charged` and `payment_charged` name calls
  that are charged and whose head is free: the counted encoders and decoders, and the slices.

**The residual is `Candidates`**: each function in scope costs, as a call, at most the statement. It is
asked only for a call of a name that is neither declared nor `#callValue`, and there it is exact
(`called_iff`). It holds where the scope declares no `#callValue` and, for the payment, no `#slice` or
`#sliceCopy` (`leading_candidates`, `payment_candidates`). Without it the comparison `tree` is false:
`tree_rises` has `m = f();` in a scope that declares `#callValue`, for both components. So the
premise `called` of `assign` fails there at the rank, whatever its last component is.

`declInit` and `assign` put the comparisons in the general theorems, at the rank with any last
component `q`. Hypotheses: `WithinV2`; `Keeps`, that an output costs no more than its source, for each
component (both are for et3r-rank-open-discharge); for `assign`, `Candidates`; and the drop of `q`
where both components tie, which is for et3r-rank-closed-stmt.
**`Solidity.Goals.elabKernelTotal` is not proved here** and stays open.
-/
namespace Solidity.ElabKnotLaws.RankClosed.StatementAssignReserve
open Semantics ElabV2 ElabV3 ElabAgree ElabAgree.StmtDecreases
open ElabAgree.CallDispatchConditional (Capture)
open ElabAgree.HoistCallTailDecreases (Requests Callee)
open CallArm (Operand)
open LoopCodings (peak peak_le)
open LoopPayment (hoistWeights)
open SlicePayment (sliced)
open StatementLexLift (pair rel_iff)
open TryPushCodings (Written)
open AnyHoistV2 (WithinV2)
open DispatchReserve

variable [FreshNames] {C : Contract} {R : RawExpr → RawExpr → Prop} {S : ElabScope → Scheme}
  {sc : ElabScope} {Γ : ECtx} {s s' : RawStmt} {e r : RawExpr} {f : String} {as args : List RawExpr}
  {i : Call} {n : Nat}

/-! ## What the comparisons use -/

/-- **The hypothesis on the output relation**: an output costs no more than its source. -/
def Keeps (S : ElabScope → Scheme) (R : RawExpr → RawExpr → Prop) (sc : ElabScope) : Prop :=
  ∀ e v, R e v → exprPotential (S sc).w v ≤ exprPotential (S sc).w e

/-- What the comparisons use of a scheme at the reader `sc`. -/
structure Carries (C : Contract) (R : RawExpr → RawExpr → Prop) (S : ElabScope → Scheme)
    (sc : ElabScope) : Prop where
  light : Light (S sc)
  literal : (S sc).w.call bytesLitName = 0
  /-- A head costs no more than the call. -/
  enter : ∀ f, (S sc).head f ≤ (S sc).w.call f
  /-- No call costs more than one of `#callValue`. -/
  reserve : ∀ f, (S sc).w.call f ≤ (S sc).w.call callValueName
  passes : ∀ Γ s s', Prepared C sc Γ s s' →
    peak (exprPotential (S sc).w) s' ≤ peak (exprPotential (S sc).w) s
  output : Keeps S R sc
  request : ∀ e i, Requests C R e i → value S i sc ≤ exprPotential (S sc).w e

/-- **The conditions on the charges** `c` of calls and `h` of heads. -/
structure Charges (c h : String → Nat) : Prop where
  written : ∀ f, Written f → c f = 0
  enter : ∀ f, h f ≤ c f
  reserve : ∀ f, c f ≤ c callValueName

omit [FreshNames] in
/-- The statements that a structural node writes make no call statement. -/
private theorem generated_roots (h : HoistCallTailDecreases.Generated R e s) :
    s.flatMapDeep roots = [] := by
  cases h with
  | power _ _ _ _ _ hs =>
    simp only [HoistCallTailDecreases.powerBlock, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> simp [RawStmt.flatMapDeep_eq, RawStmt.blocks, roots]
  | shortCircuit _ _ _ hs | ternary _ _ _ hs =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> simp [RawStmt.flatMapDeep_eq, RawStmt.blocks, roots]
  | assign | opAssign => simp [RawStmt.flatMapDeep_eq, RawStmt.blocks, roots]

omit [FreshNames] in
/-- No request is a call result, and no statement among them makes a call statement. -/
private theorem request_shape (h : Requests C R e i) :
    (∃ a, i = .hoist a) ∨ ∃ s, i = .stmt s ∧ s.flatMapDeep roots = [] := by
  induction h with
  | call | named => exact .inl ⟨_, rfl⟩
  | operand _ _ ih => exact ih
  | generated g => exact .inr ⟨_, rfl, generated_roots g⟩

/-- **Charges that meet the conditions carry the comparisons**, for either component. -/
theorem carries_scheme {c h : String → Nat} {p : Part} (same : S sc = scheme c h p)
    (H : Charges c h) (keep : Keeps S R sc) : Carries C R S sc where
  light := same ▸ scheme_light ..
  literal := by rw [same, (scheme_call _).1]; exact H.written _ (.fixed (by decide))
  enter f := by rw [same, (scheme_call _).1, (scheme_call _).2]; exact H.enter f
  reserve f := by rw [same, (scheme_call _).1, (scheme_call _).1]; exact H.reserve f
  passes Γ s s' prep := by
    rw [same]
    cases p with
    | payment => exact PassPaymentCharges.prepared_peak ⟨fun f hf _ => H.written f hf⟩ prep
    | leading => exact PassCodings.prepared_peak (TryPushCodings.count_conditions H.written) prep
  output := keep
  request e i q := by
    unfold Keeps at keep
    rw [same] at keep ⊢
    cases p with
    | payment =>
      have low := StatementLexLift.stays_nat_iff.mp (LoopPaymentCharges.requests_stays (sc := sc)
        (sc' := sc) (H.written _ (.fixed (by decide))) keep q)
      rcases request_shape q with ⟨a, rfl⟩ | ⟨s, rfl, none⟩
      · exact low
      · refine statement_le_iff.mpr ?_
        rw [none, same]
        simp only [scheme, Nat.one_mul]
        have low : peak _ s + ElabLoopMeasure.stmtCount s ≤ _ := low
        exact ⟨low, Nat.le_trans (Nat.add_le_add_right (Nat.zero_le _) _) low⟩
    | leading =>
      have low := TryPushCodings.requests_le (TryPushCodings.count_conditions H.written) keep q
      rcases request_shape q with ⟨a, rfl⟩ | ⟨s, rfl, none⟩
      · exact low
      · refine statement_le_iff.mpr ?_
        rw [none, same]
        simp only [scheme, Nat.zero_mul, Nat.add_zero]
        exact ⟨low, Nat.zero_le _⟩

/-! ## The comparisons -/

namespace Carries
variable (K : Carries C R S sc)
include K

/-- A prepared expression costs no more than the statement. -/
theorem own (prep : Prepared C sc Γ s s') (he : e ∈ s'.exprs) :
    exprPotential (S sc).w e ≤ value S (.stmt s) sc :=
  Nat.le_trans ((peak_le.mp (K.passes Γ s s' prep)).1 e he)
    (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_add_right _ _))

/-- What preparing arguments requests costs no more than the arguments. -/
theorem arguments (h : ArgReaches C R args i) : value S i sc ≤ exprPotentials (S sc).w args := by
  rcases h with ⟨a, ha, q⟩ | ⟨T, y, x, rfl⟩
  · exact Nat.le_trans (K.request a i q) (argument_le _ ha)
  · exact capture_le K.light ⟨_, T, y, .inr ⟨x, rfl⟩, .inr (.inl rfl)⟩

/-- What a right-hand side requests costs no more than it does. -/
theorem reaches (h : Reaches C R e i) : value S i sc ≤ exprPotential (S sc).w e := by
  rcases h with q | ⟨f, args, rfl, h⟩
  · exact K.request e i q
  · exact Nat.le_trans (K.arguments h) (Nat.le_add_left _ _)

/-- **No request in `low` rises above the statement.** -/
theorem low (prep : Prepared C sc Γ s s') (he : e ∈ s'.exprs) (h : Reaches C R e i) :
    value S i sc ≤ value S (.stmt s) sc := Nat.le_trans (K.reaches h) (K.own prep he)

/-- **A call that is left on the right** costs no more than the right-hand side. -/
theorem left (h : Left R r (.call f as)) :
    (S sc).w.call f + exprPotentials (S sc).w as ≤ exprPotential (S sc).w r := by
  rcases h with ⟨_, h⟩ | h | ⟨g, args, bs, rfl, same, prepared, _⟩
  · exact K.output _ _ h
  · cases h
  · cases same
    refine Nat.add_le_add_left (potentials_le _ _ _ fun b hb => ?_) _
    rcases prepared b hb with hb | ⟨a, ha, ⟨x, rfl⟩ | h⟩
    · exact argument_le _ hb
    · rw [exprPotential, K.light.atom]; exact Nat.zero_le _
    · exact Nat.le_trans (K.output _ _ h) (argument_le _ ha)

section Called
variable (prep : Prepared C sc Γ s s') (hr : r ∈ s'.exprs) (h : Left R r (.call f as))
include prep hr h

/-- The call that is left costs no more than the statement. -/
theorem room : (S sc).w.call f + exprPotentials (S sc).w as ≤ value S (.stmt s) sc :=
  Nat.le_trans (K.left h) (K.own prep hr)

/-- **The `.callRet` of the call does not rise**, at every slot, width and flag. -/
theorem callRet {res : Option (Var × PrimTy)} {w : Nat} {t ctor rn sf : Bool} :
    value S (.callRet f as res w t ctor rn sf) sc ≤ value S (.stmt s) sc :=
  Nat.le_trans (Nat.add_le_add_right (K.enter f) _) (K.room prep hr h)

/-- **It drops** where the call costs more than its head. -/
theorem callRet_drops {res : Option (Var × PrimTy)} {w : Nat} {t ctor rn sf : Bool}
    (charged : (S sc).head f < (S sc).w.call f) :
    value S (.callRet f as res w t ctor rn sf) sc < value S (.stmt s) sc :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_right charged _) (K.room prep hr h)

/-- **A capture of an operand of the call drops** where the call is charged. -/
theorem capture_drops (charged : 0 < (S sc).w.call f) {c : RawStmt} (hc : Capture (Operand as) c) :
    value S (.stmt c) sc < value S (.stmt s) sc := by
  have := capture_le K.light hc
  have := K.room prep hr h
  omega

end Called

/-- **What preparing the arguments requests drops** where the call is charged. -/
theorem argument_drops (prep : Prepared C sc Γ s s') (he : .call f args ∈ s'.exprs)
    (charged : 0 < (S sc).w.call f) (h : ArgReaches C R args i) :
    value S i sc < value S (.stmt s) sc := by
  have := K.arguments h
  have : (S sc).w.call f + exprPotentials (S sc).w args ≤ _ := K.own prep he
  omega

/-- **What an operand of `a ** b` requests drops** where `**` is charged. -/
theorem power_drops {a b x : RawExpr} (prep : Prepared C sc Γ s s') (he : .binop .pow a b ∈ s'.exprs)
    (charged : 0 < (S sc).w.binary .pow) (hx : x = a ∨ x = b) (h : Requests C R x i) :
    value S i sc < value S (.stmt s) sc := by
  have := K.request x i h
  have := K.own prep he
  simp only [exprPotential] at this
  rcases hx with rfl | rfl <;> omega

end Carries

/-! ## The dispatch of a call that is left -/

omit [FreshNames] in
/-- The operands of a dispatch are those of the call. -/
private theorem callee_operand {h : RawExpr} {rest : List RawExpr} (callee : Callee sc f as h rest)
    (he : e = h ∨ e ∈ rest ∨ ∃ z, e = .name z) : Operand as e := by
  rcases callee with ⟨_, rfl⟩ | ⟨_, rfl, rfl⟩ <;> rcases he with rfl | he | he
  · exact .inl (.head _)
  · exact .inl (.tail _ he)
  · exact .inr he
  · exact .inr ⟨_, rfl⟩
  · exact .inl he
  · exact .inr he

/-- **The residual**: every function in scope costs, as a call, at most `n`. -/
def Candidates (S : ElabScope → Scheme) (sc : ElabScope) (n : Nat) : Prop :=
  ∀ g, sc.funs.any (·.1 == g) = true → (S sc).w.call g ≤ n

/-- The name is neither declared nor `#callValue`: its dispatch pays with its arguments only. -/
def Unpaid (sc : ElabScope) (f : String) : Prop :=
  f ≠ callValueName ∧ sc.funs.all (·.1 != f) = true

namespace Carries
variable (K : Carries C R S sc) {h : RawExpr} {rest : List RawExpr}
include K

/-- **The captures of a memory dispatch do not rise.** -/
theorem capture (callee : Callee sc f as h rest) (T : RawTy) (y : String)
    (he : e = h ∨ e ∈ rest ∨ ∃ z, e = .name z) (hs : s ∈ [.decl T y (some e),
      .declMemory T y (some e), .declStorage T y (some e), .declMemory T y none]) :
    value S (.stmt s) sc ≤ exprPotentials (S sc).w as := by
  have operand := callee_operand callee he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact capture_le K.light ⟨e, T, y, operand, .inl rfl⟩
  · exact capture_le K.light ⟨e, T, y, operand, .inr (.inl rfl)⟩
  · exact capture_le K.light ⟨e, T, y, operand, .inr (.inr rfl)⟩
  · exact statement_le_iff.mpr (by simp [RawStmt.flatMapDeep_eq, RawStmt.blocks, roots, peak,
      RawStmt.exprs, LoopCodings.most, ElabLoopMeasure.stmtCount])

/-- **The test chain of a memory dispatch does not rise**, where its candidates cost at most `n`. -/
theorem tree (callee : Callee sc f as h rest) (low : exprPotentials (S sc).w as ≤ n)
    (free : Candidates S sc n) {tag : RawExpr} {dst : String} {fail : RawStmt} {ys : List String}
    {cands : List (String × Nat)} (ht : tag = h ∨ tag ∈ rest ∨ ∃ t, tag = .name t)
    (scope : ∀ c ∈ cands, sc.funs.any (·.1 == c.1) = true)
    (hf : fail = .revert ∨ fail = CallArm.panicRevert) :
    value S (.stmt (CallArm.memoryChain tag dst (ys.map .name) fail cands)) sc ≤ n := by
  have names : exprPotentials (S sc).w (ys.map .name) = 0 :=
    Nat.le_zero.mp <| potentials_le _ _ _ fun e he => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp he; exact Nat.le_of_eq K.light.atom
  have tag_le : exprPotential (S sc).w tag ≤ n := by
    rcases callee_operand callee ht with h | ⟨z, rfl⟩
    · exact Nat.le_trans (argument_le _ h) low
    · rw [exprPotential, K.light.atom]; exact Nat.zero_le _
  refine chain_le K.light (body := fun g => .assign (.name dst) (.call g (ys.map .name))) tag_le cands
    (fun c hc => ⟨rfl, weight_le.mpr ⟨?_, Nat.zero_le _, nofun⟩⟩)
    (fail_le K.light (K.literal ▸ Nat.zero_le _) hf)
  simpa [RawStmt.exprs, exprPotential, K.light.atom, names] using free c.1 (scope c hc)

/-- **`CallBelow` at a call within `n`**: result, captures and tree. The residual is asked only at an
undeclared name other than `#callValue`. -/
theorem called (room : (S sc).w.call f + exprPotentials (S sc).w as ≤ n)
    (free : Unpaid sc f → Candidates S sc n) : CallBelow C sc f as fun i => value S i sc ≤ n where
  result _ _ := Nat.le_trans (Nat.add_le_add_right (K.enter f) _) room
  capture _ _ callee T y _ _ he hs :=
    Nat.le_trans (K.capture callee T y he hs) (Nat.le_trans (Nat.le_add_left _ _) room)
  tree _ _ callee _ _ _ _ _ ht _ _ scope hf := by
    refine K.tree callee (Nat.le_trans (Nat.le_add_left _ _) room) ?_ ht scope
      (by simpa [CallArm.panicRevert] using hf)
    by_cases name : f = callValueName
    · subst name
      exact fun g _ => Nat.le_trans (K.reserve g) (Nat.le_trans (Nat.le_add_right _ _) room)
    · exact callee.elim (fun h => absurd h.1 name) fun h => free ⟨name, h.1⟩

omit K [FreshNames] in
/-- A chain of one test costs at least its candidate. -/
theorem _root_.Solidity.ElabKnotLaws.RankClosed.StatementAssignReserve.candidates_needed
    (some : C.funs ≠ []) (callee : Callee sc f as h rest)
    (below : CallBelow C sc f as fun i => value S i sc ≤ n) : Candidates S sc n := fun g hg => by
  have low := below.tree h rest callee (.name "t") "d" .revert (rest.map fun _ => "y") [(g, 0)]
    (.inr (.inr ⟨_, rfl⟩)) (by simp) (List.length_pos_iff.mpr some)
    (fun _ hc => List.mem_singleton.mp hc ▸ hg) (.head _)
  have inner := (weight_le.mp (Nat.le_trans (Nat.le_add_right _ _) low)).2.2 _ (.head _) _ (.head _)
  exact Nat.le_trans (Nat.le_add_right _ _)
    ((weight_le.mp inner).1 (.call g _) (.tail _ (.head _)))

/-- **The residual is exact** at an undeclared name other than `#callValue`. -/
theorem called_iff (some : C.funs ≠ []) (unpaid : Unpaid sc f)
    (room : (S sc).w.call f + exprPotentials (S sc).w as ≤ n) :
    (CallBelow C sc f as fun i => value S i sc ≤ n) ↔ Candidates S sc n :=
  ⟨candidates_needed some (.inr ⟨unpaid.2, rfl, rfl⟩), fun free => K.called room fun _ => free⟩

end Carries

/-! ## The two components -/

section Held
variable {b : Nat} {u : ElabScope → String → Nat} {p : Part}

/-- **The reserved form** at charges `u` of the scope that the reserve `b` bounds and that are free on
the names that the passes write. -/
theorem held_carries (written : ∀ f, Written f → u sc f = 0) (low : ∀ f, u sc f ≤ b)
    (keep : Keeps (held b u p) R sc) : Carries C R (held b u p) sc := by
  refine carries_scheme rfl ⟨fun f hf => ?_, fun f => ?_, fun f => ?_⟩ keep
  · have : f ≠ callValueName := fun h => callable_written f hf (.inl h)
    simp only [charge, if_neg this, written f hf]
  · dsimp only [charge]; split <;> omega
  · have := low f; have := low callValueName
    simp only [charge, if_true]; split <;> omega

omit [FreshNames] in
/-- The residual holds where the functions in scope are free and none is named `#callValue`. -/
theorem held_candidates (none : sc.funs.any (·.1 == callValueName) = false)
    (free : ∀ g, sc.funs.any (·.1 == g) = true → u sc g = 0) : Candidates (held b u p) sc n :=
  fun g hg => by
    have : g ≠ callValueName := fun h => by subst h; simp_all
    simp only [held, scheme_call, charge, if_neg this, free g hg, Nat.zero_le]

end Held

/-- **The leading count carries the comparisons.** -/
theorem leading_carries (keep : Keeps leading R sc) : Carries C R leading sc :=
  held_carries (fun _ hf => LeadingCount.lead_other (PassCodings.coding_unwritten hf))
    (fun f => (charges_low f).1) keep

/-- **The payment carries the comparisons.** -/
theorem payment_carries (keep : Keeps payment R sc) : Carries C R payment sc :=
  held_carries (fun f hf => by
      by_cases h : f = bytesLitName
      · subst h; decide
      · exact PassPaymentCharges.sliced_free.free f hf h)
    (fun f => (charges_low (sc := sc) f).2) keep

omit [FreshNames] in
/-- The residual of the count, where no function is named `#callValue`. -/
theorem leading_candidates (none : sc.funs.any (·.1 == callValueName) = false) :
    Candidates leading sc n := held_candidates none fun _ => LeadingCount.lead_declared

omit [FreshNames] in
/-- The residual of the payment, where also none is named `#slice` or `#sliceCopy`. -/
theorem payment_candidates (none : sc.funs.any (·.1 == callValueName) = false)
    (slice : sc.funs.any (·.1 == "#slice") = false) (copy : sc.funs.any (·.1 == "#sliceCopy") = false) :
    Candidates payment sc n := held_candidates none fun g hg => by
  rw [LoopPaymentV2.charges_eq, if_neg]
  rintro (rfl | rfl) <;> simp_all

omit [FreshNames] in
/-- **A counted encoder or decoder is charged and its head is free**, so that `callRet_drops`,
`argument_drops` and `capture_drops` apply to the count. -/
theorem leading_charged (h : LeadingCount.counted sc f = true) :
    (leading sc).head f < (leading sc).w.call f := by
  have one : LeadingCount.lead sc f = 1 := by rw [LeadingCount.lead, h]; rfl
  have name : f ≠ callValueName := by
    rintro rfl
    exact absurd one (by rw [LeadingCount.lead_other (by decide)]; decide)
  simp only [held, scheme_call, charge, if_neg name, one, Nat.one_pos]

omit [FreshNames] in
/-- **A slice and its copy are charged and their heads are free**: the same for the payment. The
operator `**` is charged too, for the loop that it writes, so `power_drops` applies. -/
theorem payment_charged : (∀ f, f = "#slice" ∨ f = "#sliceCopy" →
    (payment sc).head f < (payment sc).w.call f) ∧ 0 < (payment sc).w.binary .pow := by
  refine ⟨fun f h => ?_, Nat.one_pos⟩
  have name : f ≠ callValueName := by rcases h with rfl | rfl <;> decide
  simp only [held, scheme_call, charge, if_neg name, LoopPaymentV2.charges_eq, if_pos h]
  decide

omit [FreshNames] in
/-- `#callValue` is charged by both, as a call and as a head: `argument_drops` and `capture_drops`
apply to it, and `callRet_drops` does not. -/
theorem callValue_charged : 0 < (leading sc).w.call callValueName ∧
    0 < (payment sc).w.call callValueName := by
  simp only [held, scheme_call, charge, if_true]; omega

/-! ## Where the tree rises -/

/-- A contract and a scope whose one function is named `#callValue`. -/
private def named : List (Name × FunDecl) := [(callValueName, { params := [], body := [] })]

private theorem call_prepared (sc : ElabScope) : Prepared { vars := [], funs := named } sc []
    (.assign (.name "m") (.call "f" [])) (.assign (.name "m") (.call "f" [])) := by
  let C : Contract := { vars := [], funs := named }
  have narrow : bytesTy? "f" = none := by
    unfold bytesTy?
    rw [HoistConditional.prefix_first_ne_export "f" "bytes" (by decide) (by decide)]; rfl
  have bytes : bytesPure C [] (.call "f" []) = .ok (.call "f" []) := by
    rw [bytesPure_call C [] _ _ (by decide)]
    simp [narrow, show "f".startsWith "#bytesPrefix" = false by decide, dynBytesTy, encodeBuiltin,
      pure, Except.pure, bind, Except.bind]
    rfl
  let s := RawStmt.assign (.name "m") (.call "f" [])
  refine ⟨s, s, s, rfl, ?_, ?_, ?_⟩
  · simp only [s, RawStmt.mapExprsM, (fnPure_other C []).2.1, fnPure_call_nil, pure_bind]; rfl
  · have word : bytesOf? C [] (.name "m") = none := by rw [bytesOf?_name]; rfl
    simp only [s, bytesStmt, RawStmt.mapExprsM, (bytesPure_other C []).2.1, bytes, word, toBytesAt?]; rfl
  · simp only [s, RawStmt.mapExprsM, (narrowPure_other C sc.unchecked []).2.1, narrowPure_call,
      List.mapM_nil, pure_bind]; rfl

/-- **The comparison `tree` is false for both components** at `m = f();`, in a scope that declares
`#callValue` and not `f`: the statement is prepared to itself, the call is left as it is, and a chain
that calls the function named `#callValue` costs more than the statement. -/
theorem tree_rises (R : RawExpr → RawExpr → Prop) : ∃ (C : Contract) (sc : ElabScope),
    let s := RawStmt.assign (.name "m") (.call "f" [])
    Prepared C sc [] s s ∧ Left R (.call "f" []) (.call "f" []) ∧ Unpaid sc "f" ∧
      (¬ CallBelow C sc "f" [] fun i => value leading i sc ≤ value leading (.stmt s) sc) ∧
      ¬ CallBelow C sc "f" [] fun i => value payment i sc ≤ value payment (.stmt s) sc := by
  let sc : ElabScope := { funs := named }
  have callee : Callee sc "f" [] (.name "f") [] := .inr ⟨by decide, rfl, rfl⟩
  refine ⟨{ vars := [], funs := named }, sc, call_prepared _,
    .inr (.inr ⟨_, _, _, rfl, rfl, nofun, Nat.le_refl _⟩), ⟨by decide, by decide⟩, fun h => ?_, fun h => ?_⟩
  all_goals
    have high := candidates_needed (by simp [named]) callee h callValueName (by decide)
  · have zero : value leading (.stmt (.assign (.name "m") (.call "f" []))) sc ≤ 0 :=
      statement_le_iff.mpr (by simp [RawStmt.flatMapDeep_eq, RawStmt.blocks, roots, RawStmt.exprs,
        peak, LoopCodings.most, exprPotential, exprPotentials, held, scheme, OutputCodings.callWeights,
        charge, callValueName, LeadingCount.lead_other (f := "f") (by decide)])
    have := (callValue_charged (sc := sc)).1
    omega
  · have zero : value payment (.stmt (.assign (.name "m") (.call "f" []))) sc ≤ 0 :=
      statement_le_iff.mpr (by simp [RawStmt.flatMapDeep_eq, RawStmt.blocks, roots, RawStmt.exprs,
        peak, LoopCodings.most, exprPotential, exprPotentials, held, scheme, SlicePayment.withCalls,
        hoistWeights, charge, callValueName, sliced, ElabLoopMeasure.stmtCount])
    have := (callValue_charged (sc := sc)).2
    omega

/-! ## The two statements at the rank -/

/-- The reserved rank before its weight, with last component `q`. -/
noncomputable abbrev rank (q : Call → ElabScope → Nat) : Call → ElabScope → (Nat × Nat) × Nat :=
  pair (pair (value leading) (value payment)) q

/-- The last component drops at the request `i` of `s` if both reserved components are equal there. -/
def TieDrops (q : Call → ElabScope → Nat) (s : RawStmt) (sc : ElabScope) (i : Call) : Prop :=
  value leading i sc = value leading (.stmt s) sc →
    value payment i sc = value payment (.stmt s) sc → q i sc < q (.stmt s) sc

omit [FreshNames] in
/-- Two components that do not rise, and a last one that drops where both are equal. -/
private theorem descends {q : Call → ElabScope → Nat}
    (first : value leading i sc ≤ value leading (.stmt s) sc)
    (second : value payment i sc ≤ value payment (.stmt s) sc)
    (tie : TieDrops q s sc i) :
    WellFoundedRelation.rel (rank q i sc) (rank q (.stmt s) sc) := by
  rcases NestedOrdinaryOutside.stays_pair_iff.mpr (by
    unfold NestedOrdinaryOutside.NestedLow; omega) with low | same
  · exact rel_iff.mpr (.inl low)
  · exact rel_iff.mpr (.inr ⟨same, tie (congrArg Prod.fst same) (congrArg Prod.snd same)⟩)

section Rank
variable {q : Call → ElabScope → Nat} (out : WithinV2 C R (rank q)) (count : Keeps leading R sc)
  (pay : Keeps payment R sc)
include out count pay

/-- **`T x = r;` decreases at the reserved rank**, for every initializer, given the ties. -/
theorem declInit (T : RawTy) (x : String) (r : RawExpr) (st memo)
    (tie : ∀ Γ r', Prepared C sc Γ (.decl T x (some r)) (.decl T x (some r')) →
      (∀ i, Reaches C R r' i → TieDrops q (.decl T x (some r)) sc i) ∧
      ∀ f as, Left R r' (.call f as) → ∀ res w,
        TieDrops q (.decl T x (some r)) sc (.callRet f as res w false false true false)) :
    StmtArmConditional.StmtSelectedDecreasesAt C (rank q) (.decl T x (some r)) sc st memo :=
  have K := leading_carries (C := C) count
  have P := payment_carries (C := C) pay
  StatementAssignGeneralOrder.declInit out T x r sc st memo
    (fun Γ r' prep i h => descends (K.low prep (.head _) h) (P.low prep (.head _) h)
      ((tie Γ r' prep).1 i h))
    fun Γ r' prep f as h res w => descends (K.callRet prep (.head _) h) (P.callRet prep (.head _) h)
      ((tie Γ r' prep).2 f as h res w)

/-- **`l = r;` decreases at the reserved rank**, for every right-hand side, given the ties and, where
a call of an undeclared name other than `#callValue` is left, the residual of each component. -/
theorem assign (l r : RawExpr) (st memo)
    (free : ∀ Γ l' r', Prepared C sc Γ (.assign l r) (.assign l' r') → ∀ f as, Left R r' (.call f as) →
      Unpaid sc f → Candidates leading sc (value leading (.stmt (.assign l r)) sc) ∧
        Candidates payment sc (value payment (.stmt (.assign l r)) sc))
    (tie : ∀ Γ l' r', Prepared C sc Γ (.assign l r) (.assign l' r') →
      (∀ i, Requests C R l' i ∨ Reaches C R r' i → TieDrops q (.assign l r) sc i) ∧
      ∀ f as, Left R r' (.call f as) → CallBelow C sc f as (TieDrops q (.assign l r) sc)) :
    StmtArmConditional.StmtSelectedDecreasesAt C (rank q) (.assign l r) sc st memo :=
  have K := leading_carries (C := C) count
  have P := payment_carries (C := C) pay
  StatementAssignGeneralOrder.assign out l r sc st memo
    (fun Γ l' r' prep i h => descends
      (h.elim (fun h => K.low prep (.head _) (.inl h)) (K.low prep (.tail _ (.head _))))
      (h.elim (fun h => P.low prep (.head _) (.inl h)) (P.low prep (.tail _ (.head _))))
      ((tie Γ l' r' prep).1 i h))
    fun Γ l' r' prep f as h => by
      have a := K.called (K.room prep (.tail _ (.head _)) h) fun open_ => (free Γ l' r' prep f as h open_).1
      have b := P.called (P.room prep (.tail _ (.head _)) h) fun open_ => (free Γ l' r' prep f as h open_).2
      have c := (tie Γ l' r' prep).2 f as h
      exact
        { result := fun res w => descends (a.result res w) (b.result res w) (c.result res w)
          capture := fun g rest callee T y e s he hs => descends (a.capture g rest callee T y e s he hs)
            (b.capture g rest callee T y e s he hs) (c.capture g rest callee T y e s he hs)
          tree := fun g rest callee tag dst fail ys cands ht len bound scope hf =>
            descends (a.tree g rest callee tag dst fail ys cands ht len bound scope hf)
              (b.tree g rest callee tag dst fail ys cands ht len bound scope hf)
              (c.tree g rest callee tag dst fail ys cands ht len bound scope hf) }

end Rank

end Solidity.ElabKnotLaws.RankClosed.StatementAssignReserve

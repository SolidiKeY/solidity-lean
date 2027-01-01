import Solidity.Correctness.Elab.KnotStable.RankClosed.DispatchReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.LoopPaymentV2
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementAssignGeneralOrder

/-!
# Initialized declarations and assignments at the reserved rank

`StatementAssignGeneralOrder.declInit` and `assign` ask that each request at the prepared right-hand
side is below the statement. Here `DispatchReserve.value` at `leading` and at `payment` is compared
at those requests, at the reader, guards and preprocessing of the two theorems.

* `Carries C R S sc` lists what the comparisons use of a scheme `S` at `sc`. `carries_scheme` has it
  for charges that meet `Charges` and may depend on the scope; `held_carries` for `held b u`;
  `leading_carries` and `payment_carries` for the two components.
* No rise: `Carries.low` at `Requests` and `Reaches`; `Carries.callRet` at the result of a call that is
  left on the right; `Carries.capture` and, given `CandidatesLow`, `Carries.tree` at its memory dispatch.
  `Carries.called` collects the last three in `CallBelow`.
* Strict drops: `call_drops` where a call is charged, `power_drops` at the operands of `**` where that
  is charged. `charged_calls` and `callValue_charged` name such calls.

**The residual is `CandidatesLow`**: each function in scope costs, as a call, at most the statement. It
is asked only for a call of a name that is neither declared nor `#callValue`. For one component it is
there equivalent to `CallBelow` without a rise, if the contract has a function (`called_iff`); that
`assign` needs it for both is not claimed. It holds where the scope declares no `#callValue` and, for
the payment, no `#slice` or `#sliceCopy` (`candidates_low`). Without it `CallBelow` can fail for both, by its
field `tree`: `tree_rises` has `m = f();` in a scope that declares `#callValue`. That refutes the
comparison under its guards, at an empty typing context; no run that requests the chain is shown.

`declInit` and `assign` put the comparisons in the general theorems, before any last component `q`.
Hypotheses: `WithinV2`, and `OutputKeeps` for each component, that an output costs no more than its source
(et3r-rank-open-discharge); for `assign`, `CandidatesLow`; and the drop of `q` where both components tie
(et3r-rank-closed-stmt). **`Solidity.Goals.elabKernelTotal` is not proved here** and stays open.
-/
namespace Solidity.ElabKnotLaws.RankClosed.StatementAssignReserve
open Semantics ElabV2 ElabV3 ElabAgree ElabAgree.StmtDecreases
open ElabAgree.HoistCallTailDecreases (Requests Callee)
open CallArm (Operand Capture)
open LoopCodings (peak peak_le)
open SlicePayment (sliced)
open StatementLexLift (pair rel_iff)
open TryPushCodings (Written)
open DispatchReserve

variable [FreshNames] {C : Contract} {R : RawExpr → RawExpr → Prop} {S : ElabScope → Scheme}
  {sc : ElabScope} {Γ : ECtx} {s s' : RawStmt} {e r : RawExpr} {f : String} {as args : List RawExpr}
  {i : Call} {n : Nat}

/-- **The hypothesis on the output relation**: an output costs no more than its source, as
`LoopPaymentCharges.OutputsKeep` has it for the payment. -/
def OutputKeeps (S : ElabScope → Scheme) (R : RawExpr → RawExpr → Prop) (sc : ElabScope) : Prop :=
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
  output : OutputKeeps S R sc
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
    (H : Charges c h) (keep : OutputKeeps S R sc) : Carries C R S sc where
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
    unfold OutputKeeps at keep; rw [same] at keep ⊢
    cases p with
    | payment =>
      have low := StatementLexLift.stays_nat_iff.mp (LoopPaymentCharges.requests_stays (sc := sc)
        (sc' := sc) (H.written _ (.fixed (by decide))) keep q)
      rcases request_shape q with ⟨a, rfl⟩ | ⟨s, rfl, none⟩
      · rw [value, same]; exact low
      · have low : peak _ s + ElabLoopMeasure.stmtCount s ≤ _ := low
        rw [statement_le_iff, none, same]
        simp only [scheme, Nat.one_mul]
        exact ⟨low, Nat.le_trans (Nat.add_le_add_right (Nat.zero_le _) _) low⟩
    | leading =>
      have low := TryPushCodings.requests_le (TryPushCodings.count_conditions H.written) keep q
      rcases request_shape q with ⟨a, rfl⟩ | ⟨s, rfl, none⟩
      · rw [value, same]; exact low
      · rw [statement_le_iff, none, same]
        simp only [scheme, Nat.zero_mul, Nat.add_zero]
        exact ⟨low, Nat.zero_le _⟩

omit [FreshNames] in
/-- The operands of a dispatch are those of the call. -/
private theorem callee_operand {h : RawExpr} {rest : List RawExpr} (callee : Callee sc f as h rest)
    (he : e = h ∨ e ∈ rest ∨ ∃ z, e = .name z) : Operand as e := by
  unfold Operand; rcases callee with ⟨_, rfl⟩ | ⟨_, rfl, rfl⟩ <;> rcases he with rfl | he | he <;> simp_all

/-- **The residual**: every function in scope costs, as a call, at most `n`. -/
def CandidatesLow (S : ElabScope → Scheme) (sc : ElabScope) (n : Nat) : Prop :=
  ∀ g, sc.funs.any (·.1 == g) = true → (S sc).w.call g ≤ n

/-- The name is neither declared nor `#callValue`: at both components its head is free. -/
def Unpaid (sc : ElabScope) (f : String) : Prop :=
  f ≠ callValueName ∧ sc.funs.all (·.1 != f) = true

namespace Carries
variable (K : Carries C R S sc) {d : RawExpr} {rest : List RawExpr}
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

/-- **No request in `low` rises above the statement.** -/
theorem low (prep : Prepared C sc Γ s s') (he : e ∈ s'.exprs) (h : Reaches C R e i) :
    value S i sc ≤ value S (.stmt s) sc := by
  refine Nat.le_trans ?_ (K.own prep he)
  rcases h with q | ⟨f, args, rfl, h⟩
  · exact K.request e i q
  · exact Nat.le_trans (K.arguments h) (Nat.le_add_left _ _)

/-- **A call that is left on the right** costs no more than the right-hand side. -/
theorem left (h : Left R r (.call f as)) :
    (S sc).w.call f + exprPotentials (S sc).w as ≤ exprPotential (S sc).w r := by
  rcases h with ⟨_, h⟩ | ⟨⟨⟩⟩ | ⟨g, args, _, rfl, ⟨⟩, prepared, _⟩
  · exact K.output _ _ h
  · refine Nat.add_le_add_left (potentials_le _ _ _ fun b hb => ?_) _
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

/-- **Strict drops at a charged call**: the `.callRet` where the call costs more than its head, the
captures of its operands, and, where the call is the prepared right-hand side, its arguments' requests. -/
theorem call_drops (charged : 0 < (S sc).w.call f) :
    ((S sc).head f < (S sc).w.call f → ∀ res w t ctor rn sf,
      value S (.callRet f as res w t ctor rn sf) sc < value S (.stmt s) sc) ∧
    (∀ c, Capture (Operand as) c → value S (.stmt c) sc < value S (.stmt s) sc) ∧
    ∀ i, r = .call f args → ArgReaches C R args i → value S i sc < value S (.stmt s) sc := by
  have room := K.room prep hr h
  refine ⟨fun less _ _ _ _ _ _ => Nat.lt_of_lt_of_le (Nat.add_lt_add_right less _) room,
    fun c hc => ?_, fun i eq a => ?_⟩
  · have := capture_le K.light hc; omega
  · subst eq
    have := K.arguments a; have : (S sc).w.call f + exprPotentials (S sc).w args ≤ _ := K.own prep hr
    omega

end Called

/-- **What an operand of `a ** b` requests drops** where `**` is charged. -/
theorem power_drops {a b x : RawExpr} (prep : Prepared C sc Γ s s') (he : .binop .pow a b ∈ s'.exprs)
    (charged : 0 < (S sc).w.binary .pow) (hx : x = a ∨ x = b) (h : Requests C R x i) :
    value S i sc < value S (.stmt s) sc := by
  have := K.request x i h; have := K.own prep he
  simp only [exprPotential] at this
  rcases hx with rfl | rfl <;> omega

/-- **The captures of a memory dispatch do not rise.** -/
theorem capture (callee : Callee sc f as d rest) (T : RawTy) (y : String)
    (he : e = d ∨ e ∈ rest ∨ ∃ z, e = .name z) (hs : s ∈ [.decl T y (some e),
      .declMemory T y (some e), .declStorage T y (some e), .declMemory T y none]) :
    value S (.stmt s) sc ≤ exprPotentials (S sc).w as := by
  have operand := callee_operand callee he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  iterate 3 exact capture_le K.light ⟨e, T, y, operand, by simp⟩
  · exact statement_le_iff.mpr (by simp [RawStmt.flatMapDeep_eq, RawStmt.blocks, roots, peak,
      RawStmt.exprs, LoopCodings.most, ElabLoopMeasure.stmtCount])

/-- **The test chain of a memory dispatch does not rise**, where its candidates cost at most `n`. -/
theorem tree (callee : Callee sc f as d rest) (low : exprPotentials (S sc).w as ≤ n)
    (free : CandidatesLow S sc n) {tag : RawExpr} {dst : String} {fail : RawStmt} {ys : List String}
    {cands : List (String × Nat)} (ht : tag = d ∨ tag ∈ rest ∨ ∃ t, tag = .name t)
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
    (free : Unpaid sc f → CandidatesLow S sc n) : CallBelow C sc f as fun i => value S i sc ≤ n where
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
    (some : C.funs ≠ []) (callee : Callee sc f as d rest)
    (below : CallBelow C sc f as fun i => value S i sc ≤ n) : CandidatesLow S sc n := fun g hg => by
  have low := below.tree d rest callee (.name "t") "d" .revert (rest.map fun _ => "y") [(g, 0)]
    (.inr (.inr ⟨_, rfl⟩)) (by simp) (List.length_pos_iff.mpr some)
    (fun _ hc => List.mem_singleton.mp hc ▸ hg) (.head _)
  have inner := (weight_le.mp (Nat.le_trans (Nat.le_add_right _ _) low)).2.2 _ (.head _) _ (.head _)
  exact Nat.le_trans (Nat.le_add_right _ _)
    ((weight_le.mp inner).1 (.call g _) (.tail _ (.head _)))

/-- **The residual is exact** for one component at an undeclared name other than `#callValue`. -/
theorem called_iff (some : C.funs ≠ []) (unpaid : Unpaid sc f)
    (room : (S sc).w.call f + exprPotentials (S sc).w as ≤ n) :
    (CallBelow C sc f as fun i => value S i sc ≤ n) ↔ CandidatesLow S sc n :=
  ⟨candidates_needed some (.inr ⟨unpaid.2, rfl, rfl⟩), fun free => K.called room fun _ => free⟩

end Carries

section Held
variable {b : Nat} {u : ElabScope → String → Nat} {p : Part}

/-- **The reserved form** at charges `u` of the scope that the reserve `b` bounds and that are free on
the names that the passes write. -/
theorem held_carries (written : ∀ f, Written f → u sc f = 0) (low : ∀ f, u sc f ≤ b)
    (keep : OutputKeeps (held b u p) R sc) : Carries C R (held b u p) sc := by
  refine carries_scheme rfl ⟨fun f hf => ?_, fun f => ?_, fun f => ?_⟩ keep
  · have : f ≠ callValueName := fun h => callable_written f hf (.inl h)
    simp only [charge, if_neg this, written f hf]
  · dsimp only [charge]; split <;> omega
  · have := low f; simp only [charge, if_true]; split <;> omega

omit [FreshNames] in
/-- The residual holds where the functions in scope are free and none is named `#callValue`. -/
theorem held_candidates (none : sc.funs.any (·.1 == callValueName) = false)
    (free : ∀ g, sc.funs.any (·.1 == g) = true → u sc g = 0) : CandidatesLow (held b u p) sc n :=
  fun g hg => by
    have : g ≠ callValueName := fun h => by subst h; simp_all
    simp only [held, scheme_call, charge, if_neg this, free g hg, Nat.zero_le]

end Held

/-- **The leading count carries the comparisons.** -/
theorem leading_carries (keep : OutputKeeps leading R sc) : Carries C R leading sc :=
  held_carries (fun _ hf => LeadingCount.lead_other (PassCodings.coding_unwritten hf))
    (fun f => (charges_low f).1) keep

/-- **The payment carries the comparisons.** -/
theorem payment_carries (keep : OutputKeeps payment R sc) : Carries C R payment sc :=
  held_carries (fun f hf => if h : f = bytesLitName then by subst h; decide else
      PassPaymentCharges.sliced_free.free f hf h)
    (fun f => (charges_low (sc := sc) f).2) keep

section Charged
omit [FreshNames]

/-- **The residual holds** where no function is named `#callValue` and, for the payment, none is named
`#slice` or `#sliceCopy`. -/
theorem candidates_low (none : sc.funs.any (·.1 == callValueName) = false) :
    CandidatesLow leading sc n ∧ (sc.funs.any (·.1 == "#slice") = false →
      sc.funs.any (·.1 == "#sliceCopy") = false → CandidatesLow payment sc n) :=
  ⟨held_candidates none fun _ => LeadingCount.lead_declared, fun slice copy =>
    held_candidates none fun g hg => (LoopPaymentV2.charges_eq g).trans <| if_neg <| by
      rintro (rfl | rfl) <;> simp_all⟩

/-- **Which calls are charged with a free head**, so that all of `call_drops` applies: a counted encoder
or decoder in the count; a slice and its copy in the payment. The payment also charges `**`, for the
loop that it writes, so `power_drops` applies. -/
theorem charged_calls : (LeadingCount.counted sc f = true →
      (leading sc).head f < (leading sc).w.call f) ∧
    (f = "#slice" ∨ f = "#sliceCopy" → (payment sc).head f < (payment sc).w.call f) ∧
    0 < (payment sc).w.binary .pow := by
  refine ⟨fun h => ?_, fun h => ?_, Nat.one_pos⟩
  · have one : LeadingCount.lead sc f = 1 := by rw [LeadingCount.lead, h]; rfl
    have name : f ≠ callValueName := by
      rintro rfl; rw [LeadingCount.lead_other (by decide)] at one; cases one
    simp only [held, scheme_call, charge, if_neg name, one, Nat.one_pos]
  · have name : f ≠ callValueName := by rcases h with rfl | rfl <;> decide
    simp only [held, scheme_call, charge, if_neg name, LoopPaymentV2.charges_eq, if_pos h]
    decide

/-- `#callValue` is charged by both, as a call and as a head: of `call_drops`, all but the
first part applies to it. -/
theorem callValue_charged : 0 < (leading sc).w.call callValueName ∧
    0 < (payment sc).w.call callValueName := by
  simp only [held, scheme_call, charge, if_true]; omega

end Charged

/-! ## Where the tree rises -/

/-- A contract and a scope whose one function is named `#callValue`. -/
private def named : List (Name × FunDecl) := [(callValueName, { params := [], body := [] })]

/-- `m = f();`. -/
abbrev bound : RawStmt := .assign (.name "m") (.call "f" [])

private theorem call_prepared (bare : lookupBy "f" C.funs = none)
    (word : bytesOf? C [] (.name "m") = none) :
    Prepared C { funs := named } [] bound bound := by
  have narrow : bytesTy? "f" = none := by
    unfold bytesTy?
    rw [HoistConditional.prefix_first_ne_export "f" "bytes" (by decide) (by decide)]; rfl
  have bytes : bytesPure C [] (.call "f" []) = .ok (.call "f" []) := by
    rw [bytesPure_call C [] _ _ (by decide)]
    simp [narrow, show "f".startsWith "#bytesPrefix" = false by decide, dynBytesTy, encodeBuiltin,
      pure, Except.pure, bind, Except.bind, bare]
  refine ⟨bound, bound, bound, rfl, ?_, ?_, ?_⟩
  · simp only [RawStmt.mapExprsM, (fnPure_other C []).2.1, fnPure_call_nil, pure_bind]; rfl
  · simp only [bytesStmt, RawStmt.mapExprsM, (bytesPure_other C []).2.1, bytes]
    change (toBytesAt? C [] (bytesOf? C [] (.name "m")) (.call "f" []) (.call "f" []) >>=
      fun c => pure (RawStmt.assign (.name "m") c)) = _
    rw [word]; rfl
  · simp only [RawStmt.mapExprsM, (narrowPure_other C _ []).2.1, narrowPure_call,
      List.mapM_nil, pure_bind]; rfl

/-- **`CallBelow` fails for both components** at `m = f();`, in a scope that declares `#callValue` and
not `f`: the statement is prepared to itself and the call is left as it is. The failing field is `tree`,
at a chain that calls the function named `#callValue` (`candidates_needed`). -/
theorem tree_rises (R : RawExpr → RawExpr → Prop) : ∃ (C : Contract) (sc : ElabScope),
    Prepared C sc [] bound bound ∧ Left R (.call "f" []) (.call "f" []) ∧ Unpaid sc "f" ∧
      sc.funs.any (·.1 == callValueName) = true ∧
      (¬ CallBelow C sc "f" [] fun i => value leading i sc ≤ value leading (.stmt bound) sc) ∧
      ¬ CallBelow C sc "f" [] fun i => value payment i sc ≤ value payment (.stmt bound) sc := by
  let sc : ElabScope := { funs := named }
  have callee : Callee sc "f" [] (.name "f") [] := .inr ⟨by decide, rfl, rfl⟩
  refine ⟨{ vars := [], funs := named }, sc, call_prepared rfl (by rw [bytesOf?_name]; rfl),
    .inr (.inr ⟨_, _, _, rfl, rfl, nofun, Nat.le_refl _⟩), ⟨by decide, by decide⟩, by decide,
    fun h => ?_, fun h => ?_⟩
  all_goals
    have high := candidates_needed (by simp [named]) callee h callValueName (by decide)
    have charged := callValue_charged (sc := sc)
    refine absurd (Nat.le_trans high (statement_le_iff (n := 0).mpr ?_)) (by omega)
    simp [RawStmt.flatMapDeep_eq, RawStmt.blocks, roots, RawStmt.exprs, peak, LoopCodings.most,
      exprPotential, exprPotentials, held, scheme, charge, callValueName, OutputCodings.callWeights,
      LeadingCount.lead_other (f := "f") (by decide), SlicePayment.withCalls,
      LoopPayment.hoistWeights, sliced, ElabLoopMeasure.stmtCount]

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
    (second : value payment i sc ≤ value payment (.stmt s) sc) (tie : TieDrops q s sc i) :
    WellFoundedRelation.rel (rank q i sc) (rank q (.stmt s) sc) := by
  have low : NestedOrdinaryOutside.NestedLow (value leading) (value payment) sc
      (value leading (.stmt s) sc) (value payment (.stmt s) sc) i := by
    unfold NestedOrdinaryOutside.NestedLow; omega
  rcases NestedOrdinaryOutside.stays_pair_iff.mpr low with low | same
  · exact rel_iff.mpr (.inl low)
  · exact rel_iff.mpr (.inr ⟨same, tie (congrArg Prod.fst same) (congrArg Prod.snd same)⟩)

section Rank
variable {q : Call → ElabScope → Nat} (out : AnyHoistV2.WithinV2 C R (rank q))
  (count : OutputKeeps leading R sc) (pay : OutputKeeps payment R sc)
include out count pay

/-- **`T x = r;` decreases at the reserved rank**, for every initializer, given the ties. -/
theorem declInit (T : RawTy) (x : String) (r : RawExpr) (st memo)
    (tie : ∀ Γ r', Prepared C sc Γ (.decl T x (some r)) (.decl T x (some r')) →
      (∀ i, Reaches C R r' i → TieDrops q (.decl T x (some r)) sc i) ∧
      ∀ f as, Left R r' (.call f as) → ∀ res w,
        TieDrops q (.decl T x (some r)) sc (.callRet f as res w false false true false)) :
    StmtArmConditional.StmtSelectedDecreasesAt C (rank q) (.decl T x (some r)) sc st memo :=
  have K := leading_carries (C := C) count; have P := payment_carries (C := C) pay
  StatementAssignGeneralOrder.declInit out T x r sc st memo
    (fun Γ r' prep i h => descends (K.low prep (.head _) h) (P.low prep (.head _) h)
      ((tie Γ r' prep).1 i h))
    fun Γ r' prep f as h res w => descends (K.callRet prep (.head _) h) (P.callRet prep (.head _) h)
      ((tie Γ r' prep).2 f as h res w)

/-- **`l = r;` decreases at the reserved rank**, for every right-hand side, given the ties and, where
a call of an undeclared name other than `#callValue` is left, the residual of each component. -/
theorem assign (l r : RawExpr) (st memo)
    (free : ∀ Γ l' r', Prepared C sc Γ (.assign l r) (.assign l' r') → ∀ f as, Left R r' (.call f as) →
      Unpaid sc f → CandidatesLow leading sc (value leading (.stmt (.assign l r)) sc) ∧
        CandidatesLow payment sc (value payment (.stmt (.assign l r)) sc))
    (tie : ∀ Γ l' r', Prepared C sc Γ (.assign l r) (.assign l' r') →
      (∀ i, Requests C R l' i ∨ Reaches C R r' i → TieDrops q (.assign l r) sc i) ∧
      ∀ f as, Left R r' (.call f as) → CallBelow C sc f as (TieDrops q (.assign l r) sc)) :
    StmtArmConditional.StmtSelectedDecreasesAt C (rank q) (.assign l r) sc st memo :=
  have K := leading_carries (C := C) count; have P := payment_carries (C := C) pay
  StatementAssignGeneralOrder.assign out l r sc st memo
    (fun Γ l' r' prep i h => descends
      (h.elim (fun h => K.low prep (.head _) (.inl h)) (K.low prep (.tail _ (.head _))))
      (h.elim (fun h => P.low prep (.head _) (.inl h)) (P.low prep (.tail _ (.head _))))
      ((tie Γ l' r' prep).1 i h))
    fun Γ l' r' prep f as h => by
      have a := K.called (K.room prep (.tail _ (.head _)) h) fun u => (free Γ l' r' prep f as h u).1
      have b := P.called (P.room prep (.tail _ (.head _)) h) fun u => (free Γ l' r' prep f as h u).2
      have c := (tie Γ l' r' prep).2 f as h
      exact ⟨fun res w => descends (a.result res w) (b.result res w) (c.result res w),
        fun g rest o T y e s he hs => descends (a.capture g rest o T y e s he hs)
          (b.capture g rest o T y e s he hs) (c.capture g rest o T y e s he hs),
        fun g rest o tag dst fail ys cands ht len few scope hf =>
          descends (a.tree g rest o tag dst fail ys cands ht len few scope hf)
            (b.tree g rest o tag dst fail ys cands ht len few scope hf)
            (c.tree g rest o tag dst fail ys cands ht len few scope hf)⟩

end Rank

/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementAssignReserve.Carries.call_drops' depends on
  axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Carries.call_drops
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementAssignReserve.Carries.power_drops' depends on
  axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Carries.power_drops
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementAssignReserve.Carries.called_iff' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Carries.called_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementAssignReserve.candidates_low' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms candidates_low
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementAssignReserve.charged_calls' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms charged_calls
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementAssignReserve.tree_rises' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms tree_rises
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementAssignReserve.declInit' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms declInit
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementAssignReserve.assign' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms assign

end Solidity.ElabKnotLaws.RankClosed.StatementAssignReserve

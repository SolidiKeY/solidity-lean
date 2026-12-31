import Solidity.Correctness.Elab.KnotStable.RankClosed.DispatchReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementPushManyGeneralOrder
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementPushValueGeneralOrder

/-!
# Push and pop statements at the reserved leading count and payment

For `b.push(a);`, `b.push();`, `b.pop(…);` and `b.push(a, a', …);`, the components
`value DispatchReserve.leading` and `value DispatchReserve.payment` do not rise from the statement to
a request of its arm, at the original reader and the prepared operands, if hoisted values are charged no
more than their sources (`Outputs`).

`Asks` lists the requests, once for the four families, as read off `hoistStmtWith` and `elabStmt1With`:

| request | when |
|---|---|
| `argument` | hoisting an argument of the receiver, where that is a prepared call `g(as)` |
| `late` | a late copy of such an argument, in source order, for a declared function or the constructor |
| `operand` | hoisting any other receiver, or an argument beside it |
| `result` | the getter call of `push()`, `push(a)` or `pop()`, after hoisting |
| `pushed` | hoisting `a` of `push(a)`, after the getter call |

* `asks_le`: no request rises, for every scheme that `Keeps` the passes, the requests, the hoisted values
  and the step from a call to its head. `keeps_leading` and `keeps_payment` give `Keeps` for `held` at any
  reserve and any scope-dependent charge that meet the landed conditions of the passes, given the outputs
  and, for the payment, free byte literals; `reserved_keeps` is both at the final charges, by
  `reserved_passes`, given `Outputs`.
* `call_argument`: the hoist of an argument that is a call, the call itself and each capture of its operands.
* `argument_drops` and `power_drops`: the arguments of a receiver `g(as)` cost less by the charge of `g`,
  and the operands of a `**` that is the whole receiver or a whole argument by the charge of `**`. The
  descent is strict where that charge is positive: `callValue_drops` (both components), `encoder_drops`
  (the count, at an undeclared encoder) and `loop_unit_drops` (the payment).
* `asks_lower`: with any last component `q` that drops where both components tie (`Ties`), the rank drops.
  `pushValue` and `pushMany` put this into the landed family theorems.

Assumed, not proved:

* `Outputs`: hoisted values are charged no more than their sources, in both components, for the relation
  `R` that `et3r-rank-open-discharge` chooses; and `WithinV2`, that the measured knot returns them.
* `Ties`, which `et3r-rank-closed-stmt` has to discharge.

For `push()` and `pop` no family theorem is used: that their arms make no request outside `Asks` is
read off production here, not proved. A proof of that has to treat also the callees that the passes turn
into an operator, which `Asks` leaves out and production refuses. `f(args).push(a);` belongs to the family
`receiverPush`: `asks_le` does not exclude it, but nothing is concluded for that family.
**`Solidity.Goals.elabKernelTotal` is not proved here.**
-/
namespace Solidity.ElabKnotLaws.RankClosed.StatementPushPopReserve
open Semantics ElabV2 ElabV3 ElabAgree ElabAgree.CallDispatchConditional CallArm
open LoopCodings (most peak peak_le most_le)
open LoopPayment (hoistWeights)
open OutputCodings (count)
open SlicePayment (cost paymentAt sliced)
open StatementLexLift (pair rel_iff stays_nat_iff)
open StmtDecreases (Prepared)
open ReceiverPushDecreases (Received StorageArray getterCall hoistedFirst)
open HoistCallTailDecreases (Requests)
open DispatchReserve (Scheme scheme value held charge roots)
open AnyHoistV2 (WithinV2)
open StatementCasesV2 (Always)

/-- `b.m(args);` -/
abbrev on (b : RawExpr) (m : String) (args : List RawExpr) : RawStmt := .call (.field b m) args

/-- The members of the four families. -/
abbrev Own (m : String) : Prop := m = "push" ∨ m = "pop"

section Requests
variable (C : Contract) (R : RawExpr → RawExpr → Prop) (sc : ElabScope)
  (Run : String → List RawExpr → Prop)

/-- **The requests of the arm of `r.m(xs);`**, prepared. `Run g as` is what is known of the getter
call `g(as)` when it has returned. -/
inductive Asks (m : String) (r : RawExpr) (xs : List RawExpr) : Call → Prop
  | argument {g as e i} : r = .call g as → e ∈ as → Requests C R e i → Asks m r xs i
  | late {g as} (T : RawTy) (y z : String) : r = .call g as → C.evalOrder.binaryLeftToRight = true →
      (g = "constructor" ∨ sc.funs.any (·.1 == g) = true) →
      Asks m r xs (.stmt (.declMemory T y (some (.name z))))
  | operand {e i} : (∀ g as, r ≠ .call g as) → e ∈ r :: xs → Requests C R e i → Asks m r xs i
  | result {x g as x'} : m = "push" ∧ xs.length ≤ 1 ∨ m = "pop" ∧ xs = [] →
      Received R x r g as x' → Asks m r xs (getterCall g as)
  | pushed {x g as x' i} : m = "push" → xs = [x] → Received R x r g as x' → Run g as →
      Requests C R x' i → Asks m r xs i
end Requests

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {sc : ElabScope}
  {Run : String → List RawExpr → Prop} {S : ElabScope → Scheme} {i : Call} {m : String}

/-! ## Schemes at which no request rises -/

/-- **What the comparisons use of a scheme** at `sc`. `output` is assumed of `R`, not proved here. -/
structure Keeps [FreshNames] (C : Contract) (R : RawExpr → RawExpr → Prop) (S : ElabScope → Scheme)
    (sc : ElabScope) : Prop where
  light : DispatchReserve.Light (S sc)
  passes : ∀ {Γ s s'}, Prepared C sc Γ s s' →
    peak (exprPotential (S sc).w) s' ≤ peak (exprPotential (S sc).w) s
  request : ∀ {e i}, Requests C R e i → value S i sc ≤ exprPotential (S sc).w e
  output : ∀ e e', R e e' → exprPotential (S sc).w e' ≤ exprPotential (S sc).w e
  enter : ∀ g, (S sc).head g ≤ (S sc).w.call g

/-- A request is a hoist or a statement without a call statement in it. -/
theorem request_shape {e : RawExpr} (h : Requests C R e i) :
    (∃ a, i = .hoist a) ∨ ∃ s, i = .stmt s ∧ s.flatMapDeep roots = [] := by
  induction h with
  | call | named => exact .inl ⟨_, rfl⟩
  | operand _ _ ih => exact ih
  | generated g =>
    refine .inr ⟨_, rfl, ?_⟩
    cases g with
    | assign | opAssign => simp [RawStmt.flatMapDeep, roots]
    | power _ _ _ _ _ hs | shortCircuit _ _ _ hs | ternary _ _ _ hs =>
      simp only [HoistCallTailDecreases.powerBlock, List.mem_cons, List.not_mem_nil, or_false] at hs
      first | (rcases hs with rfl | rfl | rfl) | (rcases hs with rfl | rfl)
      all_goals simp [RawStmt.flatMapDeep, roots]

variable {r : Nat} {u : ElabScope → String → Nat}

/-- The head of `held` costs no more than the call. -/
private theorem held_head (p : DispatchReserve.Part) (g : String) :
    (held r u p sc).head g ≤ (held r u p sc).w.call g := by
  simp only [held, DispatchReserve.scheme_call, charge]
  split <;> simp_all

/-- **The leading count**, at any reserve and charge that meet the conditions of the passes. -/
theorem keeps_leading [FreshNames]
    (c : TryPushCodings.Conditions (count (charge (· = callValueName) r (u sc))))
    (out : ∀ e e', R e e' → count (charge (· = callValueName) r (u sc)) e' ≤
      count (charge (· = callValueName) r (u sc)) e) :
    Keeps C R (held r u .leading) sc where
  light := DispatchReserve.scheme_light ..
  passes prep := PassCodings.prepared_peak c prep
  request h := by
    have low := TryPushCodings.requests_le c out h
    rcases request_shape h with ⟨a, rfl⟩ | ⟨s, rfl, none⟩
    · exact low
    · refine DispatchReserve.statement_le_iff.mpr ⟨?_, ?_⟩
      · simpa [held, scheme] using low
      · simp [none, most, held, scheme]
  output := out
  enter := held_head _

/-- **The payment**, at any reserve and charge that meet the conditions of the passes and leave byte
literals free. -/
theorem keeps_payment [FreshNames]
    (c : PassPaymentCharges.FreeWrites (charge (· = callValueName) r (u sc)))
    (literal : charge (· = callValueName) r (u sc) bytesLitName = 0)
    (out : LoopPaymentCharges.OutputsKeep (charge (· = callValueName) r (u sc)) R) :
    Keeps C R (held r u .payment) sc where
  light := DispatchReserve.scheme_light ..
  passes prep := PassPaymentCharges.prepared_peak c prep
  request {e i} h := by
    have low := stays_nat_iff.mp
      (LoopPaymentCharges.requests_stays (sc := sc) (sc' := sc) literal out h)
    have same : value (held r u .payment) i sc = value (held r (fun _ => u sc) .payment) i sc := by
      cases i <;> rfl
    rw [same, (DispatchReserve.general (u sc) i sc).2 (request_shape h)]; exact low
  output := out
  enter := held_head _

/-- **The outputs are charged no more than their sources** in the two reserved components. -/
structure Outputs (R : RawExpr → RawExpr → Prop) (sc : ElabScope) : Prop where
  leading : ∀ e e', R e e' → count (charge (· = callValueName) 1 (LeadingCount.lead sc)) e' ≤
    count (charge (· = callValueName) 1 (LeadingCount.lead sc)) e
  payment : LoopPaymentCharges.OutputsKeep (charge (· = callValueName) 3 (sliced hoistWeights.call)) R

/-- **The two reserved components**, from the assumption on the outputs alone. -/
theorem reserved_keeps [FreshNames] (out : Outputs R sc) :
    Keeps C R DispatchReserve.leading sc ∧ Keeps C R DispatchReserve.payment sc := by
  have passes := DispatchReserve.reserved_passes (K := (· = callValueName))
    (fun f h eq => DispatchReserve.callable_written f h (.inl eq)) sc
  exact ⟨keeps_leading passes.2 out.leading,
    keeps_payment passes.1 (by simp [charge, callValueName, bytesLitName, sliced, hoistWeights])
      out.payment⟩

/-! ## The shared comparisons -/
section Shared
variable [FreshNames] (K : Keeps C R S sc) {Γ : ECtx} {b x : RawExpr} {args xs : List RawExpr}
include K

omit [FreshNames] K in
private theorem own_value (own : Own m) :
    value S (.stmt (on x m xs)) sc = peak (exprPotential (S sc).w) (on x m xs) := by
  have none : (on x m xs).flatMapDeep roots = [] := by
    rw [RawStmt.flatMapDeep_eq]
    rcases own with rfl | rfl <;> cases x <;> simp [roots, RawStmt.blocks, builtinMember]
  simp [value, Scheme.weight, none, most, ElabLoopMeasure.stmtCount]

/-- **Preparation does not raise a push or pop.** -/
theorem prepared_le (own : Own m) (prep : Prepared C sc Γ (on b m args) (on x m xs)) :
    value S (.stmt (on x m xs)) sc ≤ value S (.stmt (on b m args)) sc := by
  rw [own_value own, own_value own]; exact K.passes prep

/-- The prepared receiver and arguments cost no more than the statement. -/
theorem operand_le (own : Own m) (prep : Prepared C sc Γ (on b m args) (on x m xs)) {e : RawExpr}
    (he : e ∈ x :: xs) : exprPotential (S sc).w e ≤ value S (.stmt (on b m args)) sc := by
  refine Nat.le_trans ?_ (prepared_le K own prep)
  rw [own_value own]
  have all := (peak_le.mp (Nat.le_refl (peak (exprPotential (S sc).w) (on x m xs)))).1
  rcases List.mem_cons.mp he with rfl | he
  · exact Nat.le_trans (part_potential_le _ (.field e m) e (.head _)) (all _ (.head _))
  · exact all e (.tail _ he)

/-- The getter call costs no more than the receiver before it was hoisted. -/
private theorem getter_le {g : String} {as : List RawExpr} {y y' : RawExpr}
    (h : Received R y x g as y') : value S (getterCall g as) sc ≤ exprPotential (S sc).w x := by
  have head := K.enter g
  cases h with
  | @getter g as₀ _ _ prep =>
    have : exprPotentials (S sc).w as ≤ exprPotentials (S sc).w as₀ :=
      potentials_le _ _ _ fun e he => by
        rcases prep e he with he | ⟨a, ha, ⟨z, rfl⟩ | out⟩
        · exact argument_le _ he
        · simp only [exprPotential, K.light.atom, Nat.zero_le]
        · exact Nat.le_trans (K.output _ _ out) (argument_le _ ha)
    simp only [value, exprPotential]; omega
  | value _ to _ =>
    have := K.output _ _ to
    simp only [value, exprPotential] at *; omega

/-- **No request of a push or pop rises above the statement**, at its own reader. -/
theorem asks_le (own : Own m) (prep : Prepared C sc Γ (on b m args) (on x m xs))
    (h : Asks C R sc Run m x xs i) : value S i sc ≤ value S (.stmt (on b m args)) sc := by
  have part {e} (he : e ∈ x :: xs) := operand_le K own prep he
  cases h with
  | argument eq he hi =>
    subst eq
    exact Nat.le_trans (K.request hi)
      (Nat.le_trans (part_potential_le _ (.call _ _) _ he) (part (.head _)))
  | late T y z =>
    exact Nat.le_trans (DispatchReserve.capture_le K.light (args := [])
      ⟨.name z, T, y, .inr ⟨z, rfl⟩, .inr (.inl rfl)⟩) (Nat.zero_le _)
  | operand _ he hi => exact Nat.le_trans (K.request hi) (part he)
  | result _ h => exact Nat.le_trans (getter_le K h) (part (.head _))
  | pushed _ eq h _ hi =>
    subst eq
    refine Nat.le_trans (K.request hi) (Nat.le_trans ?_ (part (.tail _ (.head _))))
    cases h with
    | getter => exact Nat.le_refl _
    | value _ _ low => exact K.output _ _ low

/-- **An argument that is a call**: neither its hoist, nor the call itself, nor a capture of one of
its operands rises above the statement. -/
theorem call_argument (own : Own m) (prep : Prepared C sc Γ (on b m args) (on x m xs)) {f : String}
    {as : List RawExpr} (h : .call f as ∈ xs) {res w t c₀ rn sf} :
    let n := value S (.stmt (on b m args)) sc
    value S (.hoist (.call f as)) sc ≤ n ∧ value S (.callRet f as res w t c₀ rn sf) sc ≤ n ∧
      ∀ t, Capture (Operand as) t → value S (.stmt t) sc ≤ n := by
  have call := Nat.le_trans
    (DispatchReserve.statement_call (S := S) (sc := sc) (s := on x m xs) (.tail _ h))
    (prepared_le K own prep)
  have head := K.enter f
  refine ⟨call, ?_, fun t ht => ?_⟩
  · simp only [value] at call ⊢; omega
  · have := DispatchReserve.capture_le K.light ht; omega

/-! ## Strict descent -/

/-- **The arguments of a receiver `g(as)` cost less by the charge of `g`.** -/
theorem argument_drops (own : Own m) {g : String} {as : List RawExpr}
    (prep : Prepared C sc Γ (on b m args) (on (.call g as) m xs)) {e : RawExpr} (he : e ∈ as)
    (h : Requests C R e i) :
    value S i sc + (S sc).w.call g ≤ value S (.stmt (on b m args)) sc := by
  have := K.request h
  have := argument_le (S sc).w he
  have := operand_le K own prep (.head _)
  simp only [exprPotential] at *; omega

/-- **The operands of a power that is the receiver or an argument** cost less by the charge of `**`. -/
theorem power_drops (own : Own m) (prep : Prepared C sc Γ (on b m args) (on x m xs))
    {a k e : RawExpr} (power : .binop .pow a k ∈ x :: xs) (he : e ∈ [a, k]) (h : Requests C R e i) :
    value S i sc + (S sc).w.binary .pow ≤ value S (.stmt (on b m args)) sc := by
  have := K.request h
  have := operand_le K own prep power
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;> simp only [exprPotential] at * <;> omega
end Shared

/-! ## At the two reserved components -/
section Reserved
variable [FreshNames] {Γ : ECtx} {b x : RawExpr} {args xs as : List RawExpr} {e : RawExpr}

/-- **Both components drop** at the arguments of a receiver `#callValue(as)`, by the reserve. -/
theorem callValue_drops (out : Outputs R sc) (own : Own m)
    (prep : Prepared C sc Γ (on b m args) (on (.call callValueName as) m xs)) (he : e ∈ as)
    (h : Requests C R e i) :
    value DispatchReserve.leading i sc < value DispatchReserve.leading (.stmt (on b m args)) sc ∧
    value DispatchReserve.payment i sc < value DispatchReserve.payment (.stmt (on b m args)) sc := by
  have K := reserved_keeps (C := C) out
  have low := argument_drops K.1 own prep he h
  have low' := argument_drops K.2 own prep he h
  simp only [held, DispatchReserve.scheme_call, charge, if_true] at low low'
  omega

/-- **The count drops** at the arguments of a receiver that calls an encoder not declared in scope. -/
theorem encoder_drops (out : Outputs R sc) (own : Own m) {g : String} (coder : encodeBuiltin g = true)
    (builtin : sc.funs.all (·.1 != g) = true)
    (prep : Prepared C sc Γ (on b m args) (on (.call g as) m xs)) (he : e ∈ as)
    (h : Requests C R e i) :
    value DispatchReserve.leading i sc < value DispatchReserve.leading (.stmt (on b m args)) sc := by
  have low := argument_drops (reserved_keeps (C := C) out).1 own prep he h
  have one := LeadingCount.lead_encoder coder builtin
  have := (DispatchReserve.charge_le (K := (· = callValueName)) (r := 1) (LeadingCount.lead sc) g).1
  simp only [held, DispatchReserve.scheme_call] at low
  omega

/-- **The payment drops** at the operands of a power that is the receiver or an argument, by the unit of
the loop that it writes. -/
theorem loop_unit_drops (out : Outputs R sc) (own : Own m)
    (prep : Prepared C sc Γ (on b m args) (on x m xs)) {a k : RawExpr}
    (power : .binop .pow a k ∈ x :: xs) (he : e ∈ [a, k]) (h : Requests C R e i) :
    value DispatchReserve.payment i sc < value DispatchReserve.payment (.stmt (on b m args)) sc :=
  power_drops (reserved_keeps (C := C) out).2 own prep power he h

/-! ## Behind a last component -/

/-- The two reserved components before a last one. -/
noncomputable abbrev rank (q : Call → ElabScope → Nat) : Call → ElabScope → (Nat × Nat) × Nat :=
  pair (pair (value DispatchReserve.leading) (value DispatchReserve.payment)) q

/-- `q` drops from `s` to `i` where both reserved components tie. Assumed below, not proved. -/
abbrev Ties (q : Call → ElabScope → Nat) (s : RawStmt) (sc : ElabScope) (i : Call) : Prop :=
  value DispatchReserve.leading i sc = value DispatchReserve.leading (.stmt s) sc →
    value DispatchReserve.payment i sc = value DispatchReserve.payment (.stmt s) sc →
      q i sc < q (.stmt s) sc

variable {q : Call → ElabScope → Nat}

/-- **Every request of a push or pop is below the statement**, given the ties. -/
theorem asks_lower (out : Outputs R sc) (own : Own m)
    (prep : Prepared C sc Γ (on b m args) (on x m xs)) (h : Asks C R sc Run m x xs i)
    (tie : Ties q (on b m args) sc i) :
    WellFoundedRelation.rel (rank q i sc) (rank q (.stmt (on b m args)) sc) := by
  have K := reserved_keeps (C := C) out
  rcases Nat.lt_or_eq_of_le (asks_le K.1 own prep h) with low | same
  · exact Prod.Lex.left _ _ (Prod.Lex.left _ _ low)
  rcases Nat.lt_or_eq_of_le (asks_le K.2 own prep h) with low | same'
  · exact rel_iff.mpr (.inl (rel_iff.mpr (.inr ⟨same, low⟩)))
  · exact rel_iff.mpr (.inr ⟨Prod.ext same same', tie same same'⟩)

variable [DecidableRel (WellFoundedRelation.rel (α := (Nat × Nat) × Nat))]

/-- The getter call `g(as)` returns a storage array at the knot measured by `p`. -/
def Returned (C : Contract) (p : Call → ElabScope → (Nat × Nat) × Nat) (sc : ElabScope) (g : String)
    (as : List RawExpr) : Prop := ∃ st memo result next nextMemo,
  knotWith (weightedRank C p) C (getterCall g as) sc st memo = .ok ((result, next), nextMemo) ∧
    StorageArray result.1

/-- **The field `pushValue` at the reserved rank**, given the outputs and the ties. -/
theorem pushValue (within : WithinV2 C R (rank q)) (out : ∀ sc, Outputs R sc) (b a : RawExpr)
    (value : ∀ f args, b ≠ .call f args)
    (ties : ∀ sc Γ r x i, Prepared C sc Γ (on b "push" [a]) (on r "push" [x]) →
      Asks C R sc (Returned C (rank q) sc) "push" r [x] i → Ties q (on b "push" [a]) sc i) :
    Always C (rank q) (.call (.field b "push") [a]) := by
  have low {sc Γ r x i} (prep : Prepared C sc Γ (on b "push" [a]) (on r "push" [x]))
      (h : Asks C R sc (Returned C (rank q) sc) "push" r [x] i) :=
    asks_lower (out sc) (.inl rfl) prep h (ties sc Γ r x i prep h)
  refine StatementPushValueGeneralOrder.pushValue within b a value ⟨?_, ?_, ?_, ?_⟩
  · intro sc Γ r x prep e he i h
    refine low prep ?_
    by_cases call : ∃ g as, r = .call g as
    · obtain ⟨g, as, rfl⟩ := call; exact .argument rfl he h
    · have plain (g as) (eq : r = .call g as) : False := call ⟨g, as, eq⟩
      refine .operand plain ?_ h
      unfold hoistedFirst at he
      split at he
      · exact (plain _ _ rfl).elim
      · exact he
  · exact fun sc Γ g as x prep order known T y z => low prep (.late T y z rfl order known)
  · exact fun sc Γ r x g as x' prep h => low prep (.result (.inl ⟨rfl, Nat.le_refl _⟩) h)
  · exact fun sc Γ r x g as x' prep h st memo result next nextMemo run array i hi =>
      low prep (.pushed rfl rfl h ⟨st, memo, result, next, nextMemo, run, array⟩ hi)

/-- **The field `pushMany` at the reserved rank**, given the outputs and the ties. -/
theorem pushMany (within : WithinV2 C R (rank q)) (out : ∀ sc, Outputs R sc) (b a a' : RawExpr)
    (args : List RawExpr)
    (ties : ∀ sc Γ r x x' xs i,
      Prepared C sc Γ (on b "push" (a :: a' :: args)) (on r "push" (x :: x' :: xs)) →
      Asks C R sc (fun _ _ => False) "push" r (x :: x' :: xs) i →
        Ties q (on b "push" (a :: a' :: args)) sc i) :
    Always C (rank q) (.call (.field b "push") (a :: a' :: args)) := by
  intro sc st memo
  have low {Γ r x x' xs i}
      (prep : Prepared C sc Γ (on b "push" (a :: a' :: args)) (on r "push" (x :: x' :: xs)))
      (h : Asks C R sc (fun _ _ => False) "push" r (x :: x' :: xs) i) :=
    asks_lower (out sc) (.inl rfl) prep h (ties sc Γ r x x' xs i prep h)
  exact StatementPushManyGeneralOrder.pushMany within b a a' args sc st memo
    (fun f as x x' xs prep e he i h => low prep (.argument rfl he h))
    (fun f as x x' xs prep order known T y z => low prep (.late T y z rfl order known))
    (fun e x x' xs plain prep y hy i h => low prep (.operand plain hy h))
end Reserved

/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementPushPopReserve.reserved_keeps' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms reserved_keeps
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementPushPopReserve.asks_le' depends on
  axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms asks_le
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementPushPopReserve.call_argument' depends on
  axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms call_argument
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementPushPopReserve.callValue_drops' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms callValue_drops
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementPushPopReserve.encoder_drops' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms encoder_drops
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementPushPopReserve.loop_unit_drops' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms loop_unit_drops
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementPushPopReserve.pushValue' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pushValue
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementPushPopReserve.pushMany' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pushMany

end Solidity.ElabKnotLaws.RankClosed.StatementPushPopReserve

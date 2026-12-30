import Solidity.Correctness.Elab.KnotStable.RankClosed.DispatchReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.TryPushNested

/-!
# The requests of a `try` at the raised reserved components

`TryPushPaymentCharges.TryRequest` lists what a `try`/`catch` asks of the knot. `other_le` shows that
a component of a scheme does not rise at any of them but the self call, from the reader of the
request to that of the statement:

* `operand`: a prepared operand is asked for hoists and for statements that hoisting writes, never
  for a `.callRet`; so no head is charged here and no bound of a head by its call is needed.
* `check`, `binder`: worth nothing.
* `own`, `clause`: a statement of a block, with the heads of the call statements in it, which the
  whole statement is charged for too.

**The self call.** `attempt` asks for the `.callRet` of `g`, whatever the receiver of the `try` is. Its
arguments are names and literals and cost nothing (`attempt_value`). So under the premises of that
request it stays below the statement exactly if the head of `g` does (`attempt_iff`). That is the
hypothesis `SelfPaid`. `DispatchReserve.value` does not charge the statement for `g`, and
`attempt_rises` is a `try` where the hypothesis fails at every positive reserve. A component that
charges `g` at every `tryCall`, for any receiver, would settle it.

**What is used of the component.** The theorems hold for any `V` with `Reads S V`, and of the scheme
they use `Meets`. `value_reads` gives `Reads` for the landed `value`. What the comparisons need of
`roots` is in `plain_rootless`, `plain_value` and `value_reads`; the counterexample `attempt_rises`
also evaluates it. For another component of the same scheme that charges more calls of a statement,
only `Reads` and `SelfPaid` have to be proved again; `plain_none` serves any list of such calls.

**At a scheme.** `payment_meets` and `leading_meets` give `Meets` for any heads and any charges that
are free on `TryPushCodings.Written`; the passes are proved to raise nothing there. `raised_payment`
and `raised_leading` are the instances at `raised`, for any reserve, any such `u` and a `K` without
such names. `fields` has the fields `leading_le` and `payment_le` of `TryPushNested.Transfers` at the
reserves 1 and 3. Assumed there: that hoisting raises neither charge (`leadingOut`, `paymentOut`) and
`SelfPaid` for both components.

The comparisons are `≤`. The field `last_lt`, a strict drop where both components tie, is not treated.
`Solidity.Goals.elabKernelTotal` stays open.
-/
namespace Solidity.ElabKnotLaws.RankClosed.RaisedStatementEffects
open Semantics ElabV2 ElabV3 ElabAgree
open ElabAgree.StmtDecreases (Prepared)
open ElabAgree.TryDecreases (SimpleRaw DecodeCheck)
open ElabAgree.HoistCallTailDecreases (Requests Generated powerBlock)
open LoopCodings (most peak peaks peak_le most_le)
open LoopPayment (hoistWeights)
open LoopPaymentCharges (OutputsKeep)
open OutputCodings (count)
open SlicePayment (paymentAt sliced)
open TryPushCodings (Written asked)
open TryPushPaymentCharges (TryRequest)
open DispatchReserve

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {S : ElabScope → Scheme}
  {V : Call → ElabScope → Nat} {sc sc' : ElabScope} {s : RawStmt} {i : Call}

/-! ## What is used of a component -/

/-- The scheme with free heads. -/
def freed (S : ElabScope → Scheme) (sc : ElabScope) : Scheme := { S sc with head := fun _ => 0 }

/-- The statements that a `try` asks for and that are not its own: those that hoisting an operand
writes, the decode checks and a clause's bare binder. -/
inductive Plain (R : RawExpr → RawExpr → Prop) : RawStmt → Prop
  | generated {e s} : Generated R e s → Plain R s
  | check {rets t} : DecodeCheck rets t → Plain R t
  | binder (T x) : Plain R (.declMemory T x none)

/-- **What the comparisons use of a component `V` of the scheme `S`.** -/
structure Reads (R : RawExpr → RawExpr → Prop) (S : ElabScope → Scheme)
    (V : Call → ElabScope → Nat) : Prop where
  hoist : ∀ e sc, V (.hoist e) sc = exprPotential (S sc).w e
  callRet : ∀ f as res w t c rn sf sc,
    V (.callRet f as res w t c rn sf) sc = (S sc).head f + exprPotentials (S sc).w as
  /-- Heads do not count at a plain statement. -/
  plain : ∀ s sc, Plain R s → V (.stmt s) sc =
    LoopCodings.peak (exprPotential (S sc).w) s + (S sc).unit * ElabLoopMeasure.stmtCount s
  peak : ∀ s sc, peak (exprPotential (S sc).w) s ≤ V (.stmt s) sc
  /-- A statement in a block is covered, the heads of its call statements included. -/
  nested : ∀ s b t sc sc', b ∈ s.blocks → t ∈ b → S sc' = S sc → V (.stmt t) sc' ≤ V (.stmt s) sc

/-- **What the comparisons use of the scheme**, at the statement `s` and its reader. -/
structure Meets [FreshNames] (C : Contract) (R : RawExpr → RawExpr → Prop) (S : ElabScope → Scheme)
    (sc : ElabScope) (s : RawStmt) : Prop where
  light : Light (S sc)
  unary : (S sc).w.unary = 0
  /-- The passes before hoisting do not raise the costliest expression. -/
  passes : ∀ Γ s', Prepared C sc Γ s s' →
    LoopCodings.peak (exprPotential (S sc).w) s' ≤ LoopCodings.peak (exprPotential (S sc).w) s
  /-- With free heads, no request of an expression costs more than it. -/
  requests : ∀ e i, Requests C R e i → value (freed S) i sc ≤ exprPotential (S sc).w e

/-! ### The landed component: the uses of `roots` -/

/-- The statements that make a call of their own: a call, a `try` and a send. -/
def Calling : RawStmt → Prop
  | .call .. | .tryCall .. | .send .. => True
  | _ => False

/-- **A plain statement makes no call of its own**, at any depth: every list that is empty at the
other statements is empty there. -/
theorem plain_none {α : Type} {f : RawStmt → List α} (none : ∀ s, ¬ Calling s → f s = [])
    (h : Plain R s) : s.flatMapDeep f = [] := by
  cases h with
  | binder => simp [RawStmt.flatMapDeep, none, Calling]
  | check h => cases h <;> simp [RawStmt.flatMapDeep, none, Calling]
  | generated h =>
    cases h with
    | power _ _ _ _ _ hs =>
      simp only [powerBlock, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl <;> simp [RawStmt.flatMapDeep, none, Calling]
    | shortCircuit _ _ _ hs | ternary _ _ _ hs =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;> simp [RawStmt.flatMapDeep, none, Calling]
    | _ => simp [RawStmt.flatMapDeep, none, Calling]

/-- A plain statement has no root. -/
theorem plain_rootless (h : Plain R s) : s.flatMapDeep roots = [] :=
  plain_none (fun s h => by cases s <;> first | rfl | exact absurd trivial h) h

/-- **A plain statement costs its expressions and its loops**, whatever the heads cost. -/
theorem plain_value (h : Plain R s) : value S (.stmt s) sc =
    peak (exprPotential (S sc).w) s + (S sc).unit * ElabLoopMeasure.stmtCount s := by
  simp only [value, Scheme.weight, plain_rootless h, most, Nat.max_zero]

/-- **The landed component** of any scheme. -/
theorem value_reads (R : RawExpr → RawExpr → Prop) (S : ElabScope → Scheme) :
    Reads R S (value S) where
  hoist _ _ := rfl
  callRet _ _ _ _ _ _ _ _ _ := rfl
  plain _ _ := plain_value
  peak _ _ := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_add_right _ _)
  nested _ _ _ _ _ hb ht same := nested_le hb ht same

/-! ## The comparisons, for any component -/

section Compare
variable [FreshNames] {e : RawExpr} {g : String} {args : List RawExpr}
  {rets : List (RawTy × String)} {ok err : List RawStmt} {code : Option String}
  {pnc other : List RawStmt}

omit [FreshNames] in
/-- What an expression requests, a hoist or a plain statement, costs the same with free heads
(`TailAlignedRoute.requests_no_result`: it is no `.callRet`). -/
private theorem request_value (r : Reads R S V) {a : RawExpr} (h : Requests C R a i) :
    V i sc = value (freed S) i sc := by
  induction h with
  | operand _ _ ih => exact ih
  | generated g => exact (r.plain _ _ (.generated g)).trans (plain_value (S := freed S) (.generated g)).symm
  | _ => exact r.hoist _ _

omit [FreshNames] in
/-- Simple values cost nothing. -/
private theorem simple_free (L : Light (S sc)) (unary : (S sc).w.unary = 0) {a : RawExpr}
    (h : SimpleRaw a) : exprPotential (S sc).w a = 0 := by
  unfold SimpleRaw at h
  split at h <;> first | contradiction | simp only [exprPotential, L.atom, unary]

omit [FreshNames] in
/-- Decode checks are worth nothing. -/
private theorem check_value (r : Reads R S V) (L : Light (S sc)) (unary : (S sc).w.unary = 0)
    {t : RawStmt} (h : DecodeCheck rets t) : V (.stmt t) sc = 0 := by
  rw [r.plain _ _ (.check h)]
  cases h <;> try unfold inTyCond
  all_goals
    try split
    all_goals simp [LoopCodings.peak, most, RawStmt.exprs, exprPotential, L.atom, unary,
      L.binary .and nofun, L.binary .le nofun, L.binary .lt nofun, ElabLoopMeasure.stmtCount]

/-- A request of a `try` is its self call, with the premises of `TryRequest.attempt`, or it does not
rise. -/
private theorem self_or_le (r : Reads R S V)
    (m : Meets C R S sc (.tryCall e g args rets ok err code pnc other))
    (same : S {sc with top := false} = S sc)
    (h : TryRequest C R e g args rets ok err code pnc other sc i sc') :
    (∃ raw targets, i = .callRet g raw none 256 targets false false true ∧ sc' = sc ∧
      sc.funs.any (·.1 == g) = true ∧ fnExternalEntry C g = true ∧ raw.length = args.length ∧
      ∀ a ∈ raw, SimpleRaw a) ∨
    V i sc' ≤ V (.stmt (.tryCall e g args rets ok err code pnc other)) sc := by
  cases h with
  | attempt targets declared entry len simple =>
    exact .inl ⟨_, targets, rfl, rfl, declared, entry, len, simple⟩
  | operand prep ha hi =>
    rw [request_value r hi]
    exact .inr <| Nat.le_trans (m.requests _ _ hi) <| Nat.le_trans
      ((peak_le.mp (m.passes _ _ prep)).1 _ ha) (r.peak _ _)
  | check ht => exact .inr (check_value r m.light m.unary ht ▸ Nat.zero_le _)
  | own ht =>
    rcases ht with ht | ⟨_, ht⟩ <;>
      exact .inr (r.nested _ _ _ _ _ (by simp [RawStmt.blocks]) ht rfl)
  | clause ht =>
    rcases ht with ht | ht | ht <;>
      exact .inr (r.nested _ _ _ _ _ (by simp [RawStmt.blocks]) ht same)
  | binder =>
    rw [r.plain _ _ (.binder _ _)]
    simp [LoopCodings.peak, most, RawStmt.exprs, ElabLoopMeasure.stmtCount]

/-- **Every request of a `try` but its self call does not rise**, from the reader of the request to
that of the statement. -/
theorem other_le (r : Reads R S V)
    (m : Meets C R S sc (.tryCall e g args rets ok err code pnc other))
    (same : S {sc with top := false} = S sc)
    (h : TryRequest C R e g args rets ok err code pnc other sc i sc')
    (rest : ∀ raw targets, i ≠ .callRet g raw none 256 targets false false true) :
    V i sc' ≤ V (.stmt (.tryCall e g args rets ok err code pnc other)) sc :=
  (self_or_le r m same h).resolve_left fun ⟨raw, targets, eq, _⟩ => rest raw targets eq

/-! ### The self call -/

omit [FreshNames] in
/-- **The arguments of the self call cost nothing**: it is worth the head of `g`. -/
theorem attempt_value (r : Reads R S V) (L : Light (S sc)) (unary : (S sc).w.unary = 0)
    {raw : List RawExpr} (simple : ∀ a ∈ raw, SimpleRaw a) (targets : Bool) :
    V (.callRet g raw none 256 targets false false true) sc = (S sc).head g := by
  rw [r.callRet, Nat.le_zero.mp (potentials_le (S sc).w raw 0 fun a ha =>
    Nat.le_of_eq (simple_free L unary (simple a ha))), Nat.add_zero]

/-- **The one hypothesis on the self call** of `g`: where `g` is in scope and an external entry, its
head costs no more than the statement `s`. Production makes the call under further guards, and at
any receiver of the `try`. -/
def SelfPaid (C : Contract) (S : ElabScope → Scheme) (V : Call → ElabScope → Nat) (g : String)
    (s : RawStmt) (sc : ElabScope) : Prop :=
  sc.funs.any (·.1 == g) = true → fnExternalEntry C g = true → (S sc).head g ≤ V (.stmt s) sc

omit [FreshNames] in
/-- **`SelfPaid` is exactly the comparison at `attempt`**, under the premises of that request. -/
theorem attempt_iff (r : Reads R S V) (L : Light (S sc)) (unary : (S sc).w.unary = 0) :
    (sc.funs.any (·.1 == g) = true → fnExternalEntry C g = true → ∀ raw targets,
      raw.length = args.length → (∀ a ∈ raw, SimpleRaw a) →
        V (.callRet g raw none 256 targets false false true) sc ≤ V (.stmt s) sc) ↔
      SelfPaid C S V g s sc := by
  constructor
  · intro h declared entry
    have simple : ∀ a ∈ List.replicate args.length (RawExpr.num 0), SimpleRaw a := fun a ha => by
      rw [(List.mem_replicate.mp ha).2]; trivial
    exact attempt_value r L unary simple false ▸
      h declared entry _ false List.length_replicate simple
  · intro paid declared entry raw targets _ simple
    exact attempt_value r L unary simple targets ▸ paid declared entry

/-- **Every request of a `try` does not rise**, where the self call is paid. -/
theorem request_le (r : Reads R S V)
    (m : Meets C R S sc (.tryCall e g args rets ok err code pnc other))
    (same : S {sc with top := false} = S sc)
    (paid : SelfPaid C S V g (.tryCall e g args rets ok err code pnc other) sc)
    (h : TryRequest C R e g args rets ok err code pnc other sc i sc') :
    V i sc' ≤ V (.stmt (.tryCall e g args rets ok err code pnc other)) sc := by
  rcases self_or_le r m same h with ⟨raw, targets, rfl, rfl, declared, entry, len, simple⟩ | low
  · exact (attempt_iff r m.light m.unary).mpr paid declared entry raw targets len simple
  · exact low

end Compare

/-! ## The two parts of a scheme -/

section Parts
variable [FreshNames] {c k : String → Nat} {p : Part}

omit [FreshNames] in
private theorem freed_value (eq : S sc = scheme c k p) (i : Call) :
    value (freed S) i sc = value (fun _ => scheme c (fun _ => 0) p) i sc := by
  have : freed S sc = scheme c (fun _ => 0) p := by rw [freed, eq]; cases p <;> rfl
  cases i <;> simp only [value, this]

/-- **The payment**, at charges `c` free on the names in `Written`, for outputs that keep it. -/
theorem payment_meets (eq : S sc = scheme c k .payment) (free : ∀ f, Written f → c f = 0)
    (out : OutputsKeep c R) (s : RawStmt) : Meets C R S sc s where
  light := eq ▸ scheme_light ..
  unary := by rw [eq]; rfl
  passes Γ s' prep := by
    rw [eq]; exact PassPaymentCharges.prepared_peak ⟨fun f h _ => free f h⟩ prep
  requests e i h := by
    rw [freed_value eq, value_payment, eq]
    exact StatementLexLift.stays_nat_iff.mp (LoopPaymentCharges.requests_stays (sc := sc)
      (free _ (.fixed (by decide))) out h)

/-- **The leading count**, likewise. -/
theorem leading_meets (eq : S sc = scheme c k .leading) (free : ∀ f, Written f → c f = 0)
    (out : ∀ e a, R e a → count c a ≤ count c e) (s : RawStmt) : Meets C R S sc s where
  light := eq ▸ scheme_light ..
  unary := by rw [eq]; rfl
  passes Γ s' prep := by
    rw [eq]
    have low := peak_le.mp (Nat.le_refl (peak (count c) s))
    have := TryPushCodings.prepared_le (TryPushCodings.count_conditions free) prep
    obtain ⟨s₁, s₂, s₃, order, fn, bytes, narrow⟩ := prep
    have blocks : s'.blocks = s.blocks := (RawStmt.mapExprsM_blocks _ _ _ narrow).trans <|
      (RawStmt.bytesStmt_blocks C Γ _ _ bytes).trans
        ((RawStmt.mapExprsM_blocks _ _ _ fn).trans (RawStmt.mapExprsM_blocks _ _ _ order))
    exact peak_le.mpr ⟨most_le.mp (Nat.le_trans this (most_le.mpr low.1)), blocks ▸ low.2⟩
  requests e i h := by
    rw [freed_value eq, value_count (fun _ => c), eq]
    exact TryPushCodings.requests_le (TryPushCodings.count_conditions free) out h

end Parts

/-! ## At the raised form -/

section Raised
variable {K : String → Prop} {r : Nat} {u : ElabScope → String → Nat} {p : Part}

/-- A reserve at names outside `Written` leaves those free. -/
theorem charge_free (out : ∀ f, Written f → ¬ K f) {c : String → Nat}
    (free : ∀ f, Written f → c f = 0) (f : String) (h : Written f) : charge K r c f = 0 :=
  (if_neg (out f h)).trans (free f h)

/-- `sliced hoistWeights.call` is free on every name in `Written`; `sliced_free` leaves out
`bytesLitName`. -/
private theorem sliced_written (f : String) (h : Written f) : sliced hoistWeights.call f = 0 :=
  if eq : f = bytesLitName then eq ▸ TryPushPaymentCharges.sliced_literal
  else PassPaymentCharges.sliced_free.free f h eq

/-- The leading component with a reserve of one at the names in `K`. -/
noncomputable abbrev raisedLeading (K : String → Prop) : ElabScope → Scheme :=
  raised K 1 LeadingCount.lead .leading
/-- The payment with a reserve of three. -/
noncomputable abbrev raisedPayment (K : String → Prop) : ElabScope → Scheme :=
  raised K 3 (fun _ => sliced hoistWeights.call) .payment

variable [FreshNames]

/-- **The raised count meets the premises**, at any reserve `r` and any `u` that is free on
`Written`, where `K` has no name in it and hoisting does not raise the charge. -/
theorem raised_leading (out : ∀ f, Written f → ¬ K f) (free : ∀ f, Written f → u sc f = 0)
    (keep : ∀ e a, R e a → count (charge K r (u sc)) a ≤ count (charge K r (u sc)) e)
    (s : RawStmt) : Meets C R (raised K r u .leading) sc s :=
  leading_meets rfl (charge_free out free) keep s

/-- **The raised payment**, likewise. -/
theorem raised_payment (out : ∀ f, Written f → ¬ K f) (free : ∀ f, Written f → u sc f = 0)
    (keep : OutputsKeep (charge K r (u sc)) R) (s : RawStmt) :
    Meets C R (raised K r u .payment) sc s :=
  payment_meets rfl (charge_free out free) keep s

variable {e : RawExpr} {g : String} {args : List RawExpr} {rets : List (RawTy × String)}
  {ok err : List RawStmt} {code : Option String} {pnc other : List RawStmt}

/-- **The fields `leading_le` and `payment_le` of `TryPushNested.Transfers`** at a `try`, for any two
components that read the raised schemes, any `v` and any `K` without a name in `Written`. Neither
needs the bound at the landed coding or charge that the field offers, nor the tie. -/
theorem fields {A B : Call → ElabScope → Nat} (a : Reads R (raisedLeading K) A)
    (b : Reads R (raisedPayment K) B) (out : ∀ f, Written f → ¬ K f)
    (leadingOut : ∀ e a, R e a → count (charge K 1 (LeadingCount.lead sc)) a ≤
      count (charge K 1 (LeadingCount.lead sc)) e)
    (paymentOut : OutputsKeep (charge K 3 (sliced hoistWeights.call)) R)
    (v : String → Nat) :
    let s := RawStmt.tryCall e g args rets ok err code pnc other
    let Asked := TryRequest C R e g args rets ok err code pnc other sc
    SelfPaid C (raisedLeading K) A g s sc → SelfPaid C (raisedPayment K) B g s sc →
    (∀ i sc', Asked i sc' → asked (OutputCodings.codings sc) i ≤ peak (OutputCodings.codings sc) s →
      A i sc' ≤ A (.stmt s) sc) ∧
    ∀ i sc', Asked i sc' → A i sc' = A (.stmt s) sc →
      paymentAt v i sc' ≤ paymentAt v (.stmt s) sc → B i sc' ≤ B (.stmt s) sc :=
  fun paidA paidB =>
    ⟨fun _ _ h _ => request_le a (raised_leading out (fun _ w =>
        LeadingCount.lead_other (PassCodings.coding_unwritten w)) leadingOut _) rfl paidA h,
      fun _ _ h _ _ => request_le b (raised_payment out sliced_written paymentOut _) rfl paidB h⟩

/-- `fields` at the landed components and the working `K`, in the form that `Transfers` takes; the
field `last_lt` is left as it is there. -/
example (q : Call → ElabScope → Nat) (v : String → Nat)
    (leadingOut : ∀ e a, R e a → count (charge Callable 1 (LeadingCount.lead sc)) a ≤
      count (charge Callable 1 (LeadingCount.lead sc)) e)
    (paymentOut : OutputsKeep (charge Callable 3 (sliced hoistWeights.call)) R) :
    let s := RawStmt.tryCall e g args rets ok err code pnc other
    let Asked := TryRequest C R e g args rets ok err code pnc other sc
    let A := value (raisedLeading Callable)
    let B := value (raisedPayment Callable)
    SelfPaid C (raisedLeading Callable) A g s sc → SelfPaid C (raisedPayment Callable) B g s sc →
    (∀ i sc', Asked i sc' → A i sc' = A (.stmt s) sc → B i sc' = B (.stmt s) sc →
      q i sc' < q (.stmt s) sc) → TryPushNested.Transfers v A B q s sc Asked :=
  fun paidA paidB last =>
    have low := fields (value_reads R _) (value_reads R _) callable_written leadingOut paymentOut v
      paidA paidB
    ⟨low.1, low.2, last⟩

/-- **`SelfPaid` fails at the landed component**, for every positive reserve, whatever `K` and `u`
are: from `try this.g()` with empty blocks, which is worth nothing, to its self call, which meets the
premises of `TryRequest.attempt` in some contract and scope. -/
theorem attempt_rises (pos : 0 < r) : ∃ (C : Contract) (sc : ElabScope) (i : Call),
    let s := RawStmt.tryCall (.env .selfAddress) "g" [] [] [] [] none [] []
    TryRequest C R (.env .selfAddress) "g" [] [] [] [] none [] [] sc i sc ∧
    value (raised K r u p) (.stmt s) sc < value (raised K r u p) i sc ∧
    ¬ SelfPaid C (raised K r u p) (value (raised K r u p)) "g" s sc := by
  let d : FunDecl := { params := [], body := [] }
  have declared : ({ funs := [("g", d)] } : ElabScope).funs.any (·.1 == "g") = true := by decide
  have entry : fnExternalEntry { vars := [], funs := [("g", d)] } "g" = true := by decide
  have zero : value (raised K r u p)
      (.stmt (.tryCall (.env .selfAddress) "g" [] [] [] [] none [] [])) { funs := [("g", d)] } = 0 := by
    cases p <;> simp [value, raised, scheme, Scheme.weight, peak, peaks, most, roots,
      RawStmt.flatMapDeep, ElabLoopMeasure.stmtCount, ElabLoopMeasure.listCount, exprPotential,
      SlicePayment.withCalls, OutputCodings.callWeights, hoistWeights]
  have high : 0 < (raised K r u p { funs := [("g", d)] }).head "g" := by
    simp only [raised, scheme_call]; omega
  refine ⟨_, _, _, .attempt (raw := []) false declared entry rfl nofun, ?_, fun paid => ?_⟩
  · rw [zero]; exact Nat.lt_of_lt_of_le high (Nat.le_add_right _ _)
  · have := paid declared entry; omega

end Raised

/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementEffects.request_le' depends on
  axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms request_le
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementEffects.fields' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fields
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementEffects.attempt_rises' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms attempt_rises

end Solidity.ElabKnotLaws.RankClosed.RaisedStatementEffects

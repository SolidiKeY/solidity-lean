import Solidity.Correctness.Elab.KnotStable.RankClosed.DispatchReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.TryPushNested

/-!
# `try`/`catch` at the raised rank

The comparisons of the field `tryCall` of `StatementCasesV2.StatementFamilies` at the two components
of the raised rank, `DispatchReserve.value` at `leading K` and at `payment K`. `K` is any set of names
that holds none of `TryPushCodings.Written`; the working instance is `DispatchReserve.Callable`.

`valueAt ρ S` is `value S` with a list `ρ` of the calls that a statement is charged for, in place of
`roots` (`valueAt_roots`). The comparisons ask `Quiet` of `ρ`: only call statements, `try` and sends
are charged for a call. So they also hold where `ρ` lists the self call of a `try` as well.

| request of `TryRequest` | why it costs at most `n` | lemma |
|---|---|---|
| `operand` | the passes and hoisting raise nothing (`Meets`), and it makes no call of its own | `request_quiet`, `expr_le` |
| `attempt` | the condition `SelfCovered` at `n`, which is this comparison itself | `selfCovered_iff` |
| `check`, `binder` | they cost nothing | `check_zero`, `binder_zero` |
| `own`, `clause`, at the reader of each | a statement of a block, with the calls that `ρ` lists in it | `nested_le` |

Here `n` is any bound that is at least the value of the statement. `nested_call_le` compares a call
that `ρ` lists in a nested statement, on its source arguments. `try_le` is the result at any scheme
that meets `Meets`, `raised_meets` gives `Meets` at any reserve and any charge `u` that is free on
`Written` and does not read `top`, and `final_le` is the result at the two components.
`tryBounds_iff` and `tryCall` carry it to a rank with a last component `q`; `final_bounds_iff` is
`tryBounds_iff` at the two raised components.

**The self call.** `SelfCovered C S sc g args n` says that, where `TryRequest.attempt` calls
`this.g(args)`, `n` is at least the head of `g` plus the largest cost of its converted arguments.
`value` does not meet it: `landed_fails` refutes it, and the bounds, at `try this.g() {} catch {}`.
It holds where `ρ` lists the self call (`selfCovered_of_root`).

**The last component.** By `tryBounds_iff` what is left is that `q` drops at each request where both
components tie. `potential C` does not: `potential_fails` refutes the bounds at
`try this.g(1) {} catch {}` with it, also where `ρ` lists the self call. There the attempt
has to drop at another component, or the statement has to cost more than the call.

Named inputs, not proved here: `SelfCovered`, the drop of `q` on a tie, `OutputsLow` and `outputs`.
The guards of `TryRequest.attempt` are fewer than those of production, which also compares types. The
inequality of `DispatchReserve.hoist_callRet_iff` for a name outside `K` is not used: no request of an
expression is a `.callRet` (`request_quiet`). `Solidity.Goals.elabKernelTotal` stays open.
-/
namespace Solidity.ElabKnotLaws.RankClosed.RaisedStatementTry

open Semantics ElabV2 ElabV3 ElabAgree StatementLexLift
open ElabAgree.HoistBuiltinDecreases (OutputsWithin)
open ElabAgree.StmtDecreases (Prepared)
open ElabAgree.TryDecreases (SimpleRaw DecodeCheck TryBoundsV2 tryCallV2)
open ElabAgree.HoistCallTailDecreases (Requests powerBlock)
open ElabLoopMeasure (stmtCount)
open LoopCodings (most peak most_le peak_le)
open LoopPayment (hoistWeights)
open SlicePayment (sliced)
open RankPotential (potential)
open StatementCasesV2 (Always)
open TryPushCodings (Written)
open TryPushPaymentCharges (TryRequest)
open DispatchReserve (Scheme Part Light value roots scheme raised charge Callable)

/-! ## The value of a statement, for any list of the calls that it makes -/

/-- `DispatchReserve.value` with `ρ` for `roots`: the calls that a statement is charged for besides
its expressions. -/
def valueAt (ρ : RawStmt → List RawExpr) (S : ElabScope → Scheme) : Call → ElabScope → Nat
  | .stmt s, sc => max (peak (exprPotential (S sc).w) s) (most (S sc).root (s.flatMapDeep ρ)) +
      (S sc).unit * stmtCount s
  | i, sc => value S i sc

/-- **`value` is the instance at `roots`.** -/
theorem valueAt_roots (S : ElabScope → Scheme) : valueAt roots S = value S := by
  funext i sc; cases i <;> rfl

/-- Statements that make a call of their own: a call statement, a `try` and a send. -/
def calling : RawStmt → Bool
  | .call .. | .tryCall .. | .send .. => true
  | _ => false

/-- **What the comparisons ask of `ρ`**: only those statements are charged for a call. -/
abbrev Quiet (ρ : RawStmt → List RawExpr) : Prop := ∀ s, calling s = false → ρ s = []

theorem roots_quiet : Quiet roots := fun s h => by cases s <;> first | rfl | cases h

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {ρ : RawStmt → List RawExpr}
  {S : ElabScope → Scheme} {sc sc' : ElabScope} {n : Nat}

/-! ### The uses of `ρ` -/

/-- An expression of a statement costs no more than the statement. -/
theorem expr_le {s : RawStmt} {e : RawExpr} (he : exprPotential (S sc).w e ≤
    peak (exprPotential (S sc).w) s) : exprPotential (S sc).w e ≤ valueAt ρ S (.stmt s) sc :=
  Nat.le_trans he (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_add_right _ _))

/-- **A statement costs at least each call that `ρ` lists in it**, at any depth. -/
theorem root_le {s : RawStmt} {f : String} {as : List RawExpr} (h : .call f as ∈ s.flatMapDeep ρ) :
    (S sc).head f + exprPotentials (S sc).w as ≤ valueAt ρ S (.stmt s) sc :=
  Nat.le_trans (most_le.mp (Nat.le_refl (most (S sc).root (s.flatMapDeep ρ))) _ h)
    (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_add_right _ _))

/-- **To a statement of a block**, with the calls that `ρ` lists in it, where both scopes have the
same scheme: `DispatchReserve.nested_le` for any `ρ`. -/
theorem nested_le {s t : RawStmt} {b : List RawStmt} (hb : b ∈ s.blocks) (ht : t ∈ b)
    (same : S sc' = S sc) : valueAt ρ S (.stmt t) sc' ≤ valueAt ρ S (.stmt s) sc := by
  simp only [valueAt, same]
  refine Nat.add_le_add (Nat.max_le.mpr ⟨?_, ?_⟩)
    (Nat.mul_le_mul_left _ (Nat.le_trans (mem_le ht).1 (block_le hb).1))
  · exact Nat.le_trans (TryPushCodings.peak_child hb ht) (Nat.le_max_left _ _)
  · refine Nat.le_trans (most_le.mpr fun e he => most_le.mp (Nat.le_refl _) e ?_)
      (Nat.le_max_right _ _)
    rw [RawStmt.flatMapDeep_eq]
    exact List.mem_append_right _
      (List.mem_flatMap.mpr ⟨b, hb, List.mem_flatMap.mpr ⟨t, ht, he⟩⟩)

/-- No request of an expression is a call of its own, or a statement that `ρ` charges for one. -/
theorem request_quiet (quiet : Quiet ρ) {a : RawExpr} {i : Call} (h : Requests C R a i) :
    (∃ e, i = .hoist e) ∨ ∃ s, i = .stmt s ∧ s.flatMapDeep ρ = [] := by
  induction h with
  | call | named => exact .inl ⟨_, rfl⟩
  | operand _ _ ih => exact ih
  | generated g =>
    refine .inr ⟨_, rfl, ?_⟩
    cases g <;> (try rename_i hs) <;>
      (try simp only [powerBlock, List.mem_cons, List.not_mem_nil, or_false] at hs) <;>
      (try rcases hs with rfl | rfl | rfl | rfl) <;> (try rcases hs with rfl | rfl) <;>
      simp [RawStmt.flatMapDeep_eq, RawStmt.blocks, quiet, calling]

/-- A decode check costs nothing. -/
theorem check_zero (quiet : Quiet ρ) (L : Light (S sc)) (unary : (S sc).w.unary = 0)
    {rets : List (RawTy × String)} {t : RawStmt} (h : DecodeCheck rets t) :
    valueAt ρ S (.stmt t) sc = 0 := by
  cases h with
  | width p k =>
    unfold inTyCond
    split <;> simp [valueAt, RawStmt.flatMapDeep_eq, RawStmt.blocks, quiet, calling, peak, most,
      RawStmt.exprs, exprPotential, L.atom, L.binary, unary, stmtCount]
  | member => simp [valueAt, RawStmt.flatMapDeep_eq, RawStmt.blocks, quiet, calling, peak, most,
      RawStmt.exprs, exprPotential, L.atom, L.binary, stmtCount]

/-- A bare declaration costs nothing. -/
theorem binder_zero (quiet : Quiet ρ) (T : RawTy) (x : String) :
    valueAt ρ S (.stmt (.declMemory T x none)) sc = 0 := by
  simp [valueAt, RawStmt.flatMapDeep_eq, RawStmt.blocks, quiet, calling, peak, most, RawStmt.exprs,
    stmtCount]

/-! ## The comparisons at any scheme -/

/-- **What the comparisons ask of a scheme** at a scope: simple operators and atoms are free, neither
the passes nor the requests of an expression cost more than what they are made from, and the reader
below the top has the same charges. -/
structure Meets [FreshNames] (C : Contract) (R : RawExpr → RawExpr → Prop) (S : ElabScope → Scheme)
    (sc : ElabScope) : Prop where
  light : Light (S sc)
  unary : (S sc).w.unary = 0
  passes : ∀ {Γ s s'}, Prepared C sc Γ s s' →
    peak (exprPotential (S sc).w) s' ≤ peak (exprPotential (S sc).w) s
  request : ∀ {a i}, Requests C R a i →
    valueAt (fun _ => []) S i sc ≤ exprPotential (S sc).w a
  below : S {sc with top := false} = S sc

/-- **The condition on the self call** `this.g(args)` of a `try`, at a bound `n`: where the
guards of `TryBoundsV2.attempt` hold, `n` is at least the head of `g` plus the largest cost of the
converted arguments, which are simple values, as many as `args`. `roots` does not give it
(`landed_fails`). -/
def SelfCovered (C : Contract) (S : ElabScope → Scheme) (sc : ElabScope) (g : String)
    (args : List RawExpr) (n : Nat) : Prop :=
  sc.funs.any (·.1 == g) = true → fnExternalEntry C g = true → ∀ raw : List RawExpr,
    raw.length = args.length → (∀ a ∈ raw, SimpleRaw a) →
      (S sc).head g + exprPotentials (S sc).w raw ≤ n

section Try
variable [FreshNames] {e : RawExpr} {g : String} {args : List RawExpr}
  {rets : List (RawTy × String)} {ok err : List RawStmt} {code : Option String}
  {pnc other : List RawStmt}

omit [FreshNames] in
/-- Simple values cost nothing. -/
theorem simple_zero (L : Light (S sc)) (unary : (S sc).w.unary = 0) {raw : List RawExpr}
    (simple : ∀ a ∈ raw, SimpleRaw a) : exprPotentials (S sc).w raw = 0 :=
  Nat.le_zero.mp <| potentials_le _ raw 0 fun a ha => by
    have := simple a ha
    unfold SimpleRaw at this
    split at this <;> first | exact this.elim | simp [exprPotential, L.atom, unary]

omit [FreshNames] in
/-- Where simple values are free, the condition says that `n` is at least the head of `g`. -/
theorem selfCovered_iff (L : Light (S sc)) (unary : (S sc).w.unary = 0) :
    SelfCovered C S sc g args n ↔
      (sc.funs.any (·.1 == g) = true → fnExternalEntry C g = true → (S sc).head g ≤ n) := by
  refine ⟨fun h declared entry => ?_, fun h declared entry raw _ simple => ?_⟩
  · exact Nat.le_trans (Nat.le_add_right _ _) (h declared entry (args.map fun _ => .num 0) (by simp)
      (by simp [SimpleRaw]))
  · rw [simple_zero L unary simple]; exact h declared entry

omit [FreshNames] in
/-- **Where `ρ` lists the self call at the `try`, the value of the `try` meets the condition.** -/
theorem selfCovered_of_root (L : Light (S sc)) (unary : (S sc).w.unary = 0)
    (own : .call g args ∈ ρ (.tryCall e g args rets ok err code pnc other)) :
    SelfCovered C S sc g args
      (valueAt ρ S (.stmt (.tryCall e g args rets ok err code pnc other)) sc) :=
  (selfCovered_iff L unary).mpr fun _ _ => Nat.le_trans (Nat.le_add_right _ _)
    (root_le (as := args) (by rw [RawStmt.flatMapDeep_eq]; exact List.mem_append_left _ own))

/-- **No request of a `try` costs more than `n`**, at its own reader, if `n` is at least the value of
the statement and meets the condition on the self call. -/
theorem try_le (quiet : Quiet ρ) (M : Meets C R S sc)
    (statement : valueAt ρ S (.stmt (.tryCall e g args rets ok err code pnc other)) sc ≤ n)
    (self : SelfCovered C S sc g args n) {i : Call}
    (h : TryRequest C R e g args rets ok err code pnc other sc i sc') : valueAt ρ S i sc' ≤ n := by
  cases h with
  | operand prep ha hi =>
    have low := M.request hi
    have bare : valueAt ρ S i sc = valueAt (fun _ => []) S i sc := by
      have plain := request_quiet (ρ := fun _ => []) (fun _ _ => rfl) hi
      rcases request_quiet quiet hi with ⟨e, rfl⟩ | ⟨s, rfl, none⟩
      · rfl
      · rcases plain with ⟨_, eq⟩ | ⟨_, eq, none'⟩
        · cases eq
        · cases eq; simp only [valueAt, none, none']
    rw [bare]
    exact Nat.le_trans low (Nat.le_trans (expr_le (Nat.le_trans
      ((peak_le.mp (Nat.le_refl _)).1 _ ha) (M.passes prep))) statement)
  | attempt targets declared entry len simple => exact self declared entry _ len simple
  | check ht => rw [check_zero quiet M.light M.unary ht]; exact Nat.zero_le _
  | own ht =>
    refine Nat.le_trans ?_ statement
    rcases ht with ht | ⟨_, ht⟩ <;> exact nested_le (by simp [RawStmt.blocks]) ht rfl
  | clause ht =>
    refine Nat.le_trans ?_ statement
    rcases ht with ht | ht | ht <;> exact nested_le (by simp [RawStmt.blocks]) ht M.below
  | binder => rw [binder_zero quiet]; exact Nat.zero_le _

omit [FreshNames] in
/-- **A call that `ρ` lists in the success block or in a clause**, at any depth, costs no more than
the `try`, at every reader with the same scheme. At `roots` it is the call that a nested call
statement makes, on its source arguments. -/
theorem nested_call_le {f : String} {as : List RawExpr} {t : RawStmt}
    (ht : t ∈ ok ∨ t ∈ err ∨ t ∈ pnc ∨ t ∈ other) (h : .call f as ∈ t.flatMapDeep ρ)
    (same : S sc' = S sc) (res w targets c₀ rn sf) :
    valueAt ρ S (.callRet f as res w targets c₀ rn sf) sc' ≤
      valueAt ρ S (.stmt (.tryCall e g args rets ok err code pnc other)) sc := by
  refine Nat.le_trans (root_le (S := S) (sc := sc') h) ?_
  rcases ht with ht | ht | ht | ht <;> exact nested_le (by simp [RawStmt.blocks]) ht same

/-! ## The field at a rank of two components and a last one -/

variable {S₁ S₂ : ElabScope → Scheme} {q : Call → ElabScope → Nat} {a b c : Nat}

/-- The fields of `TryBoundsV2` are the requests of `TryRequest`. -/
theorem bounds_iff_requests {α : Type} [WellFoundedRelation α] {p : Call → ElabScope → α} {m : α} :
    TryBoundsV2 C R p e g args rets ok err code pnc other sc m ↔
      ∀ i sc', TryRequest C R e g args rets ok err code pnc other sc i sc' →
        WellFoundedRelation.rel (p i sc') m := by
  refine ⟨fun h i sc' r => ?_, fun h => ?_⟩
  · cases r with
    | operand prep ha hi => exact h.operand _ _ prep _ ha _ hi
    | attempt targets declared entry len simple => exact h.attempt declared entry _ targets len simple
    | check ht => exact h.check _ ht
    | own ht => exact h.own _ ht
    | clause ht => exact h.clause _ ht
    | binder hk => exact h.binder _ _ _ hk
  · exact ⟨fun _ _ prep _ ha _ hi => h _ _ (.operand prep ha hi), fun declared entry _ targets len
      simple => h _ _ (.attempt targets declared entry len simple), fun _ ht => h _ _ (.check ht),
      fun _ ht => h _ _ (.own ht), fun _ ht => h _ _ (.clause ht), fun _ _ _ hk => h _ _ (.binder hk)⟩

omit [FreshNames] in
/-- A drop at the nested rank. -/
private theorem drop_iff {A B : Call → ElabScope → Nat} {i : Call} :
    WellFoundedRelation.rel (pair (pair A B) q i sc) ((a, b), c) ↔
      A i sc < a ∨ A i sc = a ∧ (B i sc < b ∨ B i sc = b ∧ q i sc < c) := by
  rw [rel_iff, Falls, rel_iff, Falls]; simp only [pair, Prod.mk.injEq]
  change (A i sc < a ∨ _ ∧ B i sc < b) ∨ _ ∧ q i sc < c ↔ _
  omega

/-- **The bounds of a `try` at two components and a last one**: with the comparisons above, they say
exactly that the last component drops at each request where both others tie. -/
theorem tryBounds_iff (quiet : Quiet ρ) (M₁ : Meets C R S₁ sc) (M₂ : Meets C R S₂ sc)
    (statement₁ : valueAt ρ S₁ (.stmt (.tryCall e g args rets ok err code pnc other)) sc ≤ a)
    (statement₂ : valueAt ρ S₂ (.stmt (.tryCall e g args rets ok err code pnc other)) sc ≤ b)
    (self₁ : SelfCovered C S₁ sc g args a) (self₂ : SelfCovered C S₂ sc g args b) :
    TryBoundsV2 C R (pair (pair (valueAt ρ S₁) (valueAt ρ S₂)) q) e g args rets ok err code pnc
        other sc ((a, b), c) ↔
      ∀ i sc', TryRequest C R e g args rets ok err code pnc other sc i sc' →
        valueAt ρ S₁ i sc' = a → valueAt ρ S₂ i sc' = b → q i sc' < c := by
  rw [bounds_iff_requests]
  refine forall_congr' fun i => forall_congr' fun sc' => forall_congr' fun h => ?_
  have := try_le quiet M₁ statement₁ self₁ h
  have := try_le quiet M₂ statement₂ self₂ h
  rw [drop_iff]; omega

/-- **The field `tryCall` of `StatementFamilies`** at two components and a last one `q`. It asks
for `Meets` at both (`final_meets` gives it at the raised ones), for `outputs`, for the condition on
the self call at the value of every `try`, and that `q` drops at each request where both tie. For
`ρ = roots`, at a raised component with a positive reserve, that condition fails at some scope as soon
as `fnExternalEntry C` admits a name (`landed_fails`). -/
theorem tryCall [DecidableRel (WellFoundedRelation.rel (α := (Nat × Nat) × Nat))] (quiet : Quiet ρ)
    (M₁ : ∀ sc, Meets C R S₁ sc) (M₂ : ∀ sc, Meets C R S₂ sc)
    (self : ∀ e g args rets ok err code pnc other sc,
      let s := RawStmt.tryCall e g args rets ok err code pnc other
      SelfCovered C S₁ sc g args (valueAt ρ S₁ (.stmt s) sc) ∧
        SelfCovered C S₂ sc g args (valueAt ρ S₂ (.stmt s) sc))
    (last : ∀ e g args rets ok err code pnc other sc,
      let s := RawStmt.tryCall e g args rets ok err code pnc other
      ∀ i sc', TryRequest C R e g args rets ok err code pnc other sc i sc' →
        valueAt ρ S₁ i sc' = valueAt ρ S₁ (.stmt s) sc →
          valueAt ρ S₂ i sc' = valueAt ρ S₂ (.stmt s) sc → q i sc' < q (.stmt s) sc)
    (outputs : OutputsWithin R (knotWith
      (ElabV3.weightedRank C (pair (pair (valueAt ρ S₁) (valueAt ρ S₂)) q)) C)) :
    ∀ e g args rets ok err code pnc other, Always C (pair (pair (valueAt ρ S₁) (valueAt ρ S₂)) q)
      (.tryCall e g args rets ok err code pnc other) :=
  fun e g args rets ok err code pnc other sc st memo =>
    have ⟨self₁, self₂⟩ := self e g args rets ok err code pnc other sc
    tryCallV2 ((tryBounds_iff quiet (M₁ sc) (M₂ sc) (Nat.le_refl _) (Nat.le_refl _) self₁ self₂).mpr
      (last e g args rets ok err code pnc other sc)) outputs st memo

end Try

/-! ## The raised components -/

section Raised
variable [FreshNames] {K : String → Prop} {r : Nat} {u : ElabScope → String → Nat} {p : Part}

/-- **The raised form meets the conditions**, for every reserve `r`, where the names that the passes
write are outside `K` and free at `u`, `u` does not read `top`, and what hoisting returns costs no
more (`out`). That `r` bounds `u` is not used. -/
theorem raised_meets (written : ∀ f, Written f → ¬ K f ∧ u sc f = 0)
    (below : u {sc with top := false} = u sc)
    (out : ∀ x y, R x y →
      exprPotential (raised K r u p sc).w y ≤ exprPotential (raised K r u p sc).w x) :
    Meets C R (raised K r u p) sc := by
  have free (f) (h : Written f) : charge K r (u sc) f = 0 :=
    (if_neg (written f h).1).trans (written f h).2
  have below : raised K r u p {sc with top := false} = raised K r u p sc := by
    simp only [raised, below]
  have light : Light (raised K r u p sc) := DispatchReserve.scheme_light ..
  cases p with
  | leading =>
    have conditions := TryPushCodings.count_conditions free
    refine ⟨light, rfl, PassCodings.prepared_peak conditions, fun {a i} h => ?_, below⟩
    have low := TryPushCodings.requests_le conditions out h
    rcases request_quiet (ρ := fun _ => []) (fun _ _ => rfl) h with ⟨e, rfl⟩ | ⟨s, rfl, none⟩
    · exact low
    · simpa [valueAt, none, most, raised, scheme] using low
  | payment =>
    refine ⟨light, rfl, PassPaymentCharges.prepared_peak ⟨fun f h _ => free f h⟩,
      fun {a i} h => ?_, below⟩
    have low := stays_nat_iff.mp (LoopPaymentCharges.requests_stays (sc := sc) (sc' := sc)
      (free _ (.fixed (by decide))) out h)
    rcases request_quiet (ρ := fun _ => []) (fun _ _ => rfl) h with ⟨e, rfl⟩ | ⟨s, rfl, none⟩
    · exact low
    · simpa [valueAt, none, most, raised, scheme, SlicePayment.paymentAt, SlicePayment.stmtCost]
        using low

/-- The leading component of the raised rank. -/
noncomputable abbrev leading (K : String → Prop) : ElabScope → Scheme :=
  raised K 1 LeadingCount.lead .leading
/-- The payment component of the raised rank. -/
noncomputable abbrev payment (K : String → Prop) : ElabScope → Scheme :=
  raised K 3 (fun _ => sliced hoistWeights.call) .payment

/-- **What is assumed of the output relation**: what hoisting returns keeps the count and the
payment, at the raised charges. -/
def OutputsLow (K : String → Prop) (R : RawExpr → RawExpr → Prop) (sc : ElabScope) : Prop :=
  (∀ x y, R x y → OutputCodings.count (charge K 1 (LeadingCount.lead sc)) y ≤
    OutputCodings.count (charge K 1 (LeadingCount.lead sc)) x) ∧
  LoopPaymentCharges.OutputsKeep (charge K 3 (sliced hoistWeights.call)) R

/-- **Both components of the raised rank meet the conditions**, where no name in `K` is written by a
pass, given `OutputsLow`. -/
theorem final_meets (written : ∀ f, Written f → ¬ K f)
    (out : OutputsLow K R sc) :
    Meets C R (leading K) sc ∧ Meets C R (payment K) sc := by
  refine ⟨raised_meets (fun f h => ⟨written f h, LeadingCount.lead_other
    (PassCodings.coding_unwritten h)⟩) rfl out.1,
    raised_meets (fun f h => ⟨written f h, ?_⟩) rfl out.2⟩
  by_cases lit : f = bytesLitName
  · subst lit; exact TryPushPaymentCharges.sliced_literal
  · exact PassPaymentCharges.sliced_free.free f h lit

/-- **A request of a `try` costs at most `a` and `b` at the two raised components** of
`DispatchReserve.value`, given `OutputsLow`, if these cover the statement and the self call. The value
of the statement does not always cover the self call (`landed_fails`). -/
theorem final_le {e g args rets ok err code pnc other} {a b : Nat}
    (written : ∀ f, Written f → ¬ K f)
    (out : OutputsLow K R sc)
    (statement₁ : value (leading K) (.stmt (.tryCall e g args rets ok err code pnc other)) sc ≤ a)
    (statement₂ : value (payment K) (.stmt (.tryCall e g args rets ok err code pnc other)) sc ≤ b)
    (self₁ : SelfCovered C (leading K) sc g args a) (self₂ : SelfCovered C (payment K) sc g args b)
    {i : Call} (h : TryRequest C R e g args rets ok err code pnc other sc i sc') :
    value (leading K) i sc' ≤ a ∧ value (payment K) i sc' ≤ b := by
  obtain ⟨M₁, M₂⟩ := final_meets (C := C) written out
  simp only [← valueAt_roots] at *
  exact ⟨try_le roots_quiet M₁ statement₁ self₁ h, try_le roots_quiet M₂ statement₂ self₂ h⟩

/-- **`tryBounds_iff` at the two raised components**, for any quiet `ρ`. -/
theorem final_bounds_iff {e g args rets ok err code pnc other} {a b c : Nat}
    {q : Call → ElabScope → Nat} (quiet : Quiet ρ) (written : ∀ f, Written f → ¬ K f)
    (out : OutputsLow K R sc)
    (statement₁ : valueAt ρ (leading K) (.stmt (.tryCall e g args rets ok err code pnc other)) sc ≤ a)
    (statement₂ : valueAt ρ (payment K) (.stmt (.tryCall e g args rets ok err code pnc other)) sc ≤ b)
    (self₁ : SelfCovered C (leading K) sc g args a) (self₂ : SelfCovered C (payment K) sc g args b) :
    TryBoundsV2 C R (pair (pair (valueAt ρ (leading K)) (valueAt ρ (payment K))) q) e g args rets ok
        err code pnc other sc ((a, b), c) ↔
      ∀ i sc', TryRequest C R e g args rets ok err code pnc other sc i sc' →
        valueAt ρ (leading K) i sc' = a → valueAt ρ (payment K) i sc' = b → q i sc' < c :=
  have ⟨M₁, M₂⟩ := final_meets written out
  tryBounds_iff quiet M₁ M₂ statement₁ statement₂ self₁ self₂

/-- The working instance: `Callable` contains `#callValue` and no name that a pass writes. -/
example (out : OutputsLow Callable R sc) :
    Callable callValueName ∧ Meets C R (leading Callable) sc ∧ Meets C R (payment Callable) sc :=
  ⟨.inl rfl, final_meets DispatchReserve.callable_written out⟩

/-! ## Where the comparisons fail -/

/-- **The value of `DispatchReserve` does not meet the condition on the self call**: at
`try this.g() {} catch {}`, with a positive reserve and a `g` that passes the two guards of
`TryBoundsV2.attempt`, the call costs at least the reserve and the statement nothing. So the bounds
fail with this component first, whatever follows it. -/
theorem landed_fails {g : String} (pos : 0 < r) (declared : sc.funs.any (·.1 == g) = true)
    (entry : fnExternalEntry C g = true) (B q : Call → ElabScope → Nat) :
    let rank := pair (pair (value (raised K r u p)) B) q
    ¬ SelfCovered C (raised K r u p) sc g []
      (value (raised K r u p) (.stmt (Try.bare (.env .selfAddress) g [] [])) sc) ∧
    ¬ TryBoundsV2 C R rank (.env .selfAddress) g [] [] [] [] none [] [] sc
      (rank (.stmt (Try.bare (.env .selfAddress) g [] [])) sc) := by
  have zero : value (raised K r u p) (.stmt (Try.bare (.env .selfAddress) g [] [])) sc = 0 := by
    rw [value, Scheme.weight, RawStmt.flatMapDeep_eq]; cases p <;> rfl
  have call : r ≤ value (raised K r u p) (.callRet g [] none 256 false false false true) sc := by
    simp only [value, raised, DispatchReserve.scheme_call]; omega
  refine ⟨fun self => ?_, fun bounds => ?_⟩
  · have : value (raised K r u p) (.callRet g [] none 256 false false false true) sc ≤ _ :=
      self declared entry [] rfl nofun
    omega
  · have := drop_iff.mp (bounds.attempt declared entry [] false rfl nofun)
    omega

/-- **With the landed `potential` as the last component the field fails** at
`try this.g(1) {} catch {}` for every list `ρ` that charges this statement for its self call
only, or for nothing: the first two components of the statement are at most those of the call, and
`potential` does not drop. -/
theorem potential_fails {g : String} {S₁ S₂ : ElabScope → Scheme} (L₁ : Light (S₁ sc))
    (L₂ : Light (S₂ sc))
    (own : ∀ c ∈ ρ (Try.bare (.env .selfAddress) g [.num 1] []), c = .call g [.num 1])
    (declared : sc.funs.any (·.1 == g) = true) (entry : fnExternalEntry C g = true) :
    let rank := pair (pair (valueAt ρ S₁) (valueAt ρ S₂)) (potential C)
    ¬ TryBoundsV2 C R rank (.env .selfAddress) g [.num 1] [] [] [] none [] [] sc
      (rank (.stmt (Try.bare (.env .selfAddress) g [.num 1] [])) sc) := by
  intro rank bounds
  have low {S : ElabScope → Scheme} (L : Light (S sc)) (raw targets) :
      valueAt ρ S (.stmt (Try.bare (.env .selfAddress) g [.num 1] [])) sc ≤
        valueAt ρ S (.callRet g raw none 256 targets false false true) sc := by
    have root : most (S sc).root (ρ (Try.bare (.env .selfAddress) g [.num 1] [])) ≤ (S sc).head g :=
      most_le.mpr fun c hc => by
        rw [own c hc]; simp [Scheme.root, exprPotentials, exprPotential, L.atom]
    simp only [valueAt, value, RawStmt.flatMapDeep_eq, RawStmt.blocks, peak, LoopCodings.peaks, most,
      exprPotential, L.atom, stmtCount, ElabLoopMeasure.listCount, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]
    omega
  refine Try.attempt_fails declared entry (Try.attempt_field.mp
    fun declared entry raw targets len simple => ?_)
  have := drop_iff.mp (bounds.attempt declared entry raw targets len simple)
  have := low L₁ raw targets
  have := low L₂ raw targets
  omega

/-- Some `g` with one `uint` parameter passes the two guards of `TryBoundsV2.attempt`. -/
example : let g : String × FunDecl := ("g", { params := [("a", .prim .uint)], body := [] })
    ([g].any (·.1 == "g")) = true ∧
      fnExternalEntry { vars := [], funs := [g] } "g" = true := by decide

end Raised

/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementTry.try_le' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms try_le
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementTry.nested_call_le' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms nested_call_le
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementTry.tryCall' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms tryCall
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementTry.raised_meets' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms raised_meets
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementTry.final_le' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms final_le
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementTry.final_bounds_iff' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms final_bounds_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementTry.landed_fails' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms landed_fails
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementTry.potential_fails' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms potential_fails

end Solidity.ElabKnotLaws.RankClosed.RaisedStatementTry

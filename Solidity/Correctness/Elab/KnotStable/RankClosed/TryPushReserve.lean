import Solidity.Correctness.Elab.KnotStable.RankClosed.DispatchReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.TryPushNested

/-!
# Try and receiver push at the reserved rank

`TryPushNested.Transfers` is discharged at the two components `value DispatchReserve.leading` and
`value DispatchReserve.payment`, except for its field `last_lt` and,
for `try`, for the residual below. The comparisons are proved from the
constructor of the request (`try_le`, `push_le`); the unreserved bounds that `Transfers` offers are
not used, because they do not see the reserve of a `#callValue` nested in an operand.

* `operand`, `first`, `pushed`: a request of an expression is a hoist or a statement without a call
  statement in it (`request_rootless`), so its value is the unreserved one at the charge that already
  holds the reserve (`request_value`). At that charge the passes and the requests do not rise:
  `leading_keeps` for the path count, `payment_keeps` for the payment.
* `own`, `clause`: `DispatchReserve.nested_le`, which also covers the call statements in a block. A
  reader below the top has the same charges.
* `getter`: the head of the getter costs no more than its call does (`head_le`).
* `check`, `binder`, `late`: zero.
* `attempt`: zero, unless the function attempted is named `#callValue`.

**Residual: an attempt of `#callValue`.** `try this.#callValue(…)` requests a `.callRet` whose head
pays the reserve that the statement does not hold. The request asks that the scope declares the name
and that `fnExternalEntry C` admits it. The second holds also where `C` has no function of that name
(the first example of the last section), and nothing ties the functions of a scope to those of `C`, so
raw scopes reach the residual at such ordinary contracts too. In a scope that declares the name,
`attempt_rises` and `attempt_payment_rises` are the counterexamples, under the premises of
`Transfers`, to `leading_le` at `try this.#callValue() {}` and to `payment_le` at one scope;
`tryBounds_fails` refutes the bounds of `tryCallV2` at the former for every last component.
`attempt_scope_fails` shows that `leading_le` cannot hold at every scope of a contract where
`fnExternalEntry C callValueName`.

So `tryCallAt` is the result at each entry outside the residual (`Outside`), for instance in every
scope that does not declare `#callValue` (`outside_undeclared`). `tryCall`, the statement family at
every scope, takes the decrease at the residual entries as its hypothesis `residual`, which is not
proved here or known to hold; by `tryBounds_fails`, `tryCallV2` cannot give it in general.
`receiverPush` has no residual.

Left to `et3r-rank-closed-stmt`, besides the residual: the drop of the last component `q` on a tie
(`LastDrops`), and the output relation `R` with its bounds `codingOut`, `countOut` and `chargeOut` and
its hold at the measured knot, `outputs`. `Solidity.Goals.elabKernelTotal` stays open.
-/
namespace Solidity.ElabKnotLaws.RankClosed.TryPushReserve

open Semantics ElabV2 ElabV3 ElabAgree StatementLexLift
open ElabAgree.HoistBuiltinDecreases (OutputsWithin)
open ElabAgree.StmtDecreases (Prepared)
open ElabAgree.TryDecreases (SimpleRaw DecodeCheck TryBoundsV2)
open ElabAgree.HoistCallTailDecreases (Requests Generated powerBlock)
open ElabAgree.ReceiverPushDecreases (pushOn getterCall hoistedFirst Received)
open LoopCodings (most peak peak_le)
open LoopPayment (hoistWeights)
open LoopPaymentCharges (OutputsKeep)
open SlicePayment (paymentAt sliced)
open OutputCodings (count codings)
open ElabAgree.StmtArmConditional (StmtSelectedDecreasesAt)
open StatementCasesV2 (Always)
open TryPushPaymentCharges (PreparedKeep TryRequest PushAsked)
open TryPushNested (Transfers)
open DispatchReserve (Scheme Part held charge value roots base scheme leading payment)

/-! ## The charges that hold the reserve -/

/-- The charge of the leading count, with the reserve at `#callValue`. -/
noncomputable abbrev countCharge (sc : ElabScope) : String → Nat :=
  charge (· = callValueName) 1 (LeadingCount.lead sc)

/-- The charge of the payment, with the reserve at `#callValue`. -/
noncomputable abbrev payCharge : String → Nat :=
  charge (· = callValueName) 3 (sliced hoistWeights.call)

/-- The passes do not write `#callValue`. -/
private theorem unwritten (f : String) (h : TryPushCodings.Written f) : f ≠ callValueName :=
  fun eq => DispatchReserve.callable_written f h (.inl eq)

/-- The landed conditions on the passes hold at both charges. -/
private theorem conditions (sc : ElabScope) :
    PassPaymentCharges.FreeWrites payCharge ∧ TryPushCodings.Conditions (count (countCharge sc)) :=
  DispatchReserve.reserved_passes unwritten sc

/-- **The literal premise at the charge used.** -/
theorem literal : payCharge bytesLitName = 0 :=
  (if_neg (by decide)).trans TryPushPaymentCharges.sliced_literal

/-- **The premise `PreparedKeep` at the charge used**, at every statement. -/
theorem preparedKeep [FreshNames] (C : Contract) (sc : ElabScope) (s : RawStmt) :
    PreparedKeep payCharge C sc s := fun _ _ prep =>
  PassPaymentCharges.prepared_peak (conditions sc).1 prep

/-- What hoisting may return counts no more at the leading charge, in every scope. -/
def CountKeep (R : RawExpr → RawExpr → Prop) : Prop :=
  ∀ a b, R a b → ∀ sc, count (countCharge sc) b ≤ count (countCharge sc) a

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {r : Nat} {u : ElabScope → String → Nat}
  {p : Part} {sc : ElabScope}

/-! ## Requests of an expression -/

/-- No request of an expression is a call of its own, or a statement that has a call statement in it. -/
theorem request_rootless {a : RawExpr} {i : Call} (h : Requests C R a i) :
    (∃ e, i = .hoist e) ∨ ∃ s, i = .stmt s ∧ s.flatMapDeep roots = [] := by
  induction h with
  | call | named => exact .inl ⟨_, rfl⟩
  | operand _ _ ih => exact ih
  | generated g =>
    refine .inr ⟨_, rfl, ?_⟩
    cases g <;> (try rename_i hs) <;>
      (try simp only [powerBlock, List.mem_cons, List.not_mem_nil, or_false] at hs) <;>
      (try rcases hs with rfl | rfl | rfl | rfl) <;> (try rcases hs with rfl | rfl) <;>
      simp [RawStmt.flatMapDeep_eq, RawStmt.blocks, roots]

/-- **A request of an expression has the unreserved value at the charge that holds the reserve.** -/
theorem request_value {a : RawExpr} {i : Call} (h : Requests C R a i) :
    value (held r u p) i sc = base (fun sc => charge (· = callValueName) r (u sc)) p i sc := by
  rcases request_rootless h with ⟨e, rfl⟩ | ⟨s, rfl, none⟩
  · cases p <;> rfl
  · cases p <;> simp [value, Scheme.weight, none, most, held, scheme]

/-- What the comparisons use of a scheme at a scope: the passes, the requests of an expression and
the values that hoisting returns do not raise the charge of an expression, and the reader below the
top, that of a catch clause, has the same charges. -/
structure Keeps [FreshNames] (C : Contract) (R : RawExpr → RawExpr → Prop) (S : ElabScope → Scheme)
    (sc : ElabScope) : Prop where
  passes : ∀ {Γ s s'}, Prepared C sc Γ s s' →
    peak (exprPotential (S sc).w) s' ≤ peak (exprPotential (S sc).w) s
  request : ∀ {a i}, Requests C R a i → value S i sc ≤ exprPotential (S sc).w a
  output : ∀ {a b}, R a b → exprPotential (S sc).w b ≤ exprPotential (S sc).w a
  below : S {sc with top := false} = S sc

/-- **The path count with the reserve.** -/
theorem leading_keeps [FreshNames] (out : CountKeep R) (sc : ElabScope) : Keeps C R leading sc where
  passes prep := PassCodings.prepared_peak (conditions sc).2 prep
  request h := by
    rw [request_value h, base, DispatchReserve.value_count]
    exact TryPushCodings.requests_le (conditions sc).2 (fun a b h => out a b h sc) h
  output h := out _ _ h sc
  below := rfl

/-- **The payment with the reserve.** -/
theorem payment_keeps [FreshNames] (out : OutputsKeep payCharge R) (sc : ElabScope) :
    Keeps C R payment sc where
  passes prep := preparedKeep C sc _ _ _ prep
  request h := by
    rw [request_value h, base, DispatchReserve.value_payment]
    exact stays_nat_iff.mp (LoopPaymentCharges.requests_stays (sc := sc) literal out h)
  output h := out _ _ h
  below := rfl

/-! ## The comparisons -/

/-- A call costs at least its head. -/
private theorem head_le (f : String) : (held r u p sc).head f ≤ (held r u p sc).w.call f := by
  by_cases h : f = callValueName
  · subst h; exact Nat.le_of_eq DispatchReserve.held_enter.symm
  · simp only [held, DispatchReserve.scheme_call, if_neg h, Nat.zero_le]

/-- A prepared expression of a statement costs no more than the statement. -/
private theorem prepared_le [FreshNames] {S : ElabScope → Scheme} (keep : Keeps C R S sc) {Γ s s'}
    (prep : Prepared C sc Γ s s') {e : RawExpr} (he : e ∈ s'.exprs) :
    exprPotential (S sc).w e ≤ value S (.stmt s) sc :=
  Nat.le_trans ((peak_le.mp (keep.passes prep)).1 e he)
    (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_add_right _ _))

/-- The attempted call costs its head: its arguments are names and literals. -/
theorem attempt_value {raw : List RawExpr} (simple : ∀ a ∈ raw, SimpleRaw a) (g : String)
    (targets : Bool) : value (held r u p) (.callRet g raw none 256 targets false false true) sc =
      if g = callValueName then max (u sc g) r else 0 := by
  have free : exprPotentials (held r u p sc).w raw = 0 :=
    Nat.le_zero.mp <| potentials_le _ raw 0 fun a ha => by
      have := simple a ha
      unfold SimpleRaw at this
      split at this <;> first | exact this.elim | (cases p <;> exact Nat.le_refl 0)
  rw [value, free, held, (DispatchReserve.scheme_call g).2, Nat.add_zero]

/-- A decode check costs nothing. -/
theorem check_value {rets : List (RawTy × String)} {t : RawStmt} (h : DecodeCheck rets t) :
    value (held r u p) (.stmt t) sc = 0 := by
  cases h with
  | width q n =>
    unfold inTyCond
    split <;> (rw [value, Scheme.weight, RawStmt.flatMapDeep_eq]; cases p <;> rfl)
  | member => rw [value, Scheme.weight, RawStmt.flatMapDeep_eq]; cases p <;> rfl

/-- A declaration that is bare or copies a name costs nothing. -/
theorem copy_value (T : RawTy) (y : String) {e : Option RawExpr}
    (h : e = none ∨ ∃ x, e = some (.name x)) :
    value (held r u p) (.stmt (.declMemory T y e)) sc = 0 := by
  rcases h with rfl | ⟨x, rfl⟩ <;>
    (rw [value, Scheme.weight, RawStmt.flatMapDeep_eq]; cases p <;> rfl)

/-- The attempt of `g` is not one of a declared `#callValue`: all that the `try` comparisons exclude. -/
def Outside (C : Contract) (sc : ElabScope) (g : String) : Prop :=
  sc.funs.any (·.1 == g) = true → fnExternalEntry C g = true → g ≠ callValueName

/-- A scope that does not declare `#callValue` is outside the residual, at every `g`. -/
theorem outside_undeclared (free : sc.funs.any (·.1 == callValueName) = false) (g : String) :
    Outside C sc g := fun declared _ eq => by rw [eq, free] at declared; cases declared

/-- **No request of a `try` costs more than the statement**, at a reserved scheme that keeps the
passes, requests and outputs. The premise `name` excludes the residual attempt. -/
theorem try_le [FreshNames] (keep : Keeps C R (held r u p) sc) {e g args rets ok err code pnc other}
    (name : Outside C sc g) {i sc'}
    (h : TryRequest C R e g args rets ok err code pnc other sc i sc') :
    value (held r u p) i sc' ≤
      value (held r u p) (.stmt (.tryCall e g args rets ok err code pnc other)) sc := by
  cases h with
  | operand prep ha hi => exact Nat.le_trans (keep.request hi) (prepared_le keep prep ha)
  | attempt targets declared entry _ simple =>
    rw [attempt_value simple, if_neg (name declared entry)]; exact Nat.zero_le _
  | check ht => rw [check_value ht]; exact Nat.zero_le _
  | own ht =>
    rcases ht with ht | ⟨_, ht⟩ <;>
      exact DispatchReserve.nested_le (by simp [RawStmt.blocks]) ht rfl
  | clause ht =>
    rcases ht with ht | ht | ht <;>
      exact DispatchReserve.nested_le (by simp [RawStmt.blocks]) ht keep.below
  | binder => rw [copy_value _ _ (.inl rfl)]; exact Nat.zero_le _

/-- What is hoisted before the final arm is part of the prepared push. -/
private theorem first_le (w : ExprWeights) {r b e : RawExpr} (he : e ∈ hoistedFirst b r) :
    exprPotential w e ≤ max (exprPotential w r) (exprPotential w b) := by
  unfold hoistedFirst at he
  split at he
  · exact Nat.le_trans (part_potential_le w (.call _ _) e he) (Nat.le_max_left _ _)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact Nat.le_max_left _ _
    · exact Nat.le_max_right _ _

/-- The getter costs no more than the receiver that the passes leave, head included. -/
theorem getter_le [FreshNames] (keep : Keeps C R (held r u p) sc) {e b b' : RawExpr} {f : String}
    {as : List RawExpr} (h : Received R b e f as b') :
    value (held r u p) (getterCall f as) sc ≤ exprPotential (held r u p sc).w e := by
  have enter (as : List RawExpr) : value (held r u p) (getterCall f as) sc ≤
      exprPotential (held r u p sc).w (.call f as) := Nat.add_le_add_right (head_le f) _
  cases h with
  | value _ to _ => exact Nat.le_trans (enter as) (keep.output to)
  | @getter _ as₀ _ _ prep =>
    refine Nat.le_trans (enter as) (Nat.add_le_add_left ?_ _)
    refine potentials_le _ as _ fun x hx => ?_
    rcases prep x hx with hx | ⟨y, hy, ⟨_, rfl⟩ | out⟩
    · exact argument_le _ hx
    · cases p <;> exact Nat.zero_le _
    · exact Nat.le_trans (keep.output out) (argument_le _ hy)

/-- **No request of a receiver push costs more than the statement**, at a reserved scheme that keeps
the passes, requests and outputs. -/
theorem push_le [FreshNames] (keep : Keeps C R (held r u p) sc) {f : String} {args : List RawExpr}
    {a : RawExpr} {i : Call} (h : PushAsked C R f args a sc i) :
    value (held r u p) i sc ≤ value (held r u p) (.stmt (pushOn (.call f args) a)) sc := by
  cases h with
  | late => rw [copy_value _ _ (.inr ⟨_, rfl⟩)]; exact Nat.zero_le _
  | @request Γ e b _ prep q =>
    have he := Nat.le_trans (part_potential_le (held r u p sc).w (.field e "push") e (.head _))
      (prepared_le keep prep (.head _))
    have hb := prepared_le keep prep (e := b) (.tail _ (.head _))
    cases q with
    | first hx hi =>
      exact Nat.le_trans (keep.request hi) (Nat.le_trans (first_le _ hx) (Nat.max_le.mpr ⟨he, hb⟩))
    | getter got => exact Nat.le_trans (getter_le keep got) he
    | pushed got hi =>
      refine Nat.le_trans (keep.request hi) (Nat.le_trans ?_ hb)
      cases got with
      | getter => exact Nat.le_refl _
      | value _ _ low => exact keep.output low

/-! ## The transfers -/
section Transfers

/-- **The rank input that is left**: the field `last_lt` of `Transfers` at the reserved components. The
last component drops at each request where both of them tie. -/
abbrev LastDrops (q : Call → ElabScope → Nat) (s : RawStmt) (sc : ElabScope)
    (Asked : Call → ElabScope → Prop) : Prop :=
  ∀ i sc', Asked i sc' → value leading i sc' = value leading (.stmt s) sc →
    value payment i sc' = value payment (.stmt s) sc → q i sc' < q (.stmt s) sc

variable [FreshNames] {q : Call → ElabScope → Nat}

/-- **Every field of `Transfers` at a `try`** outside the residual but `last_lt`, at any charge `v` of
the premise. -/
theorem tryTransfers {v : String → Nat} (countOut : CountKeep R) (chargeOut : OutputsKeep payCharge R)
    {e g args rets ok err code pnc other}
    (name : Outside C sc g) :
    let s := RawStmt.tryCall e g args rets ok err code pnc other
    let Asked := TryRequest C R e g args rets ok err code pnc other sc
    LastDrops q s sc Asked → Transfers v (value leading) (value payment) q s sc Asked :=
  fun last_lt =>
    { leading_le := fun _ _ h _ => try_le (leading_keeps countOut sc) name h
      payment_le := fun _ _ h _ _ => try_le (payment_keeps chargeOut sc) name h
      last_lt }

/-- **Every field of `Transfers` at a receiver push** but `last_lt`, at any charge `v` of the
premise. -/
theorem pushTransfers {v : String → Nat} (countOut : CountKeep R)
    (chargeOut : OutputsKeep payCharge R) {f : String} {args : List RawExpr} {a : RawExpr} :
    let s := pushOn (.call f args) a
    let Asked := fun i sc' => sc' = sc ∧ PushAsked C R f args a sc i
    LastDrops q s sc Asked → Transfers v (value leading) (value payment) q s sc Asked :=
  fun last_lt =>
    { leading_le := fun _ _ h _ => h.1 ▸ push_le (leading_keeps countOut sc) h.2
      payment_le := fun _ _ h _ _ => h.1 ▸ push_le (payment_keeps chargeOut sc) h.2
      last_lt }

/-! ## The statement families -/

variable [DecidableRel (WellFoundedRelation.rel (α := (Nat × Nat) × Nat))]

/-- **The decrease at a `try` outside the residual, at the reserved rank**: its only comparison of
ranks left is `last_lt`. -/
theorem tryCallAt (codingOut : ∀ a b, R a b → OutputCodings.CodingsWithin a b)
    (countOut : CountKeep R) (chargeOut : OutputsKeep payCharge R)
    (outputs : OutputsWithin R
      (knotWith (ElabV3.weightedRank C (pair (pair (value leading) (value payment)) q)) C))
    {e g args rets ok err code pnc other} (name : Outside C sc g)
    (last_lt : LastDrops q (.tryCall e g args rets ok err code pnc other) sc
      (TryRequest C R e g args rets ok err code pnc other sc)) (st memo) :
    StmtSelectedDecreasesAt C (pair (pair (value leading) (value payment)) q)
      (.tryCall e g args rets ok err code pnc other) sc st memo :=
  TryDecreases.tryCallV2 (TryPushNested.tryBounds (fun a b h => codingOut a b h sc) literal chargeOut
    (preparedKeep C _ _) (tryTransfers countOut chargeOut name last_lt)) outputs st memo

/-- **The `tryCall` family at the reserved rank**, given the decrease at the residual entries: outside
them its only comparison of ranks left is `last_lt`. -/
theorem tryCall (codingOut : ∀ a b, R a b → OutputCodings.CodingsWithin a b)
    (countOut : CountKeep R) (chargeOut : OutputsKeep payCharge R)
    (last_lt : ∀ e g args rets ok err code pnc other sc, Outside C sc g →
      LastDrops q (.tryCall e g args rets ok err code pnc other) sc
        (TryRequest C R e g args rets ok err code pnc other sc))
    (outputs : OutputsWithin R
      (knotWith (ElabV3.weightedRank C (pair (pair (value leading) (value payment)) q)) C))
    (residual : ∀ e args rets ok err code pnc other, ∀ sc : ElabScope,
      sc.funs.any (·.1 == callValueName) = true → fnExternalEntry C callValueName = true →
      ∀ st memo, StmtSelectedDecreasesAt C (pair (pair (value leading) (value payment)) q)
        (.tryCall e callValueName args rets ok err code pnc other) sc st memo) :
    ∀ e g args rets ok err code pnc other, Always C (pair (pair (value leading) (value payment)) q)
      (.tryCall e g args rets ok err code pnc other) := by
  intro e g args rets ok err code pnc other sc st memo
  by_cases name : Outside C sc g
  · exact tryCallAt codingOut countOut chargeOut outputs name
      (last_lt e g args rets ok err code pnc other sc name) st memo
  · simp only [Outside, Classical.not_imp, Decidable.not_not] at name
    obtain ⟨declared, entry, rfl⟩ := name
    exact residual e args rets ok err code pnc other sc declared entry st memo

/-- **The `receiverPush` family at the reserved rank**: its only comparison of ranks left is
`last_lt`. -/
theorem receiverPush (codingOut : ∀ a b, R a b → OutputCodings.CodingsWithin a b)
    (countOut : CountKeep R) (chargeOut : OutputsKeep payCharge R)
    (last_lt : ∀ f args a sc, LastDrops q (pushOn (.call f args) a) sc
      fun i sc' => sc' = sc ∧ PushAsked C R f args a sc i)
    (outputs : OutputsWithin R
      (knotWith (ElabV3.weightedRank C (pair (pair (value leading) (value payment)) q)) C)) :
    ∀ f args a, Always C (pair (pair (value leading) (value payment)) q)
      (.call (.field (.call f args) "push") [a]) :=
  TryPushNested.receiverPush codingOut literal chargeOut (fun _ _ _ _ => preparedKeep C _ _)
    (fun f args a sc => pushTransfers countOut chargeOut (last_lt f args a sc)) outputs

end Transfers

/-! ## The residual: an attempt of a function named `#callValue` -/
section Residual
variable [FreshNames]

/-- `try this.#callValue(args) {}`. -/
abbrev attempting (args : List RawExpr) : RawStmt :=
  .tryCall (.name "this") callValueName args [] [] [] none [] []

/-- Its attempted call, on the values `raw`. -/
abbrev attempted (raw : List RawExpr) : Call := .callRet callValueName raw none 256 false false false true

/-- **`leading_le` fails at that attempt**: the request and both unreserved bounds of `Transfers`
hold, at every charge `v`, and the reserved leading component is one at the request and zero at the
statement. -/
theorem attempt_rises (declared : sc.funs.any (·.1 == callValueName) = true)
    (entry : fnExternalEntry C callValueName = true) (v : String → Nat) :
    TryRequest C R (.name "this") callValueName [] [] [] [] none [] [] sc (attempted []) sc ∧
    TryPushCodings.asked (codings sc) (attempted []) ≤ peak (codings sc) (attempting []) ∧
    paymentAt v (attempted []) sc ≤ paymentAt v (.stmt (attempting [])) sc ∧
    value leading (attempted []) sc = 1 ∧ value leading (.stmt (attempting [])) sc = 0 := by
  refine ⟨.attempt false declared entry rfl nofun, Nat.zero_le _, Nat.zero_le _, ?_, ?_⟩
  · rw [attempt_value (raw := []) nofun, if_pos rfl, LeadingCount.lead_other (by decide)]; rfl
  · rw [value, Scheme.weight, RawStmt.flatMapDeep_eq]; rfl

/-- **`payment_le` fails at that attempt on a tie of the leading component**: with one argument
`abi.encode()`, which the scope does not declare, the leading components are both one, and the
payment is three at the request and zero at the statement. -/
theorem attempt_payment_rises (entry : fnExternalEntry C callValueName = true) (v : String → Nat) :
    let sc := LeadingCount.declares callValueName
    let args := [RawExpr.call "abi.encode" []]
    let raw := [RawExpr.bool true]
    TryRequest C R (.name "this") callValueName args [] [] [] none [] [] sc (attempted raw) sc ∧
    value leading (attempted raw) sc = value leading (.stmt (attempting args)) sc ∧
    paymentAt v (attempted raw) sc ≤ paymentAt v (.stmt (attempting args)) sc ∧
    value payment (attempted raw) sc = 3 ∧ value payment (.stmt (attempting args)) sc = 0 := by
  intro sc args raw
  have simple : ∀ a ∈ raw, SimpleRaw a := fun a ha => by cases List.mem_singleton.mp ha; trivial
  have other : ("abi.encode" = callValueName) = False := by decide
  refine ⟨.attempt false (by decide) entry rfl simple, ?_, Nat.zero_le _, ?_, ?_⟩
  · rw [attempt_value simple, if_pos rfl, LeadingCount.lead_other (by decide)]
    have one : LeadingCount.lead sc "abi.encode" = 1 := by decide
    simp [value, Scheme.weight, RawStmt.flatMapDeep_eq, RawStmt.blocks, roots, peak, LoopCodings.peaks,
      most, args, held, scheme, exprPotential, exprPotentials, OutputCodings.callWeights, charge,
      other, one]
  · rw [attempt_value simple, if_pos rfl]; decide
  · simp [value, Scheme.weight, RawStmt.flatMapDeep_eq, RawStmt.blocks, roots, peak, LoopCodings.peaks,
      most, args, held, scheme, exprPotential, exprPotentials, SlicePayment.withCalls,
      hoistWeights, sliced, charge, other, ElabLoopMeasure.stmtCount, ElabLoopMeasure.listCount]

/-- **The bounds that `tryCallV2` asks for fail there**, for every last component. -/
theorem tryBounds_fails (declared : sc.funs.any (·.1 == callValueName) = true)
    (entry : fnExternalEntry C callValueName = true) (q : Call → ElabScope → Nat) :
    let rank := pair (pair (value leading) (value payment)) q
    ¬ TryBoundsV2 C R rank (.name "this") callValueName [] [] [] [] none [] [] sc
      (rank (.stmt (attempting [])) sc) := fun bounds => by
  obtain ⟨_, _, _, one, zero⟩ := attempt_rises (R := R) declared entry payCharge
  rcases rel_iff.mp (bounds.attempt declared entry [] false rfl nofun) with h | ⟨h, _⟩
  · rcases rel_iff.mp h with h | ⟨h, _⟩
    · have : value leading (attempted []) sc < value leading (.stmt (attempting [])) sc := h
      omega
    · have : value leading (attempted []) sc = value leading (.stmt (attempting [])) sc := h
      omega
  · have : value leading (attempted []) sc = value leading (.stmt (attempting [])) sc :=
      congrArg Prod.fst h
    omega

/-- **The leading comparison at every `try` and every scope fails** wherever `fnExternalEntry C` admits
`#callValue`. -/
theorem attempt_scope_fails (entry : fnExternalEntry C callValueName = true) : ¬
    (∀ e g args rets ok err code pnc other sc i sc',
      TryRequest C R e g args rets ok err code pnc other sc i sc' →
        value leading i sc' ≤ value leading (.stmt (.tryCall e g args rets ok err code pnc other)) sc) := by
  intro all
  obtain ⟨asked, _, _, one, zero⟩ := attempt_rises (R := R)
    (sc := LeadingCount.declares callValueName) (by decide) entry payCharge
  have := all _ _ _ _ _ _ _ _ _ _ _ _ asked
  rw [one, zero] at this
  exact absurd this (by decide)

/-- A contract without any function admits `#callValue` as an external entry. -/
example : fnExternalEntry { vars := [], funs := [] } callValueName = true := by decide

/-- So does one that has a function of that name. -/
example : fnExternalEntry { vars := [], funs := [(callValueName, { params := [], body := [] })] }
    callValueName = true := by decide

end Residual

/-- info: 'Solidity.ElabKnotLaws.RankClosed.TryPushReserve.tryCallAt' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms tryCallAt
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TryPushReserve.tryCall' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms tryCall
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TryPushReserve.receiverPush' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms receiverPush
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TryPushReserve.tryTransfers' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms tryTransfers
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TryPushReserve.pushTransfers' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pushTransfers
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TryPushReserve.attempt_rises' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms attempt_rises
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TryPushReserve.attempt_payment_rises' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms attempt_payment_rises
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TryPushReserve.tryBounds_fails' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms tryBounds_fails
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TryPushReserve.attempt_scope_fails' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms attempt_scope_fails

end Solidity.ElabKnotLaws.RankClosed.TryPushReserve

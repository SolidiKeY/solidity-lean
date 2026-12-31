import Solidity.Correctness.Elab.KnotStable.RankClosed.DispatchReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementNamedCallGeneralOrder
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementComputedCallGeneralOrder
import Solidity.Correctness.Elab.KnotStable.RankClosed.TryPushReserve

/-!
# Call statements at the raised rank

The rank is `first`, then `second`, then a last component `q`: the leading count with a reserve of one
and the payment with a reserve of three, both `DispatchReserve.raised`. `callName`, `callMember` and
`callValue` give the fields of `StatementCasesV2.StatementFamilies` of these names, at one scope and
state. **They are conditional**: on `Premises`, on `WithinV2` for the output relation, and on
`NamedLast` or `ComputedLast`, which `q` has to meet. `raised_named` and `raised_computed` say that the
comparisons of `StatementNamedCallGeneralOrder` and `StatementComputedCallGeneralOrder` are equivalent
to these, under `Premises`, and for the latter `WithinV2` and a callee that is no name and no member
`push`, `pop` or `transfer`. `member_last` proves `ComputedLast` for the
built-in members, at `Callable` and `LeadingCount.lead`; no `q` is shown to meet the two for the other
callees, and **`Solidity.Goals.elabKernelTotal` is not proved here**.

| step of the statement | first two components | lemma |
|---|---|---|
| a built-in read as `.eval [f(as)]`, or hoisted whole by the later dispatch | do not rise; tie only at a `Held` name | `named_iff`, `builtin_tie`; on the same arguments `DispatchReserve.statement_hoist` with `raised_enter` |
| an argument, the captured callee, a modular operation, a late copy | the first drops | `named_iff`, `computed_iff` |
| the `.callRet` of a name, the constructor included | do not rise | `named_iff`, on `Meets.hoisted` |
| a member `n.m` that is a built-in | do not rise; tie only at a `Held` name | `member_stays`, `member_tie`, `member_last` |
| any other callee but a member `push`, `pop` or `transfer`, read as `#callValue`, and its `.callRet` | do not rise | `computed_stays`, `computed_iff` |
| the dispatch behind a `.callRet`, through a name of function type or a computed callee | at most the statement, for charges within the reserve; for a name on the prepared arguments, for a computed callee on the source ones | `statement_dispatch`, `statement_callValue` |

The guards and refusals are those of the imported modules, which add no comparison at a refusal. The
bound of a `.callRet` starts from the statement and not from the hoist of `f(as)`, so nothing is
assumed about names outside `K`.

`K` and `u` are parameters. `Premises` asks that both avoid the names that the passes write, and that
outputs keep the two components; `callable_premises` leaves only the latter at `Callable` and
`LeadingCount.lead`.

`named_iff` holds for any two components with `Reads` and `Meets`, the first with positive heads, and
does not look at the roots of a statement; `computed_iff` also asks for `Covers`. For other roots or
another `value` it is enough to prove `Reads` and `Covers`. `leading_meets`, `payment_meets` and
`covers_value` do it here; `statement_dispatch` and `statement_callValue` do use `value`.
-/
namespace Solidity.ElabKnotLaws.RankClosed.RaisedStatementCalls
open Semantics ElabV2 ElabV3 ElabAgree ElabAgree.StmtDecreases
open ElabAgree.HoistCallTailDecreases (Requests)
open DispatchReserve
open LoopPreparationPeak (Keeps)
open LoopCodings (most)
open StatementLexLift (pair)
open SlicePayment (sliced)
open LoopPayment (hoistWeights)
open StatementNamedCallGeneralOrder (NamedPrepared DiscardPrepared PreparesArgs undeclared wholeBuiltin
  fnArgs)
open StatementComputedCallGeneralOrder (PreparedCall)
open Correctness.Lowering.Total.FunctionTypeParserLaws (startsWith_lit)

variable {S : ElabScope → Scheme} {sc : ElabScope} {f : String} {as args : List RawExpr}
  {e : RawExpr} {C : Contract} {R : RawExpr → RawExpr → Prop} {i : Call}

/-! ## The uses of `roots` -/
section Roots

/-- **The value of a request of an expression does not depend on the heads**, as it is a hoist or a
statement with no call statement in it (`TryPushReserve.request_rootless`): it is that of the component
with free heads. -/
theorem requested_value {u : String → Nat} {p : Part} {K : String → Prop} {r : Nat}
    {v : ElabScope → String → Nat} (same : charge K r (v sc) = u) (h : Requests C R e i) :
    value (raised K r v p) i sc = value (fun _ => scheme u (fun _ => 0) p) i sc := by
  subst same
  rcases TryPushReserve.request_rootless h with ⟨_, rfl⟩ | ⟨s, rfl, rootless⟩
  · cases p <;> rfl
  · simp only [value, raised, Scheme.weight, rootless, most]
    cases p <;> rfl

/-- The late copy of a reference argument is free. -/
theorem copy_free (L : Light (S sc)) (T : RawTy) (x y : String) :
    value S (.stmt (.declMemory T y (some (.name x)))) sc = 0 := by
  refine Nat.le_zero.mp (Nat.le_trans (capture_le L (args := [.name x])
    ⟨.name x, T, y, .inl (.head _), .inr (.inl rfl)⟩) ?_)
  simp [exprPotentials, exprPotential, L.atom]
end Roots

/-! ## What the comparisons ask of a component -/
section Component

/-- **What is read off a component `V`** with the charges `S`, at the scope `sc`: what a `.callRet`
costs, what a named call statement covers, that a late copy is free, and that a request costs no more
than what is hoisted. `named_iff` knows a component by these fields and `Meets` alone; `reads_value`
proves them for `value` from the last. -/
structure Reads (C : Contract) (R : RawExpr → RawExpr → Prop) (S : Scheme)
    (V : Call → ElabScope → Nat) (sc : ElabScope) : Prop where
  callRet : ∀ f as res w t c rn sf,
    V (.callRet f as res w t c rn sf) sc = S.head f + exprPotentials S.w as
  named : ∀ f as, S.head f + exprPotentials S.w as ≤ V (.stmt (.call (.name f) as)) sc
  copy : ∀ T x y, V (.stmt (.declMemory T y (some (.name x)))) sc = 0
  request : ∀ e i, Requests C R e i → V i sc ≤ exprPotential S.w e

/-- **The premises on a scheme**, at the scope `sc`: light atoms, a call that costs at most its head,
and passes and outputs that keep the charge of an expression. -/
structure Meets [FreshNames] (C : Contract) (R : RawExpr → RawExpr → Prop) (S : Scheme)
    (sc : ElabScope) : Prop where
  light : Light S
  enter : ∀ f, S.w.call f ≤ S.head f
  order : Keeps (exprPotential S.w) (RawExpr.orderNamed sc.funs)
  fn : ∀ Γ, Keeps (exprPotential S.w) (fnPure C Γ)
  bytes : ∀ Γ, Keeps (exprPotential S.w) (bytesPure C Γ)
  narrow : ∀ Γ, Keeps (exprPotential S.w) (narrowPure C sc.unchecked Γ)
  modular : ∀ op a b k, exprPotential S.w (.modular op a b k) ≤ exprPotentials S.w [a, b, k]
  output : ∀ a a', R a a' → exprPotential S.w a' ≤ exprPotential S.w a

/-- **`value` is read so**, where its requests cost no more than what is hoisted. -/
theorem reads_value (L : Light (S sc))
    (request : ∀ e i, Requests C R e i → value S i sc ≤ exprPotential (S sc).w e) :
    Reads C R (S sc) (value S) sc :=
  have named f as := statement_callRet (S := S) (sc := sc) (f := f) (as := as) (res := none) (w := 256)
    (t := false) (c₀ := false) (rn := false) (sf := false)
  { callRet := fun _ _ _ _ _ _ _ _ => rfl
    named
    copy := copy_free L
    request }

variable {K : String → Prop} {r : Nat}

/-- **The leading component of the rank meets the premises** where the charges `u` are free at the
names that the passes write, `K` holds none of these, and outputs keep the count. -/
theorem leading_meets [FreshNames] {u : ElabScope → String → Nat}
    (out : ∀ f, TryPushCodings.Written f → ¬ K f) (free : ∀ f, TryPushCodings.Written f → u sc f = 0)
    (keep : ∀ a a', R a a' → OutputCodings.count (charge K r (u sc)) a' ≤
      OutputCodings.count (charge K r (u sc)) a) :
    Meets C R (raised K r u .leading sc) sc ∧
      Reads C R (raised K r u .leading sc) (value (raised K r u .leading)) sc :=
  have cond : TryPushCodings.Conditions (OutputCodings.count (charge K r (u sc))) :=
    TryPushCodings.count_conditions fun f h => (if_neg (out f h)).trans (free f h)
  ⟨{ light := scheme_light ..
     enter := fun f => (raised_enter f).1
     order := fun a b h => TryPushCodings.orderNamed_le cond _ a b h
     fn := fun _ a b h => TryPushCodings.fnPure_le cond a b h
     bytes := fun _ a b h => TryPushCodings.bytesPure_le cond a b h
     narrow := fun _ a b h => TryPushCodings.narrowPure_le cond a b h
     modular := fun op a b k => by
      simp [raised, scheme, OutputCodings.callWeights, exprPotential, exprPotentials]
     output := keep },
   reads_value (S := raised K r u .leading) (scheme_light ..) fun e i h => by
    refine Nat.le_trans (Nat.le_of_eq ((requested_value rfl h).trans ?_)) (TryPushCodings.requests_le cond keep h)
    exact value_count (fun _ => charge K r (u sc)) i sc⟩

/-- **The payment component of the rank meets the premises** where `K` holds no name that the passes
write, the charges are free at these names, and outputs keep the payment. -/
theorem payment_meets [FreshNames] {u : String → Nat} (out : ∀ f, TryPushCodings.Written f → ¬ K f)
    (free : ∀ f, TryPushCodings.Written f → u f = 0)
    (keep : LoopPaymentCharges.OutputsKeep (charge K r u) R) :
    Meets C R (raised K r (fun _ => u) .payment sc) sc ∧
      Reads C R (raised K r (fun _ => u) .payment sc) (value (raised K r (fun _ => u) .payment)) sc :=
  open PassPaymentCharges LoopPreparationPeak in
  have zero f (h : TryPushCodings.Written f) : charge K r u f = 0 := (if_neg (out f h)).trans (free f h)
  have writes : FreeWrites (charge K r u) := ⟨fun f h _ => zero f h⟩
  ⟨{ light := scheme_light ..
     enter := fun f => (raised_enter f).1
     order := orderNamed_keep constructors orderTerms _
     fn := fun _ => fnPure_keep constructors (byteCasts writes) (functionTerms writes)
     bytes := fun _ => bytesPure_keep constructors (byteCasts writes) (byteTerms writes)
     narrow := fun _ => narrowPure_keep writes _
     modular := fun op a b k => by
      simp [raised, scheme, SlicePayment.withCalls, LoopPayment.hoistWeights, exprPotential, exprPotentials]
     output := keep },
   reads_value (S := raised K r (fun _ => u) .payment) (scheme_light ..) fun e i h => by
    refine Nat.le_trans (Nat.le_of_eq ((requested_value rfl h).trans ?_)) (StatementLexLift.stays_nat_iff.mp
      (LoopPaymentCharges.requests_stays (sc := sc) (sc' := sc) (zero _ (.fixed (by decide))) keep h))
    exact congrFun (congrFun (value_payment (charge K r u)) i) sc⟩

variable [FreshNames] {S : Scheme} {w : ExprWeights} {Γ : ECtx}

/-- The function-value pass keeps the name of a call. -/
theorem fnPure_head {f : String} {as : List RawExpr} {e : RawExpr}
    (run : fnPure C Γ (.call f as) = .ok e) : ∃ xs, e = .call f xs := by
  cases as with
  | nil => rw [fnPure_call_nil] at run; cases run; exact ⟨_, rfl⟩
  | cons h as =>
    by_cases h₁ : (f == "abi.encodeCall") = true
    · rw [fnPure_encodeCall C Γ f h as h₁] at run; dsimp only at run
      repeat' first
        | (cases run; done)
        | (cases run; exact ⟨_, rfl⟩)
        | split at run
        | obtain ⟨_, _, run⟩ := bind_ok run
    · by_cases h₂ : (encodeBuiltin f && (lookupBy f C.funs).isNone) = true
      · rw [fnPure_encodeBuiltin C Γ f h as h₁ h₂] at run
        obtain ⟨_, _, run⟩ := bind_ok run
        cases run; exact ⟨_, rfl⟩
      · by_cases h₃ : (f == callValueName) = true
        · rw [fnPure_callValue C Γ f h as h₁ h₂ h₃] at run; dsimp only at run
          repeat' first
            | (cases run; exact ⟨_, rfl⟩)
            | split at run
            | obtain ⟨_, _, run⟩ := bind_ok run
        · rw [fnPure_call_cons C Γ f h as h₁ h₂ h₃] at run
          obtain ⟨_, _, run⟩ := bind_ok run
          obtain ⟨_, _, run⟩ := bind_ok run
          cases run; exact ⟨_, rfl⟩

variable (M : Meets C R S sc)
include M

private theorem fn_args {ordered typed : List RawExpr} (run : fnArgs C Γ f ordered = .ok typed) :
    exprPotentials S.w typed ≤ exprPotentials S.w ordered := by
  unfold fnArgs at run
  split at run
  · obtain ⟨v, hv, run⟩ := bind_ok run
    obtain ⟨xs, rfl⟩ := fnPure_head hv
    cases run
    have := M.fn Γ _ _ hv
    simp only [exprPotential] at this; omega
  · exact mapM_potentials _ _ (M.fn Γ) _ _ run

/-- **The prepared arguments of a named call** cost no more than the source ones. -/
theorem Meets.named {actuals : List RawExpr} (prep : NamedPrepared C sc Γ f args actuals) :
    exprPotentials S.w actuals ≤ exprPotentials S.w args := by
  obtain ⟨_, _, _, _, h₁, h₂, h₃, h₄⟩ := prep
  exact Nat.le_trans (mapM_potentials _ _ (M.narrow Γ) _ _ h₄) <| Nat.le_trans (mapM_potentials _ _ (M.bytes Γ) _ _ h₃) <|
    Nat.le_trans (fn_args M h₂) (mapM_potentials _ _ M.order _ _ h₁)

/-- **The operand of a discarded built-in** costs no more than the call. -/
theorem Meets.discard {e : RawExpr} (prep : DiscardPrepared C sc Γ f args e) :
    exprPotential S.w e ≤ S.w.call f + exprPotentials S.w args := by
  obtain ⟨_, _, _, _, h₁, h₂, h₃, h₄⟩ := prep
  have := M.narrow Γ _ _ h₄; have := M.bytes Γ _ _ h₃; have := M.fn Γ _ _ h₂
  have := mapM_potentials _ _ M.order _ _ h₁
  simp only [exprPotential] at *; omega

/-- **The arguments that the preparer returns** cost no more than those it was given. -/
theorem Meets.hoisted {actuals prepared : List RawExpr}
    (prep : HoistCallTailDecreases.Prepared R actuals prepared) :
    exprPotentials S.w prepared ≤ exprPotentials S.w actuals :=
  potentials_le _ _ _ fun b hb => by
    rcases prep b hb with h | ⟨a, ha, ⟨x, rfl⟩ | h⟩
    · exact argument_le _ h
    · rw [exprPotential, M.light.atom]; exact Nat.zero_le _
    · exact Nat.le_trans (M.output _ _ h) (argument_le _ ha)
end Component

/-! ## The comparisons at the first two components -/
section Rank

/-- The rank: the component `V`, then `W`, then a last component `q`. -/
abbrev rank (V W q : Call → ElabScope → Nat) : Call → ElabScope → (Nat × Nat) × Nat :=
  pair (pair V W) q

/-- **What a comparison leaves to `q`**: a drop where neither `V` nor `W` separates request and parent. -/
abbrev Last (V W q : Call → ElabScope → Nat) (sc : ElabScope) (i j : Call) : Prop :=
  V i sc = V j sc ∧ W i sc = W j sc → q i sc < q j sc

variable {V W q : Call → ElabScope → Nat} {j : Call} {A B : Scheme}

/-- **Where neither component rises**, the rank falls exactly if `q` drops at the double tie. -/
theorem rank_iff (v : V i sc ≤ V j sc) (w : W i sc ≤ W j sc) :
    WellFoundedRelation.rel (rank V W q i sc) (rank V W q j sc) ↔ Last V W q sc i j := by
  change Prod.Lex (Prod.Lex _ _) _ _ _ ↔ _
  simp only [Prod.lex_def, Last, Prod.mk.injEq]
  change ((V i sc < V j sc ∨ _ ∧ W i sc < W j sc) ∨ _ ∧ q i sc < q j sc) ↔ _
  omega

private theorem rank_first (v : V i sc < V j sc) :
    WellFoundedRelation.rel (rank V W q i sc) (rank V W q j sc) :=
  Prod.lex_def.mpr (.inl (Prod.lex_def.mpr (.inl v)))

variable [FreshNames] {Γ : ECtx}

/-- **What is left of a named call statement for the last component**: the hoist of a discarded
built-in, that of a built-in hoisted whole by the later dispatch, and the `.callRet`. -/
structure NamedLast (C : Contract) (R : RawExpr → RawExpr → Prop) (V W q : Call → ElabScope → Nat)
    (f : String) (args : List RawExpr) (sc : ElabScope) (Γ : ECtx) : Prop where
  discard : ∀ e, DiscardPrepared C sc Γ f args e → ∀ i, Requests C R e i →
    Last V W q sc i (.stmt (.call (.name f) args))
  builtin : ∀ as, NamedPrepared C sc Γ f args as → undeclared sc f = true → wholeBuiltin f = true →
    ∀ i, Requests C R (.call f as) i → Last V W q sc i (.stmt (.call (.name f) args))
  ordinary : ∀ as, NamedPrepared C sc Γ f args as → PreparesArgs sc f → f ≠ "constructor" →
    ∀ bs, HoistCallTailDecreases.Prepared R as bs → bs.length ≤ as.length →
    Last V W q sc (.callRet f bs none 256 false false false false) (.stmt (.call (.name f) args))
  constructor : ∀ as, NamedPrepared C sc Γ f args as → PreparesArgs sc f → f = "constructor" →
    sc.top = true → ∀ bs, HoistCallTailDecreases.Prepared R as bs → bs.length ≤ as.length →
    Last V W q sc (.callRet "constructor" bs none 256 true true false false) (.stmt (.call (.name f) args))

variable (M : Meets C R A sc) (N : Meets C R B sc) (P : Reads C R A V sc) (Q : Reads C R B W sc)
  (pos : ∀ f, 0 < A.head f)
include M N P Q pos

/-- **The comparisons of a named call statement at the rank are exactly those of `NamedLast`.** The
arguments, a modular operation and the late copies drop in the first component. -/
theorem named_iff : StatementNamedCallGeneralOrder.Comparisons C R (rank V W q) f args sc Γ ↔
    NamedLast C R V W q f args sc Γ := by
  have := pos f; have := M.enter f; have := N.enter f; have a := P.named f args; have b := Q.named f args
  have discard {e i} (p : DiscardPrepared C sc Γ f args e) (h : Requests C R e i) :=
    rank_iff (V := V) (W := W) (q := q) (sc := sc) (i := i) (j := .stmt (.call (.name f) args))
      (by have := P.request _ _ h; have := M.discard p; omega)
      (by have := Q.request _ _ h; have := N.discard p; omega)
  have builtin {as i} (p : NamedPrepared C sc Γ f args as) (h : Requests C R (.call f as) i) :=
    rank_iff (V := V) (W := W) (q := q) (sc := sc) (i := i) (j := .stmt (.call (.name f) args))
      (by have := P.request _ _ h; have := M.named p; simp only [exprPotential] at *; omega)
      (by have := Q.request _ _ h; have := N.named p; simp only [exprPotential] at *; omega)
  have result {as bs} (p : NamedPrepared C sc Γ f args as) (h : HoistCallTailDecreases.Prepared R as bs)
      (t c) := rank_iff (V := V) (W := W) (q := q) (sc := sc) (i := .callRet f bs none 256 t c false false)
        (j := .stmt (.call (.name f) args))
      (by have := M.hoisted h; have := M.named p; rw [P.callRet]; omega)
      (by have := N.hoisted h; have := N.named p; rw [Q.callRet]; omega)
  refine ⟨fun c => ⟨fun e p i h => (discard p h).mp (c.discard e p i h),
      fun as p u w i h => (builtin p h).mp (c.builtin as p u w i h),
      fun as p r ne bs h n => (result p h _ _).mp (c.ordinary as p r ne bs h n),
      fun as p r eq top bs h n => by
        subst eq; exact (result p h _ _).mp (c.constructor as p r rfl top bs h n)⟩,
    fun l => ⟨fun e p i h => (discard p h).mpr (l.discard e p i h),
      fun as p u w i h => (builtin p h).mpr (l.builtin as p u w i h),
      fun op a b k p _ _ _ i h => rank_first ?_, fun as p _ a ha i h => rank_first ?_,
      fun as p _ _ _ T y x => rank_first ?_,
      fun as p r ne bs h n => (result p h _ _).mpr (l.ordinary as p r ne bs h n),
      fun as p r eq top bs h n => by
        subst eq; exact (result p h _ _).mpr (l.constructor as p r rfl top bs h n)⟩⟩ <;>
    change _ < V (.stmt (.call (.name f) args)) sc
  · change V i sc < _; have := P.request _ _ h; have := M.named p; have := M.modular op a b k; omega
  · change V i sc < _; have := P.request _ _ h; have := M.named p; have := argument_le A.w ha; omega
  · rw [P.copy]; omega
end Rank

/-! ## The field at the raised rank -/
section Fields

/-- The leading component: the charges `u` with a reserve of one. -/
noncomputable abbrev first (K : String → Prop) (u : ElabScope → String → Nat) :=
  value (raised K 1 u .leading)
/-- The payment with a reserve of three. -/
noncomputable abbrev second (K : String → Prop) :=
  value (raised K 3 (fun _ => sliced hoistWeights.call) .payment)

variable [FreshNames] {K : String → Prop} {u : ElabScope → String → Nat} {q : Call → ElabScope → Nat}
  {st : ECtx × Nat} {memo : CallMemo}

/-- **The premises of the field**, at the scope `sc`: the passes write no name of `K` and none that
`u` charges, and outputs keep the count and the payment. -/
structure Premises (R : RawExpr → RawExpr → Prop) (K : String → Prop)
    (u : ElabScope → String → Nat) (sc : ElabScope) : Prop where
  out : ∀ f, TryPushCodings.Written f → ¬ K f
  free : ∀ f, TryPushCodings.Written f → u sc f = 0
  count : ∀ a a', R a a' →
    OutputCodings.count (charge K 1 (u sc)) a' ≤ OutputCodings.count (charge K 1 (u sc)) a
  payment : LoopPaymentCharges.OutputsKeep (charge K 3 (sliced hoistWeights.call)) R

omit [FreshNames] in
private theorem sliced_written (f : String) (h : TryPushCodings.Written f) :
    sliced hoistWeights.call f = 0 := by
  by_cases lit : f = bytesLitName
  · subst lit; decide
  · exact PassPaymentCharges.sliced_free.free f h lit

omit [FreshNames] in
/-- **At `Callable` and `LeadingCount.lead` only the two facts on outputs are left.** -/
theorem callable_premises
    (count : ∀ a a', R a a' → OutputCodings.count (charge Callable 1 (LeadingCount.lead sc)) a' ≤
      OutputCodings.count (charge Callable 1 (LeadingCount.lead sc)) a)
    (payment : LoopPaymentCharges.OutputsKeep (charge Callable 3 (sliced hoistWeights.call)) R) :
    Premises R Callable LeadingCount.lead sc :=
  ⟨callable_written, fun _ h => LeadingCount.lead_other (PassCodings.coding_unwritten h), count, payment⟩

private theorem Premises.meets (H : Premises R K u sc) :
    (Meets C R (raised K 1 u .leading sc) sc ∧ Reads C R (raised K 1 u .leading sc) (first K u) sc) ∧
    (Meets C R (raised K 3 (fun _ => sliced hoistWeights.call) .payment sc) sc ∧
      Reads C R (raised K 3 (fun _ => sliced hoistWeights.call) .payment sc) (second K) sc) ∧
    ∀ f, 0 < (raised K 1 u .leading sc).head f :=
  ⟨leading_meets H.out H.free H.count, payment_meets H.out sliced_written H.payment, fun f => by
    simp only [raised, scheme_call]; omega⟩

/-- **The comparisons at the raised rank are exactly the last component's**, for a named call. -/
theorem raised_named (H : Premises R K u sc) {Γ : ECtx} :
    StatementNamedCallGeneralOrder.Comparisons C R (rank (first K u) (second K) q) f args sc Γ ↔
      NamedLast C R (first K u) (second K) q f args sc Γ :=
  have ⟨a, b, pos⟩ := H.meets (C := C)
  named_iff a.1 b.1 a.2 b.2 pos

/-- **`StatementFamilies.callName` at the raised rank**, at one scope and state, from what `NamedLast`
leaves to the last component. -/
theorem callName (H : Premises R K u sc) (out : AnyHoistV2.WithinV2 C R (rank (first K u) (second K) q))
    (last : NamedLast C R (first K u) (second K) q f args sc st.1) :
    StmtArmConditional.StmtSelectedDecreasesAt C (rank (first K u) (second K) q)
      (.call (.name f) args) sc st memo :=
  StatementNamedCallGeneralOrder.callName out f args sc st memo ((raised_named H).mpr last)

/-- **A dispatch through a name `f` of function type costs at most the statement `f(args);`**, in either
part and on any arguments `bs` that cost no more than `args`, where the charges are at most the reserve.
The prepared arguments are such by `Meets.named` and `Meets.hoisted`. -/
theorem statement_dispatch {r : Nat} {v : ElabScope → String → Nat} {p : Part} {bs : List RawExpr}
    {res : Option (Var × PrimTy)} (low : ∀ g, v sc g ≤ r)
    (cost : exprPotentials (raised K r v p sc).w bs ≤ exprPotentials (raised K r v p sc).w args) :
    OutsideOrdinary.LeadingBounds C (value (raised K r v p)) sc f bs res
      (value (raised K r v p) (.stmt (.call (.name f) args)) sc) := by
  have bounds := dispatch_noRise (C := C) (args := bs) (res := res) (w := 256) (t := false)
    (rn := false) (sf := false) (raised_pays (K := K) (p := p) low f)
  have up := Nat.le_trans (Nat.add_le_add_left cost ((raised K r v p sc).head f))
    (statement_callRet (S := raised K r v p) (sc := sc) (f := f) (as := args) (res := res)
      (w := 256) (t := false) (c₀ := false) (rn := false) (sf := false))
  exact NestedOrdinaryOutside.leadingBounds_iff.mpr
    ((NestedOrdinaryOutside.leadingBounds_iff.mp bounds).map fun _ h => Nat.le_trans h up)
end Fields

/-! ## A computed callee through the entry -/
section Computed
variable {m : String} {s : RawStmt}

/-- The callees that the entry of the `Stmt` arm rewrites to `#callValue`. -/
def Rewritten (e : RawExpr) : Prop := (∀ x, e ≠ .name x) ∧
  (∀ b m, e = .field b m → ["push", "pop", "transfer"].contains m = false) ∧
  ∀ n m, e = .field (.name n) m → builtinMember n m = false

/-- **A statement `e(as);` with a rewritten callee covers the head of `#callValue`, `e` and `as`.** -/
theorem computed_covers (L : Light (S sc)) (h : Rewritten e) :
    (S sc).head callValueName + exprPotentials (S sc).w (e :: as) ≤ value S (.stmt (.call e as)) sc := by
  rw [← rewrite_eq L h.1 h.2.1 h.2.2]
  exact statement_callRet (res := none) (w := 256) (t := false) (c₀ := false)
    (rn := false) (sf := false)

/-- **A built-in member statement `n.m(as);` covers the head of the built-in and `as`.** -/
theorem member_covers {n : String} (h : builtinMember n m = true) :
    (S sc).head (n ++ "." ++ m) + exprPotentials (S sc).w as ≤
      value S (.stmt (.call (.field (.name n) m) as)) sc := by
  have := (weight_le.mp (Nat.le_refl ((S sc).weight (.call (.field (.name n) m) as)))).2.1
  simp only [roots, h, if_true, most, Scheme.root, Nat.max_le] at this
  exact Nat.le_trans this.1 (Nat.le_add_right _ _)

/-- **What is read off a component `V` at a computed callee**, beside `Reads`: the statement covers the
head of `#callValue` with the callee and the arguments, or that of a built-in member with the
arguments. `covers_value` proves it for `value`, from its roots. -/
structure Covers (S : Scheme) (V : Call → ElabScope → Nat) (sc : ElabScope) : Prop where
  computed : ∀ e as, Rewritten e →
    S.head callValueName + exprPotentials S.w (e :: as) ≤ V (.stmt (.call e as)) sc
  member : ∀ n m as, builtinMember n m = true →
    S.head (n ++ "." ++ m) + exprPotentials S.w as ≤ V (.stmt (.call (.field (.name n) m) as)) sc

theorem covers_value (L : Light (S sc)) : Covers (S sc) (value S) sc :=
  ⟨fun _ _ => computed_covers L, fun _ _ _ => member_covers⟩

private theorem mapM_length {α β : Type} {F : α → Except String β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM F = .ok ys → ys.length = xs.length
  | [], _, run => by cases run; rfl
  | x :: xs, _, run => by
    rw [List.mapM_cons] at run
    obtain ⟨y, _, run⟩ := bind_ok run
    obtain ⟨ys, hs, run⟩ := bind_ok run
    cases run
    simp [mapM_length hs]

private theorem fuel_shape {F : RawExpr → Except String RawExpr}
    (name : ∀ e x, F e = .ok (.name x) → e = .name x) (leaf : ∀ x, F (.name x) = .ok (.name x))
    (field : ∀ e b m, F e = .ok (.field b m) → e = .field b m) (n : Nat) (e : RawExpr) :
    (∀ x, e.mapMFuel F n = .ok (.name x) → e = .name x) ∧
    ∀ b' m, e.mapMFuel F n = .ok (.field b' m) → ∃ b, e = .field b m ∧ ∀ x, b' = .name x ↔ b = .name x := by
  induction n generalizing e with
  | zero => exact ⟨nofun, nofun⟩
  | succ n ih =>
    rw [RawExpr.mapMFuel_succ]
    refine ⟨fun x run => ?_, fun b' m run => ?_⟩ <;> obtain ⟨mid, hm, run⟩ := bind_ok run
    · cases mid <;> simp only [] at run
      all_goals
        repeat' obtain ⟨_, _, run⟩ := bind_ok run
        cases run
      exact name _ _ hm
    · cases mid <;> simp only [] at run
      case field b m' =>
        obtain ⟨c, hc, run⟩ := bind_ok run
        cases run
        refine ⟨b, field _ _ _ hm, fun x => ⟨fun hx => (ih b).1 x (hx ▸ hc), fun hx => ?_⟩⟩
        subst hx
        cases n with
        | zero => cases hc
        | succ n => rw [RawExpr.mapMFuel_succ, leaf] at hc; cases hc; rfl
      all_goals
        repeat' obtain ⟨_, _, run⟩ := bind_ok run
        cases run

/-- **Named arguments put in order neither make nor lose a name or a member as the callee.** -/
theorem order_shape {funs : List (Name × FunDecl)} {e e' : RawExpr}
    (run : e.orderNamed funs = .ok e') : (∀ x, e' = .name x → e = .name x) ∧
    ∀ b' m, e' = .field b' m → ∃ b, e = .field b m ∧ ∀ x, b' = .name x ↔ b = .name x := by
  obtain ⟨F, n, eq, name, leaf, field⟩ : ∃ F n, e.orderNamed funs = e.mapMFuel F n ∧
      (∀ e x, F e = .ok (.name x) → e = .name x) ∧ (∀ x, F (.name x) = .ok (.name x)) ∧
      ∀ e b m, F e = .ok (.field b m) → e = .field b m := by
    refine ⟨_, _, rfl, ?_, fun _ => rfl, ?_⟩
    all_goals
      intro e
      cases e <;> intros <;> rename_i h <;> dsimp only at h
      all_goals
        repeat' first
          | (cases h; done)
          | (cases h; rfl)
          | split at h
          | obtain ⟨_, _, h⟩ := bind_ok h
  rw [eq] at run
  have shape := fuel_shape name leaf field n e
  exact ⟨fun x h => shape.1 x (h ▸ run), fun b' m h => shape.2 b' m (h ▸ run)⟩

variable [FreshNames] {Γ : ECtx} {routed ready : RawStmt}

/-- The function-value pass keeps the number of arguments of `#callValue`. -/
private theorem fnPure_length {as xs : List RawExpr}
    (run : fnPure C Γ (.call callValueName as) = .ok (.call callValueName xs)) : xs.length = as.length := by
  cases as with
  | nil => rw [fnPure_call_nil] at run; cases run; rfl
  | cons h as =>
    rw [fnPure_callValue C Γ _ h as (by decide) (by simp [show encodeBuiltin callValueName = false by decide])
      (by decide)] at run
    dsimp only at run
    repeat' first
      | (cases run; simp [mapM_length ‹_›])
      | split at run
      | obtain ⟨_, _, run⟩ := bind_ok run

private theorem eval_bytes {es : List RawExpr} (run : bytesStmt C Γ (.eval es) = .ok s) :
    (RawStmt.eval es).mapExprsM (bytesPure C Γ) = .ok s := by
  obtain ⟨_, inner, eq⟩ := bind_ok run
  obtain ⟨_, _, same⟩ := bind_ok inner
  cases same; cases eq; exact inner

private theorem call_bytes {as : List RawExpr}
    (run : bytesStmt C Γ (.call (.name f) as) = .ok s) :
    ∃ bs, s = .call (.name f) bs ∧ as.mapM (bytesPure C Γ) = .ok bs := by
  unfold bytesStmt at run
  obtain ⟨_, inner, eq⟩ := bind_ok run
  simp only [RawStmt.mapExprsM, (bytesPure_other C Γ).2.1, pure_bind] at inner
  obtain ⟨_, h, same⟩ := bind_ok inner
  cases same; cases eq; exact ⟨_, rfl, h⟩

omit [FreshNames] in
private theorem eval_one {F : RawExpr → Except String RawExpr} {x : RawExpr}
    (run : (RawStmt.eval [x]).mapExprsM F = .ok s) : ∃ y, s = .eval [y] ∧ F x = .ok y := by
  simp only [RawStmt.mapExprsM, List.mapM_cons, List.mapM_nil, pure_bind, bind_assoc] at run
  obtain ⟨y, h, eq⟩ := bind_ok run
  cases eq; exact ⟨y, rfl, h⟩

/-- **The two routes of a call statement whose callee is not a name**, with the charges of what they
reach: a built-in member is read as one discarded operand, any other callee is rewritten to
`#callValue`, with itself as the first argument. -/
theorem Meets.computed {S : Scheme} (M : Meets C R S sc) (name : ∀ x, e ≠ .name x)
    (kept : ∀ b m, e = .field b m → ["push", "pop", "transfer"].contains m = false)
    (prep : PreparedCall C sc Γ (.call e args) routed ready) :
    (∃ n m x, e = .field (.name n) m ∧ builtinMember n m = true ∧ ready = .eval [x] ∧
      exprPotential S.w x ≤ S.w.call (n ++ "." ++ m) + exprPotentials S.w args) ∨
    (∃ as', ready = .call (.name callValueName) as' ∧ Rewritten e ∧
      exprPotentials S.w as' ≤ exprPotentials S.w (e :: args) ∧ as'.length = args.length + 1) := by
  obtain ⟨_, _, _, _, _, _, h₁, path, h₂, h₃, h₄⟩ := prep
  obtain ⟨e', he, h₁⟩ := bind_ok h₁
  obtain ⟨args', ha, h₁⟩ := bind_ok h₁
  cases h₁
  obtain ⟨names, fields⟩ := order_shape he
  have low := mapM_potentials _ _ M.order _ _ ha
  have first := M.order _ _ he
  have indirect (rw : Rewritten e)
      (path : routed = .call (.name callValueName) (e' :: args')) :
      ∃ as', ready = .call (.name callValueName) as' ∧ Rewritten e ∧
        exprPotentials S.w as' ≤ exprPotentials S.w (e :: args) ∧ as'.length = args.length + 1 := by
    subst path
    unfold entryFn at h₂
    simp only [beq_self_eq_true, if_true] at h₂
    change ((ElabM.lift (fnPure C Γ (.call callValueName (e' :: args'))) >>= fun v =>
      match v with
      | .call _ xs => pure (.call (.name callValueName) xs)
      | _ => pure (.call (.name callValueName) (e' :: args'))) : ElabM RawStmt) sc _ _ = _ at h₂
    cases hv : fnPure C Γ (.call callValueName (e' :: args')) with
    | error _ => rw [hv] at h₂; cases h₂
    | ok v =>
      obtain ⟨xs, rfl⟩ := fnPure_head hv
      have fn := M.fn Γ _ _ hv
      rw [hv] at h₂; cases h₂
      obtain ⟨bs, rfl, hb⟩ := call_bytes h₃
      simp only [RawStmt.mapExprsM, (narrowPure_other C _ Γ).2.1, pure_bind] at h₄
      obtain ⟨cs, hc, h₄⟩ := bind_ok h₄
      cases h₄
      have := mapM_potentials _ _ (M.bytes Γ) _ _ hb; have := mapM_potentials _ _ (M.narrow Γ) _ _ hc
      refine ⟨cs, rfl, rw, ?_, by
        rw [mapM_length hc, mapM_length hb, fnPure_length hv, List.length_cons, mapM_length ha]⟩
      simp only [exprPotential, exprPotentials] at *; omega
  by_cases member : ∃ n m, e' = .field (.name n) m ∧ builtinMember n m = true
  · obtain ⟨n, m, rfl, builtin⟩ := member
    obtain ⟨b, rfl, same⟩ := fields _ _ rfl
    cases (same n).mp rfl
    simp only [entryBuiltin, builtin, if_true, entryValue] at path
    subst path
    obtain ⟨h₂, _⟩ := lift_ok (sc := sc) h₂
    obtain ⟨x₁, rfl, k₁⟩ := eval_one h₂
    obtain ⟨x₂, rfl, k₂⟩ := eval_one (eval_bytes h₃)
    obtain ⟨x₃, rfl, k₃⟩ := eval_one h₄
    have := M.fn Γ _ _ k₁; have := M.bytes Γ _ _ k₂; have := M.narrow Γ _ _ k₃
    refine .inl ⟨n, m, x₃, rfl, builtin, rfl, ?_⟩
    simp only [exprPotential] at *; omega
  · refine .inr (indirect ⟨name, kept, fun n m h => ?_⟩ ?_)
    · subst h
      obtain ⟨e'', rfl⟩ := orderNamed_field he
      obtain ⟨_, same, iff⟩ := fields _ _ rfl
      cases same
      cases (iff n).mpr rfl
      exact Bool.eq_false_iff.mpr fun builtin => member ⟨n, m, rfl, builtin⟩
    · rw [← path]
      cases e' with
      | name x => exact absurd (names x rfl) (name x)
      | field b' m =>
        obtain ⟨b, rfl, _⟩ := fields _ _ rfl
        have kept := kept b m rfl
        cases b' with
        | name n =>
          have : builtinMember n m = false :=
            Bool.eq_false_iff.mpr fun builtin => member ⟨n, m, rfl, builtin⟩
          simp only [entryBuiltin, this, entryValue, kept, Bool.false_eq_true, if_false]
        | _ => simp only [entryBuiltin, entryValue, kept, Bool.false_eq_true, if_false]
      | _ => rfl
end Computed

section One
variable {S : Scheme} {V : Call → ElabScope → Nat} {m : String} [FreshNames] {Γ : ECtx}
  (M : Meets C R S sc) (P : Reads C R S V sc) (U : Covers S V sc) (name : ∀ x, e ≠ .name x)
  (kept : ∀ b m, e = .field b m → ["push", "pop", "transfer"].contains m = false)
include M P U name kept

/-- **A computed callee on the evaluation route is a built-in member**, whose hoist costs no more than
the statement. -/
theorem member_stays {es es' : List RawExpr} {x : RawExpr}
    (p : PreparedCall C sc Γ (.call e args) (.eval es) (.eval es')) (hx : x ∈ es')
    (h : Requests C R x i) : ∃ n m, e = .field (.name n) m ∧ builtinMember n m = true ∧
      V i sc + S.head (n ++ "." ++ m) ≤ V (.stmt (.call e args)) sc + S.w.call (n ++ "." ++ m) := by
  obtain ⟨n, m, y, rfl, b, eq, low⟩ | ⟨_, eq, _⟩ := M.computed name kept p <;> cases eq
  cases List.mem_singleton.mp hx
  have := P.request _ _ h; have := U.member n m args b
  exact ⟨n, m, rfl, b, by omega⟩

omit P in
/-- **On the other route it is `Rewritten`**, and the statement covers the head of `#callValue` with the
prepared arguments, the captured callee among them. -/
theorem computed_stays {as as' : List RawExpr} (p : PreparedCall C sc Γ (.call e args)
    (.call (.name callValueName) as) (.call (.name callValueName) as')) : Rewritten e ∧
      S.head callValueName + exprPotentials S.w as' ≤ V (.stmt (.call e args)) sc := by
  obtain ⟨_, _, _, _, _, eq, _⟩ | ⟨_, eq, rw, low, _⟩ := M.computed name kept p <;> cases eq
  have := U.computed e args rw
  exact ⟨rw, by omega⟩
end One

/-! ## The comparisons of a computed callee -/
section ComputedRank
variable {V W q : Call → ElabScope → Nat} {A B : Scheme} [FreshNames] {Γ : ECtx}

/-- **What is left of a computed call statement for the last component**: at a double tie `q` has to
drop to the hoist of a built-in member and to the `.callRet` of `#callValue`. -/
structure ComputedLast (C : Contract) [FreshNames] (R : RawExpr → RawExpr → Prop)
    (V W q : Call → ElabScope → Nat) (s : RawStmt) (sc : ElabScope) (Γ : ECtx) : Prop where
  builtin : ∀ es es', PreparedCall C sc Γ s (.eval es) (.eval es') → ∀ e ∈ es', ∀ i, Requests C R e i →
    ∀ st memo next nextMemo, StmtTraceExistence.DecodeReachedV2 (knotWith (weightedRank C (rank V W q)) C)
      (fun K => eagerArgsWith C (callBodyRec C K).hoist es' true) sc st memo ⟨i, sc, next, nextMemo⟩ →
    Last V W q sc i (.stmt s)
  dispatch : ∀ as as', PreparedCall C sc Γ s (.call (.name callValueName) as)
      (.call (.name callValueName) as') → ∀ st memo P actual next nextMemo,
    (callBodyRec C (knotWith (weightedRank C (rank V W q)) C)).hoistCallArgs callValueName as' sc st memo =
      .ok (((P, actual), next), nextMemo) →
    Last V W q sc (.callRet callValueName actual none 256 false false false false) (.stmt s)

variable (M : Meets C R A sc) (N : Meets C R B sc) (P : Reads C R A V sc) (Q : Reads C R B W sc)
  (T : Covers A V sc) (U : Covers B W sc) (pos : ∀ f, 0 < A.head f)
include M N P Q T U pos

/-- **The comparisons of a statement `e(as);` with a computed callee are exactly those of
`ComputedLast`**, for `e` no name and no `push`, `pop` or `transfer`. The captured callee is the first
argument of `#callValue`, so its requests pay in the first component as those of the others do. -/
theorem computed_iff (out : AnyHoistV2.WithinV2 C R (rank V W q)) (name : ∀ x, e ≠ .name x)
    (kept : ∀ b m, e = .field b m → ["push", "pop", "transfer"].contains m = false) :
    StatementComputedCallGeneralOrder.Comparisons C R (rank V W q) (.call e args) sc Γ ↔
      ComputedLast C R V W q (.call e args) sc Γ := by
  have pos := pos callValueName
  have builtin {es es' x i} (p : PreparedCall C sc Γ (.call e args) (.eval es) (.eval es'))
      (hx : x ∈ es') (h : Requests C R x i) :
      WellFoundedRelation.rel (rank V W q i sc) (rank V W q (.stmt (.call e args)) sc) ↔
        Last V W q sc i (.stmt (.call e args)) := by
    obtain ⟨n, m, same, _, a⟩ := member_stays M P T name kept p hx h
    obtain ⟨_, _, same', _, b⟩ := member_stays N Q U name kept p hx h
    cases same.symm.trans same'
    have := M.enter (n ++ "." ++ m); have := N.enter (n ++ "." ++ m)
    exact rank_iff (by omega) (by omega)
  have low {as as'} (p : PreparedCall C sc Γ (.call e args) (.call (.name callValueName) as)
      (.call (.name callValueName) as')) :=
    And.intro (computed_stays M T name kept p).2 (computed_stays N U name kept p).2
  have dispatch {as as'} (p : PreparedCall C sc Γ (.call e args) (.call (.name callValueName) as)
      (.call (.name callValueName) as')) {st memo P' actual next nextMemo}
      (run : (callBodyRec C (knotWith (weightedRank C (rank V W q)) C)).hoistCallArgs callValueName as'
        sc st memo = .ok (((P', actual), next), nextMemo)) :
      WellFoundedRelation.rel (rank V W q (.callRet callValueName actual none 256 false false false false) sc)
        (rank V W q (.stmt (.call e args)) sc) ↔
        Last V W q sc (.callRet callValueName actual none 256 false false false false)
          (.stmt (.call e args)) := by
    have prep := HoistCallTailDecreases.prepared_of_outputs
      (fun e sc st m o st' m' run => out e sc o ⟨st, m, st', m', run⟩) _ _ as' _ _ _ _ _ _ run
    have low := low p
    have a : exprPotentials A.w actual ≤ _ := M.hoisted prep
    have b : exprPotentials B.w actual ≤ _ := N.hoisted prep
    exact rank_iff (by rw [P.callRet]; omega) (by rw [Q.callRet]; omega)
  constructor
  · intro c
    exact ⟨fun es es' p x hx i h st memo n nm run => (builtin p hx h).mp (c.builtin es es' p x hx i h st memo n nm run),
      fun as as' p st memo P' actual n nm run => (dispatch p run).mp (c.dispatch as as' p st memo P' actual n nm run)⟩
  · intro l
    refine ⟨fun es es' p x hx i h st memo n nm run => (builtin p hx h).mpr (l.builtin es es' p x hx i h st memo n nm run),
      fun as as' p x hx i h _ _ _ _ _ => rank_first ?_, fun as as' p _ y x _ _ _ _ _ => rank_first ?_,
      fun as as' p st memo P' actual n nm run => (dispatch p run).mpr (l.dispatch as as' p st memo P' actual n nm run)⟩
    · have := (low p).1; have := P.request _ _ h; have := argument_le A.w hx; omega
    · have := (low p).1; rw [P.copy]; omega
end ComputedRank

/-! ## The other two fields at the raised rank -/
section CalleeFields
variable [FreshNames] {K : String → Prop} {u : ElabScope → String → Nat} {q : Call → ElabScope → Nat}
  {st : ECtx × Nat} {memo : CallMemo} {m : String} {b : RawExpr}

/-- The same for a computed callee. -/
theorem raised_computed (H : Premises R K u sc) {Γ : ECtx}
    (out : AnyHoistV2.WithinV2 C R (rank (first K u) (second K) q)) (name : ∀ x, e ≠ .name x)
    (kept : ∀ b m, e = .field b m → ["push", "pop", "transfer"].contains m = false) :
    StatementComputedCallGeneralOrder.Comparisons C R (rank (first K u) (second K) q)
      (.call e args) sc Γ ↔ ComputedLast C R (first K u) (second K) q (.call e args) sc Γ :=
  have ⟨a, b, pos⟩ := H.meets (C := C)
  computed_iff a.1 b.1 a.2 b.2 (covers_value (scheme_light ..)) (covers_value (scheme_light ..)) pos out name kept

/-- **`StatementFamilies.callMember` at the raised rank**, likewise. -/
theorem callMember (H : Premises R K u sc) (out : AnyHoistV2.WithinV2 C R (rank (first K u) (second K) q))
    (push : m ≠ "push") (pop : m ≠ "pop") (transfer : m ≠ "transfer")
    (last : ComputedLast C R (first K u) (second K) q (.call (.field b m) args) sc st.1) :
    StmtArmConditional.StmtSelectedDecreasesAt C (rank (first K u) (second K) q)
      (.call (.field b m) args) sc st memo :=
  StatementComputedCallGeneralOrder.callMember b m args push pop transfer sc st memo out <|
    (raised_computed H out (fun _ h => by cases h) fun _ _ h => by cases h; simp [push, pop, transfer]).mpr last

/-- **`StatementFamilies.callValue` at the raised rank**, likewise. -/
theorem callValue (H : Premises R K u sc) (out : AnyHoistV2.WithinV2 C R (rank (first K u) (second K) q))
    (name : ∀ g, e ≠ .name g) (member : ∀ b m, e ≠ .field b m)
    (last : ComputedLast C R (first K u) (second K) q (.call e args) sc st.1) :
    StmtArmConditional.StmtSelectedDecreasesAt C (rank (first K u) (second K) q)
      (.call e args) sc st memo :=
  StatementComputedCallGeneralOrder.callValue e args name member sc st memo out <|
    (raised_computed H out name fun b m h => absurd h (member b m)).mpr last

/-! ### Where a double tie is possible -/

/-- A name whose call costs what its head does, in both components. -/
abbrev Held (K : String → Prop) (u : ElabScope → String → Nat) (sc : ElabScope) (f : String) : Prop :=
  K f ∨ 1 ≤ u sc f ∧ 3 ≤ sliced hoistWeights.call f

omit [FreshNames] in
private theorem held_of {f : String}
    (a : (raised K 1 u .leading sc).head f ≤ (raised K 1 u .leading sc).w.call f)
    (b : (raised K 3 (fun _ => sliced hoistWeights.call) .payment sc).head f ≤
      (raised K 3 (fun _ => sliced hoistWeights.call) .payment sc).w.call f) : Held K u sc f := by
  have := (raised_enter f).2.mp a
  have := (raised_enter f).2.mp b
  by_cases h : K f
  · exact .inl h
  · exact .inr ⟨by simp_all, by simp_all⟩

/-- **A built-in hoisted whole ties in both components only at a `Held` name**: elsewhere the hoist
drops, whatever the last component is. -/
theorem builtin_tie (H : Premises R K u sc) {Γ : ECtx}
    (tie : first K u i sc = first K u (.stmt (.call (.name f) args)) sc ∧
      second K i sc = second K (.stmt (.call (.name f) args)) sc)
    (made : (∃ e, DiscardPrepared C sc Γ f args e ∧ Requests C R e i) ∨
      ∃ as, NamedPrepared C sc Γ f args as ∧ Requests C R (.call f as) i) : Held K u sc f := by
  have ⟨a, b, _⟩ := H.meets (C := C)
  obtain ⟨l, r⟩ := tie
  have := a.2.named f args; have := b.2.named f args
  rcases made with ⟨e, p, h⟩ | ⟨as, p, h⟩
  · have := a.2.request _ _ h; have := a.1.discard p; have := b.2.request _ _ h; have := b.1.discard p
    exact held_of (by omega) (by omega)
  · have := a.2.request _ _ h; have := a.1.named p; have := b.2.request _ _ h; have := b.1.named p
    simp only [exprPotential] at *
    exact held_of (by omega) (by omega)

omit [FreshNames] in
private theorem kept_field {n : String} (kept : ["push", "pop", "transfer"].contains m = false) (b : RawExpr)
    (m' : String) (h : RawExpr.field (.name n) m = .field b m') :
    ["push", "pop", "transfer"].contains m' = false := by cases h; exact kept

/-- The same for a built-in member. -/
theorem member_tie (H : Premises R K u sc) {Γ : ECtx} {n : String} {es : List RawExpr} {x : RawExpr}
    (prep : PreparedCall C sc Γ (.call (.field (.name n) m) args) (.eval es) (.eval [x]))
    (kept : ["push", "pop", "transfer"].contains m = false) (h : Requests C R x i)
    (tie : first K u i sc = first K u (.stmt (.call (.field (.name n) m) args)) sc ∧
      second K i sc = second K (.stmt (.call (.field (.name n) m) args)) sc) :
    Held K u sc (n ++ "." ++ m) := by
  have ⟨a, b, _⟩ := H.meets (C := C)
  obtain ⟨l, r⟩ := tie
  have keep := kept_field (n := n) kept
  obtain ⟨_, _, same, _, a⟩ := member_stays a.1 a.2 (covers_value (scheme_light ..)) (fun _ h => by cases h) keep prep (.head _) h
  obtain ⟨_, _, same', _, b⟩ := member_stays b.1 b.2 (covers_value (scheme_light ..)) (fun _ h => by cases h) keep prep (.head _) h
  cases same; cases same'
  exact held_of (by omega) (by omega)

/-- **At `Callable` no built-in on bytes and no slice is `Held`**, so among the discarded built-ins
only `erc7201` can tie. -/
theorem callable_builtin (h : byteBuiltin f = true ∨ f.startsWith "#slice" = true) :
    ¬ Held Callable LeadingCount.lead sc f := by
  have paid : 3 ≤ sliced hoistWeights.call f → f = "#slice" ∨ f = "#sliceCopy" := by
    simp only [sliced, hoistWeights]; repeat' split
    all_goals simp_all
  rintro (c | ⟨one, three⟩)
  · rcases c with rfl | ⟨hash, plain, _⟩
    · exact absurd h (by rw [startsWith_lit]; decide)
    · rcases h with h | h
      · simp [plain] at h
      · exact absurd h (by rw [HoistConditional.prefix_first_ne_export f "#slice" (by decide) hash]; decide)
  · have := LeadingCount.lead_other (sc := sc) (f := f) (by rcases paid three with rfl | rfl <;> decide)
    omega

/-- **A built-in member statement, such as `abi.encode(as);`, leaves nothing to the last component** at
`Callable` and `LeadingCount.lead`: with `callMember` this is its field at the rank, for every `q`. -/
theorem member_last (H : Premises R Callable LeadingCount.lead sc) {Γ : ECtx} {n : String}
    (builtin : builtinMember n m = true) : ComputedLast C R (first Callable LeadingCount.lead)
      (second Callable) q (.call (.field (.name n) m) args) sc Γ := by
  have ⟨bytes, kept⟩ : byteBuiltin (n ++ "." ++ m) = true ∧
      ["push", "pop", "transfer"].contains m = false := by
    simp only [builtinMember, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem,
      List.mem_cons, List.not_mem_nil, or_false] at builtin
    rcases builtin with ⟨rfl, rfl | rfl | rfl | rfl | rfl | rfl⟩ | ⟨rfl | rfl, rfl⟩ <;> decide
  have ⟨a, _, _⟩ := H.meets (C := C)
  have keep := kept_field (n := n) kept
  refine ⟨fun es es' p x hx i h _ _ _ _ _ tie => ?_, fun as as' p _ _ _ _ _ _ _ _ => ?_⟩
  · obtain ⟨_, _, y, _, _, eq, _⟩ | ⟨_, eq, _⟩ := a.1.computed (fun _ h => by cases h) keep p <;> cases eq
    cases List.mem_singleton.mp hx
    exact absurd (member_tie H p kept h tie) (callable_builtin (.inl bytes))
  · rw [(computed_stays a.1 (covers_value (scheme_light ..)) (fun _ h => by cases h) keep p).1.2.2 n m rfl] at builtin; cases builtin

/-- **The captures, the candidates and the chains of a computed callee `e` stay below `e(args);`**, in
both components. -/
theorem statement_callValue {r : Nat} {v : ElabScope → String → Nat} {p : Part}
    {res : Option (Var × PrimTy)} {w : Nat} {rn : Bool} (low : ∀ g, v sc g ≤ r) (h : Rewritten e) :
    RankPotential.LexLift.CallValueNoRise C (value (raised K r v p)) sc e args res w rn
      (value (raised K r v p) (.stmt (.call e args)) sc) :=
  callValue_noRise (raised_pays low _) (computed_covers (scheme_light ..) h)

end CalleeFields

/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementCalls.leading_meets' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms leading_meets
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementCalls.payment_meets' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms payment_meets
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementCalls.callable_premises' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms callable_premises
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementCalls.callName' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms callName
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementCalls.statement_dispatch' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms statement_dispatch
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementCalls.callMember' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms callMember
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementCalls.callValue' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms callValue
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementCalls.builtin_tie' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms builtin_tie
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementCalls.member_last' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms member_last
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementCalls.statement_callValue' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms statement_callValue

end Solidity.ElabKnotLaws.RankClosed.RaisedStatementCalls

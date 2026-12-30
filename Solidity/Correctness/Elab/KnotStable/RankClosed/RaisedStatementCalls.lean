import Solidity.Correctness.Elab.KnotStable.RankClosed.DispatchReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementNamedCallGeneralOrder

/-!
# The named call statement at the raised rank

The rank is `first`, then `second`, then a last component `q`: the leading count with a reserve of one
and the payment with a reserve of three, both `DispatchReserve.raised`. `callName` gives the field of
this name of `StatementCasesV2.StatementFamilies`, at one scope and state. **It is conditional**: on
`Premises`, on `WithinV2` for the output relation, and on `NamedLast`, which `q` has to meet.
`raised_named` says that, under `Premises`, the comparisons of `StatementNamedCallGeneralOrder` are
equivalent to `NamedLast`. No `q` is shown to meet it, the fields `callMember` and `callValue` are not
treated, and **`Solidity.Goals.elabKernelTotal` is not proved here**.

| step of `f(as);` | first two components | lemma |
|---|---|---|
| a built-in read as `.eval [f(as)]`, or hoisted whole by the later dispatch | do not rise | `named_iff`, on `Meets.discard`, `Meets.named`; on the same arguments `DispatchReserve.statement_hoist` with `raised_enter` |
| an argument, a modular operation, a late copy | the first drops | `named_iff` |
| the `.callRet` of a name, the constructor included | do not rise | `named_iff`, on `Meets.hoisted` |
| the dispatch through a name of function type behind it | at most the statement, for charges within the reserve | `statement_dispatch` |

The guards and refusals are those of the imported module, which adds no comparison at a refusal. The
bound of the `.callRet` starts from the statement and not from the hoist of `f(as)`, so nothing is
assumed about names outside `K`.

`K` and `u` are parameters. `Premises` asks that both avoid the names that the passes write, and that
outputs keep the two components; `callable_premises` leaves only the latter at `Callable` and
`LeadingCount.lead`.

`named_iff` holds for any two components with `Reads` and `Meets`, the first with positive heads, and
does not look at the roots of a statement: for other roots or another `value` it is enough to prove
`Reads`. `reads_value` does it here, on the section `Roots`; `statement_dispatch` does use `value`.
-/
namespace Solidity.ElabKnotLaws.RankClosed.RaisedStatementCalls
open Semantics ElabV2 ElabV3 ElabAgree ElabAgree.StmtDecreases
open ElabAgree.HoistCallTailDecreases (Requests powerBlock)
open DispatchReserve
open LoopPreparationPeak (Keeps)
open LoopCodings (most)
open StatementLexLift (pair)
open SlicePayment (sliced)
open LoopPayment (hoistWeights)
open StatementNamedCallGeneralOrder (NamedPrepared DiscardPrepared PreparesArgs undeclared wholeBuiltin
  fnArgs)

variable {S : ElabScope → Scheme} {sc : ElabScope} {f : String} {as args : List RawExpr}
  {e : RawExpr} {C : Contract} {R : RawExpr → RawExpr → Prop} {i : Call}

/-! ## The uses of `roots` -/
section Roots

/-- **A hoist requests no `.callRet`, and no statement with a call statement in it**, so the value of a
requested statement does not depend on the heads. -/
theorem request_rootless (h : Requests C R e i) :
    (∀ s, i = .stmt s → s.flatMapDeep roots = []) ∧ ∀ f as r w t c n x, i ≠ .callRet f as r w t c n x := by
  induction h with
  | call | named => exact ⟨nofun, nofun⟩
  | operand _ _ ih => exact ih
  | generated g =>
    refine ⟨fun s eq => ?_, nofun⟩
    cases eq
    cases g with
    | power T r i _ _ hs =>
      simp only [powerBlock, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl <;> simp [RawStmt.flatMapDeep_eq, roots, RawStmt.blocks]
    | shortCircuit x _ _ hs | ternary T x _ hs =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;> simp [RawStmt.flatMapDeep_eq, roots, RawStmt.blocks]
    | assign | opAssign => simp [RawStmt.flatMapDeep_eq, roots, RawStmt.blocks]

/-- So it is that of the component with free heads. -/
theorem requested_value {u : String → Nat} {p : Part} {K : String → Prop} {r : Nat}
    {v : ElabScope → String → Nat} (same : charge K r (v sc) = u) (h : Requests C R e i) :
    value (raised K r v p) i sc = value (fun _ => scheme u (fun _ => 0) p) i sc := by
  have ⟨rootless, result⟩ := request_rootless h
  subst same
  cases i with
  | hoist => cases p <;> rfl
  | callRet => exact (result _ _ _ _ _ _ _ _ rfl).elim
  | stmt s =>
    simp only [value, raised, Scheme.weight, rootless s rfl, most]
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
proves them for `value`. -/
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
theorem reads_value {S : ElabScope → Scheme} (L : Light (S sc))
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

omit [FreshNames] in
private theorem maps_le {F : RawExpr → Except String RawExpr} (keep : Keeps (exprPotential w) F) :
    ∀ {xs ys : List RawExpr}, xs.mapM F = .ok ys → exprPotentials w ys ≤ exprPotentials w xs
  | [], _, run => by cases run; exact Nat.le_refl _
  | x :: xs, _, run => by
    rw [List.mapM_cons] at run
    obtain ⟨y, hy, run⟩ := bind_ok run
    obtain ⟨ys, hs, run⟩ := bind_ok run
    cases run
    have := keep _ _ hy
    have := maps_le keep hs
    simp only [exprPotentials]; omega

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
  · exact maps_le (M.fn Γ) run

/-- **The prepared arguments of a named call** cost no more than the source ones. -/
theorem Meets.named {actuals : List RawExpr} (prep : NamedPrepared C sc Γ f args actuals) :
    exprPotentials S.w actuals ≤ exprPotentials S.w args := by
  obtain ⟨_, _, _, _, h₁, h₂, h₃, h₄⟩ := prep
  exact Nat.le_trans (maps_le (M.narrow Γ) h₄) <| Nat.le_trans (maps_le (M.bytes Γ) h₃) <|
    Nat.le_trans (fn_args M h₂) (maps_le M.order h₁)

/-- **The operand of a discarded built-in** costs no more than the call. -/
theorem Meets.discard {e : RawExpr} (prep : DiscardPrepared C sc Γ f args e) :
    exprPotential S.w e ≤ S.w.call f + exprPotentials S.w args := by
  obtain ⟨_, _, _, _, h₁, h₂, h₃, h₄⟩ := prep
  have := M.narrow Γ _ _ h₄; have := M.bytes Γ _ _ h₃; have := M.fn Γ _ _ h₂
  have := maps_le M.order h₁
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
built-in and the `.callRet`. -/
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

/-- **A dispatch through a name `f` of function type costs at most the statement `f(args);`**, in
either part, where the charges are at most the reserve. The bounds are those of `LeadingBounds`. -/
theorem statement_dispatch {r : Nat} {v : ElabScope → String → Nat} {p : Part}
    {res : Option (Var × PrimTy)} (low : ∀ g, v sc g ≤ r) :
    OutsideOrdinary.LeadingBounds C (value (raised K r v p)) sc f args res
      (value (raised K r v p) (.stmt (.call (.name f) args)) sc) := by
  have bounds := dispatch_noRise (C := C) (args := args) (res := res) (w := 256) (t := false)
    (rn := false) (sf := false) (raised_pays (K := K) (p := p) low f)
  have up := statement_callRet (S := raised K r v p) (sc := sc) (f := f) (as := args) (res := res)
    (w := 256) (t := false) (c₀ := false) (rn := false) (sf := false)
  exact {
    capture := fun s h => Nat.le_trans (bounds.capture s h) up
    destination := fun T y => Nat.le_trans (bounds.destination T y) up
    memoryChain := fun t d as c h₁ h₂ h₃ h₄ => Nat.le_trans (bounds.memoryChain t d as c h₁ h₂ h₃ h₄) up
    candidate := fun h g as h₁ h₂ h₃ => Nat.le_trans (bounds.candidate h g as h₁ h₂ h₃) up
    address := fun h T y => Nat.le_trans (bounds.address h T y) up
    selector := fun h T y a => Nat.le_trans (bounds.selector h T y a) up
    receiver := fun h T y a => Nat.le_trans (bounds.receiver h T y a) up
    selectorChain := fun h a b c d e h₁ h₂ h₃ h₄ =>
      Nat.le_trans (bounds.selectorChain h a b c d e h₁ h₂ h₃ h₄) up }

end Fields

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

end Solidity.ElabKnotLaws.RankClosed.RaisedStatementCalls

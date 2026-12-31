import Solidity.Correctness.Elab.KnotStable.RankClosed.DecodeDeclaredSlice
import Solidity.Correctness.Elab.KnotStable.RankClosed.RaisedEntry
import Solidity.Correctness.Elab.KnotStable.RankClosed.RefinedPotential
import Solidity.Correctness.Elab.KnotStable.RankClosed.SliceGeneratedReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementCasesV2
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementNamedCallGeneralOrder
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementComputedCallGeneralOrder

/-! # Call statements where a head costs what its call costs

`callName`, `callMember` and `callValue` prove these fields of `StatementCasesV2.StatementFamilies`, at one
scope and state, for a rank whose first two components are `DispatchReserve.value` at schemes that charge every
head what they charge the call (`even`; `held` and `raised` charge heads otherwise). They take `Suits` at both
schemes, outputs that do not rise (`WithinV2`), a positive leading charge of `#callValue` if the callee is no
name, and the drop of a last component `q` at the tied sites (`Drops`, `Last`). Neither scheme rises from the statement:

| to | besides | lemma |
|---|---|---|
| the hoist of a discarded built-in or a built-in member | it ties on the same arguments | `Suits.named_le`, `Suits.computed`; `statement_value`, `member_value` |
| an argument or a modular operation of a named call | the charge of the name is left | `Suits.argument` |
| an argument of `#callValue`; a late copy | that charge is left; it is free | `Suits.computed`; `copy_free` |
| the `.callRet` | it ties on the same arguments | `callRet_value` |

A name of `TryPushCodings.Written` is free, so only its arguments count (`Suits.free`, `statement_value`).
`entry_suits` meets `Suits` at `RaisedEntry.entry`, with `leadV2` for `LeadingCount.lead`, if outputs keep both charges.

**At `FreshCallValue.refined C`** the arguments and late copies of a named call drop, where outputs are `Within`
and the passes make no argument heavier (`refined_argument`). The comparison fails at `abi.encode();`
(`member_fails`), so `callMember` does not give the whole family there. The hoist of another discarded built-in
and the `.callRet` are not treated at `refined C`, and `Solidity.Goals.elabKernelTotal` is not proved. -/
namespace Solidity.ElabKnotLaws.RankClosed.EntryStatementCalls
open Semantics ElabV2 ElabV3 ElabAgree ElabAgree.StmtDecreases DispatchReserve
open ElabAgree.HoistCallTailDecreases (Requests powerBlock)
open RaisedEntry (Raised) open LoopPreparationPeak (Keeps) open ElabLoopMeasure (stmtCount) open TryPushCodings (Written)
open SlicePayment (sliced) open LoopPayment (hoistWeights)
open StatementNamedCallGeneralOrder (NamedPrepared DiscardPrepared PreparesArgs undeclared wholeBuiltin fnArgs)
open StatementComputedCallGeneralOrder (PreparedCall)

variable {c : ElabScope → String → Nat} {p : Part} {sc : ElabScope} {f : String}
  {args : List RawExpr} {e : RawExpr} {C : Contract} {R : RawExpr → RawExpr → Prop} {i : Call}

/-- **A scheme where a head costs what its call costs**, for any charges of names. -/
abbrev even (c : ElabScope → String → Nat) (p : Part) (sc : ElabScope) : Scheme :=
  scheme (c sc) (c sc) p

/-- What the scheme charges an expression, and a list of them. -/
abbrev cost (c : ElabScope → String → Nat) (p : Part) (sc : ElabScope) : RawExpr → Nat :=
  exprPotential (even c p sc).w
abbrev costs (c : ElabScope → String → Nat) (p : Part) (sc : ElabScope) : List RawExpr → Nat :=
  exprPotentials (even c p sc).w

/-- **The conditions**: the names that the passes write are free, no name costs more than `#callValue`
(for a callee that is not a name), and outputs keep the charge. -/
structure Suits (R : RawExpr → RawExpr → Prop) (c : ElabScope → String → Nat) (p : Part)
    (sc : ElabScope) : Prop where
  free : ∀ f, Written f → c sc f = 0
  top : ∀ f, c sc f ≤ c sc callValueName
  output : ∀ a a', R a a' → cost c p sc a' ≤ cost c p sc a

theorem cost_le {a : RawExpr} (m : a ∈ args) : cost c p sc a ≤ costs c p sc args := argument_le _ m
theorem costs_call : cost c p sc (.call f args) = c sc f + costs c p sc args := by
  rw [cost, exprPotential, (scheme_call f).1]

/-- **The call statement of a name and the `.callRet` cost the same**, and by `costs_call` so does the
hoist of the call. -/
theorem statement_value : value (even c p) (.stmt (.call (.name f) args)) sc = c sc f + costs c p sc args := by
  rw [call_statement, (scheme_light _ _ p).atom, (scheme_call f).2, Nat.zero_max]
theorem callRet_value {res : Option (Var × PrimTy)} {w : Nat} {t c₀ rn sf : Bool} :
    value (even c p) (.callRet f args res w t c₀ rn sf) sc = c sc f + costs c p sc args := by
  rw [value, (scheme_call f).2]

/-- **A request of an expression costs no more than it.** -/
theorem Suits.request (H : Suits R c p sc) (h : Requests C R e i) :
    value (even c p) i sc ≤ cost c p sc e := by
  have rootless : match (generalizing := false) i with
      | .stmt s => s.flatMapDeep roots = [] | .callRet .. => False | .hoist _ => True := by
    clear H
    induction h with
    | call | named => trivial
    | operand _ _ ih => exact ih
    | generated g =>
      cases g with
      | assign | opAssign => simp [RawStmt.flatMapDeep_eq, roots, RawStmt.blocks]
      | power _ _ _ _ _ hs | shortCircuit _ _ _ hs | ternary _ _ _ hs =>
        simp only [powerBlock, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl | rfl <;> simp [RawStmt.flatMapDeep_eq, roots, RawStmt.blocks]
  cases p with
  | leading =>
    have := TryPushCodings.requests_le (TryPushCodings.count_conditions H.free) H.output h
    cases i <;> first | exact rootless.elim | exact this | (rw [SliceGeneratedReserve.leading_eq rootless]; exact this)
  | payment =>
    have := StatementLexLift.stays_nat_iff.mp (LoopPaymentCharges.requests_stays (sc := sc) (sc' := sc)
      (H.free _ (.fixed (by decide))) H.output h)
    cases i <;> first | exact rootless.elim | exact this | (rw [SliceGeneratedReserve.payment_eq rootless]; exact this)

theorem maps_le {F : RawExpr → Except String RawExpr} (keep : Keeps (cost c p sc) F)
    {as bs : List RawExpr} (run : as.mapM F = .ok bs) : costs c p sc bs ≤ costs c p sc as :=
  mapM_potentials _ F keep as bs run

/-- Arguments that the preparer returns cost no more than those it was given. -/
theorem Suits.prepared (H : Suits R c p sc) {as bs : List RawExpr}
    (h : HoistCallTailDecreases.Prepared R as bs) : costs c p sc bs ≤ costs c p sc as :=
  potentials_le _ _ _ fun b hb => by
    rcases h b hb with h | ⟨a, ha, ⟨x, rfl⟩ | h⟩
    · exact cost_le h
    · rw [exprPotential, (scheme_light _ _ p).atom]; exact Nat.zero_le _
    · exact Nat.le_trans (H.output _ _ h) (cost_le ha)

/-- A late copy is free. -/
theorem copy_free {T : RawTy} {x y : String} :
    value (even c p) (.stmt (.declMemory T y (some (.name x)))) sc = 0 := by
  have := capture_le (S := even c p) (sc := sc) (scheme_light _ _ p) (args := [.name x])
    ⟨.name x, T, y, .inl (.head _), .inr (.inl rfl)⟩
  simpa [exprPotentials, exprPotential, (scheme_light _ _ p).atom] using this

/-- Named arguments put in order keep a member of a name. -/
theorem order_member {fs : List (Name × FunDecl)} {n m : String} :
    (RawExpr.field (.name n) m).orderNamed fs = .ok (.field (.name n) m) := by
  obtain ⟨k, fuel⟩ : ∃ k, RawExpr.mapMSlack + (RawExpr.field (.name n) m).fuel = k + 2 :=
    ⟨_, (Nat.sub_add_cancel (by simp only [RawExpr.mapMSlack]; omega)).symm⟩
  unfold RawExpr.orderNamed RawExpr.mapM; rw [fuel, RawExpr.mapMFuel_succ]
  simp only [pure_bind]; rw [RawExpr.mapMFuel_succ]; rfl

/-- What the entry makes of a call statement: a discarded built-in, a rewriting, or itself. -/
theorem routes (e : RawExpr) (as : List RawExpr) :
    (∃ g, entryValue (entryBuiltin C (.call e as)) = .eval [.call g as]) ∨
    entryValue (entryBuiltin C (.call e as)) = .call (.name callValueName) (e :: as) ∨
    entryValue (entryBuiltin C (.call e as)) = .call e as := by
  cases e with
  | name | field b m =>
    try cases b
    all_goals simp only [entryBuiltin]; (try split) <;> simp only [entryValue] <;> (try split) <;> simp
  | _ => exact .inr (.inl rfl)

/-- The call statement of a built-in member costs what the built-in call does. -/
theorem member_value {n m : String} (b : builtinMember n m = true) :
    value (even c p) (.stmt (.call (.field (.name n) m) args)) sc =
      c sc (n ++ "." ++ m) + costs c p sc args := by
  have shape : roots (.call (.field (.name n) m) args) = [.call (n ++ "." ++ m) args] := by
    simp only [roots, b, if_true]
  rw [value, show stmtCount (.call (.field (.name n) m) args) = 0 from rfl, Nat.mul_zero, Nat.add_zero,
    Scheme.weight, RawStmt.flatMapDeep_eq, shape]
  simp only [LoopCodings.peak, RawStmt.exprs, RawStmt.blocks, List.flatMap_nil, List.append_nil, LoopCodings.most,
    Scheme.root, (scheme_call _).2, exprPotential, (scheme_light _ _ p).atom]
  have unary : (even c p sc).w.unary = 0 := by cases p <;> rfl
  have flat (as) : LoopCodings.most (cost c p sc) as = costs c p sc as := by
    induction as <;> simp_all [LoopCodings.most, exprPotentials]
  rw [unary, flat]; show max (max _ _) (max (_ + costs c p sc args) _) = _; omega

variable [FreshNames] {Γ : ECtx}

/-- **The four passes raise no charge.** -/
theorem Suits.passes (H : Suits R c p sc) (C : Contract) (Γ : ECtx) (unc : Bool) :
    (∀ funs, Keeps (cost c p sc) (RawExpr.orderNamed funs)) ∧ Keeps (cost c p sc) (fnPure C Γ) ∧
    Keeps (cost c p sc) (bytesPure C Γ) ∧ Keeps (cost c p sc) (narrowPure C unc Γ) := by
  cases p with
  | leading =>
    have k := TryPushCodings.count_conditions H.free
    exact ⟨fun _ a b h => TryPushCodings.orderNamed_le k _ a b h, fun a b h => TryPushCodings.fnPure_le k a b h,
      fun a b h => TryPushCodings.bytesPure_le k a b h, fun a b h => TryPushCodings.narrowPure_le k a b h⟩
  | payment =>
    open PassPaymentCharges LoopPreparationPeak in
    have w : FreeWrites (c sc) := ⟨fun f h _ => H.free f h⟩
    exact ⟨orderNamed_keep constructors orderTerms, fnPure_keep constructors (byteCasts w) (functionTerms w),
      bytesPure_keep constructors (byteCasts w) (byteTerms w), narrowPure_keep w _⟩

/-- The function-value pass keeps a call of `#callValue`. -/
theorem fnPure_value (run : fnPure C Γ (.call callValueName args) = .ok e) :
    ∃ xs, e = .call callValueName xs := by
  cases args with
  | nil => rw [fnPure_call_nil] at run; cases run; exact ⟨_, rfl⟩
  | cons h as =>
    rw [fnPure_callValue _ _ _ _ _ (by decide)
      (by simp [show encodeBuiltin callValueName = false by decide]) (by decide)] at run
    dsimp only at run
    repeat' first | (cases run; exact ⟨_, rfl⟩) | split at run | obtain ⟨_, _, run⟩ := bind_ok run

/-! ## A named call -/
/-- The requests of `f(args);` that `StatementNamedCallGeneralOrder.Comparisons` compares. -/
inductive NamedSite (C : Contract) (R : RawExpr → RawExpr → Prop) (f : String) (args : List RawExpr)
    (sc : ElabScope) (Γ : ECtx) : Call → Prop
  | discard {e i} : DiscardPrepared C sc Γ f args e → Requests C R e i → NamedSite C R f args sc Γ i
  | builtin {as i} : NamedPrepared C sc Γ f args as → undeclared sc f = true → wholeBuiltin f = true →
      Requests C R (.call f as) i → NamedSite C R f args sc Γ i
  | modular {op a b k i} : NamedPrepared C sc Γ f args [a, b, k] → undeclared sc f = true →
      wholeBuiltin f = false → ModOp.ofName? f = some op → Requests C R (.modular op a b k) i →
      NamedSite C R f args sc Γ i
  | argument {as a i} : NamedPrepared C sc Γ f args as → PreparesArgs sc f → a ∈ as →
      Requests C R a i → NamedSite C R f args sc Γ i
  | lateCopy {as T y x} : NamedPrepared C sc Γ f args as → PreparesArgs sc f →
      C.evalOrder.binaryLeftToRight = true → f = "constructor" ∨ sc.funs.any (·.1 == f) = true →
      NamedSite C R f args sc Γ (.stmt (.declMemory T y (some (.name x))))
  | callRet {as bs t} : NamedPrepared C sc Γ f args as → PreparesArgs sc f →
      (if t = true then f = "constructor" ∧ sc.top = true else f ≠ "constructor") →
      HoistCallTailDecreases.Prepared R as bs → bs.length ≤ as.length →
      NamedSite C R f args sc Γ (.callRet f bs none 256 t t false false)

/-- **The prepared arguments of a named call** cost no more than the source ones. -/
theorem Suits.named (H : Suits R c p sc) {as : List RawExpr} (prep : NamedPrepared C sc Γ f args as) :
    costs c p sc as ≤ costs c p sc args := by
  obtain ⟨ordered, typed, widened, _, h₁, h₂, h₃, h₄⟩ := prep
  obtain ⟨order, fn, bytes, narrow⟩ := H.passes C Γ sc.unchecked
  refine Nat.le_trans (maps_le narrow h₄) (Nat.le_trans (maps_le bytes h₃) (Nat.le_trans ?_ (maps_le (order _) h₁)))
  unfold fnArgs at h₂; split at h₂
  · obtain rfl := eq_of_beq ‹_›; obtain ⟨v, hv, h₂⟩ := bind_ok h₂; obtain ⟨xs, rfl⟩ := fnPure_value hv
    cases h₂; have := fn _ _ hv; rw [costs_call, costs_call] at this; omega
  · exact maps_le fn h₂

/-- **The requests of a prepared argument leave the charge of `f` free**, so they tie only where it
is zero. -/
theorem Suits.argument (H : Suits R c p sc) {as : List RawExpr} {a : RawExpr}
    (prep : NamedPrepared C sc Γ f args as) (m : a ∈ as) (h : Requests C R a i) :
    value (even c p) i sc + c sc f ≤ value (even c p) (.stmt (.call (.name f) args)) sc := by
  have := H.request h; have := H.named prep; have := cost_le (c := c) (p := p) (sc := sc) m
  rw [statement_value]; omega

/-- **No request of a named call statement costs more than it**, at any name. -/
theorem Suits.named_le (H : Suits R c p sc) (h : NamedSite C R f args sc Γ i) :
    value (even c p) i sc ≤ value (even c p) (.stmt (.call (.name f) args)) sc := by
  cases h with
  | discard prep r =>
    obtain ⟨_, _, _, _, h₁, h₂, h₃, h₄⟩ := prep; obtain ⟨order, fn, bytes, narrow⟩ := H.passes C Γ sc.unchecked
    have := H.request r; have := narrow _ _ h₄; have := bytes _ _ h₃; have := fn _ _ h₂
    have := maps_le (order _) h₁; rw [costs_call] at *; rw [statement_value]; omega
  | builtin prep _ _ r =>
    have := H.request r; have := H.named prep; rw [costs_call] at *; rw [statement_value]; omega
  | modular prep _ _ _ r =>
    cases r with
    | operand m r => exact Nat.le_trans (Nat.le_add_right _ _) (H.argument prep m r)
    | generated g => cases g
  | argument prep _ m r => exact Nat.le_trans (Nat.le_add_right _ _) (H.argument prep m r)
  | lateCopy => rw [copy_free]; exact Nat.zero_le _
  | callRet prep _ _ q =>
    have := H.prepared q; have := H.named prep; rw [callRet_value, statement_value]; omega

/-! ## A callee that is not a name -/
/-- The callees that the entry rewrites, and the built-in members. -/
def Computed (e : RawExpr) : Prop := (∀ x, e ≠ .name x) ∧
  ∀ b m, e = .field b m → ["push", "pop", "transfer"].contains m = false

/-- **What the entry makes of a call statement costs no more than it.** -/
theorem Suits.routed (H : Suits R c p sc) (h : Computed e) {e' : RawExpr} {args' : List RawExpr}
    (he : e.orderNamed sc.funs = .ok e') (ha : args.mapM (RawExpr.orderNamed sc.funs) = .ok args') :
    (∀ as, entryValue (entryBuiltin C (.call e' args')) = .eval as →
      costs c p sc as ≤ value (even c p) (.stmt (.call e args)) sc) ∧
    ∀ as, entryValue (entryBuiltin C (.call e' args')) = .call (.name callValueName) as →
      c sc callValueName + costs c p sc as ≤ value (even c p) (.stmt (.call e args)) sc := by
  have order := (H.passes C [] false).1 sc.funs; have first := maps_le order ha
  have ordered : cost c p sc e' ≤ cost c p sc e := order _ _ he
  have cons (a as) : costs c p sc (a :: as) = max (cost c p sc a) (costs c p sc as) := rfl
  by_cases b : ∃ n m, e = .field (.name n) m ∧ builtinMember n m = true
  · obtain ⟨n, m, rfl, b⟩ := b
    rw [order_member] at he; cases he; simp only [entryBuiltin, b, if_true, entryValue, member_value b]
    exact ⟨fun _ h => by cases h; rw [cons, costs_call, show costs c p sc [] = 0 from rfl]; omega, nofun⟩
  · rw [← rewrite_eq (scheme_light _ _ p) h.1 h.2 fun n m h =>
      Bool.eq_false_iff.mpr fun h' => b ⟨n, m, h, h'⟩, statement_value, cons]
    rcases routes (C := C) e' args' with ⟨g, eq⟩ | eq | eq <;> rw [eq] <;> refine ⟨fun _ h => ?_, fun _ h => ?_⟩ <;>
      cases h
    · have := H.top g; rw [cons, costs_call, show costs c p sc [] = 0 from rfl]; omega
    all_goals (try rw [cons]); omega

/-- **What a computed callee is charged for**: its call statement costs at least what the passes leave
of a built-in member, and of the call of `#callValue`. -/
theorem Suits.computed (H : Suits R c p sc) (h : Computed e) {es : List RawExpr} :
    (∀ as, PreparedCall C sc Γ (.call e args) (.eval as) (.eval es) →
      costs c p sc es ≤ value (even c p) (.stmt (.call e args)) sc) ∧
    ∀ as, PreparedCall C sc Γ (.call e args) (.call (.name callValueName) as)
      (.call (.name callValueName) es) →
      c sc callValueName + costs c p sc es ≤ value (even c p) (.stmt (.call e args)) sc := by
  obtain ⟨-, fn, bytes, narrow⟩ := H.passes C Γ sc.unchecked
  constructor <;> rintro as ⟨_, _, _, _, _, _, h₁, path, h₂, h₃, h₄⟩ <;>
    obtain ⟨e', he, h₁⟩ := bind_ok h₁ <;> obtain ⟨args', ha, h₁⟩ := bind_ok h₁ <;> cases h₁
  · obtain ⟨h₂, _⟩ := lift_ok (sc := sc) h₂
    obtain ⟨_, k₂, eq⟩ := bind_ok h₂; cases eq; obtain ⟨_, h₃, eq⟩ := bind_ok h₃; cases eq
    obtain ⟨_, k₃, eq⟩ := bind_ok h₃; cases eq; obtain ⟨_, k₄, eq⟩ := bind_ok h₄; cases eq
    exact Nat.le_trans (maps_le narrow k₄) (Nat.le_trans (maps_le bytes k₃)
      (Nat.le_trans (maps_le fn k₂) ((H.routed h he ha).1 _ path)))
  · refine Nat.le_trans (Nat.add_le_add_left ?_ _) ((H.routed h he ha).2 _ path)
    unfold entryFn at h₂; simp only [beq_self_eq_true, if_true] at h₂
    change ((ElabM.lift (fnPure C Γ (.call callValueName as)) >>= fun v =>
      match v with
      | .call _ xs => pure (.call (.name callValueName) xs)
      | _ => pure (.call (.name callValueName) as)) : ElabM RawStmt) sc _ _ = _ at h₂
    cases hv : fnPure C Γ (.call callValueName as) with
    | error _ => rw [hv] at h₂; cases h₂
    | ok v =>
      obtain ⟨xs, rfl⟩ := fnPure_value hv
      have typed := fn _ _ hv
      rw [costs_call, costs_call] at typed
      rw [hv] at h₂; cases h₂; obtain ⟨_, h₃, eq⟩ := bind_ok h₃; cases eq
      simp only [RawStmt.mapExprsM, (bytesPure_other C Γ).2.1, pure_bind] at h₃
      obtain ⟨_, k₃, eq⟩ := bind_ok h₃; cases eq
      simp only [RawStmt.mapExprsM, (narrowPure_other C _ Γ).2.1, pure_bind] at h₄
      obtain ⟨_, k₄, eq⟩ := bind_ok h₄; cases eq
      exact Nat.le_trans (maps_le narrow k₄) (Nat.le_trans (maps_le bytes k₃) (Nat.le_of_add_le_add_left typed))

/-! ## The fields at the rank -/
variable {U : Part → ElabScope → String → Nat} {q : Call → ElabScope → Nat} {j : Call} {st : ECtx × Nat} {memo : CallMemo}

/-- **The rank**: the leading charges, the payment charges, then a last component `q`. -/
abbrev rank (U : Part → ElabScope → String → Nat) (q : Call → ElabScope → Nat) :
    Call → ElabScope → (Nat × Nat) × Nat :=
  StatementLexLift.pair (StatementLexLift.pair (value (even (U .leading) .leading))
    (value (even (U .payment) .payment))) q

/-- Neither of the first two components separates `i` from `j`. -/
def Tie (U : Part → ElabScope → String → Nat) (i j : Call) (sc : ElabScope) : Prop :=
  value (even (U .leading) .leading) i sc = value (even (U .leading) .leading) j sc ∧
    value (even (U .payment) .payment) i sc = value (even (U .payment) .payment) j sc

omit [FreshNames] in
theorem rank_iff (low : ∀ p, value (even (U p) p) i sc ≤ value (even (U p) p) j sc) :
    WellFoundedRelation.rel (rank U q i sc) (rank U q j sc) ↔ (Tie U i j sc → q i sc < q j sc) := by
  have := low .leading; have := low .payment
  change Prod.Lex (Prod.Lex _ _) _ _ _ ↔ _
  simp only [Prod.lex_def, Tie, Prod.mk.injEq]
  change ((value _ i sc < value _ j sc ∨ _ ∧ value _ i sc < value _ j sc) ∨ _ ∧ q i sc < q j sc) ↔ _
  omega

/-- What is left for `q`: to drop from `s` to the requests of `P` that tie with it. -/
abbrev Drops (U : Part → ElabScope → String → Nat) (q : Call → ElabScope → Nat) (s : RawStmt)
    (sc : ElabScope) (P : Call → Prop) : Prop := ∀ i, P i → Tie U i (.stmt s) sc → q i sc < q (.stmt s) sc

/-- **`StatementFamilies.callName`, at one scope and state.** -/
theorem callName (H : ∀ p, Suits R (U p) p sc) (out : AnyHoistV2.WithinV2 C R (rank U q))
    (last : Drops U q (.call (.name f) args) sc (NamedSite C R f args sc st.1)) :
    StmtArmConditional.StmtSelectedDecreasesAt C (rank U q) (.call (.name f) args) sc st memo :=
  have b := fun i h => (rank_iff fun p => (H p).named_le h).mpr (last i h)
  StatementNamedCallGeneralOrder.callName out f args sc st memo
    ⟨fun _ h _ r => b _ (.discard h r), fun _ h u w _ r => b _ (.builtin h u w r),
      fun _ _ _ _ h u w o _ r => b _ (.modular h u w o r), fun _ h g _ m _ r => b _ (.argument h g m r),
      fun _ h g o d _ _ _ => b _ (.lateCopy h g o d), fun _ h g n _ q l => b _ (.callRet h g n q l),
      fun _ h g n t _ q l => by subst n; exact b _ (.callRet h g ⟨rfl, t⟩ q l)⟩

/-- **What is left for `q` at a callee that is not a name**: the discarded built-in member, and the
`.callRet` of `#callValue`. -/
structure Last (C : Contract) (R : RawExpr → RawExpr → Prop) (U : Part → ElabScope → String → Nat)
    (q : Call → ElabScope → Nat) (s : RawStmt) (sc : ElabScope) (Γ : ECtx) : Prop where
  member : ∀ es es', PreparedCall C sc Γ s (.eval es) (.eval es') → ∀ a ∈ es',
    Drops U q s sc (Requests C R a)
  result : ∀ as as', PreparedCall C sc Γ s (.call (.name callValueName) as)
    (.call (.name callValueName) as') → ∀ bs, HoistCallTailDecreases.Prepared R as' bs →
    Drops U q s sc (· = .callRet callValueName bs none 256 false false false false)

/-- The comparisons of a callee that is not a name, where the first component charges `#callValue`. -/
theorem computed (H : ∀ p, Suits R (U p) p sc) (pos : 0 < U .leading sc callValueName)
    (out : AnyHoistV2.WithinV2 C R (rank U q)) (h : Computed e) (last : Last C R U q (.call e args) sc Γ) :
    StatementComputedCallGeneralOrder.Comparisons C R (rank U q) (.call e args) sc Γ where
  builtin _ _ prep a m i r _ _ _ _ _ := (rank_iff fun p => Nat.le_trans ((H p).request r)
    (Nat.le_trans (cost_le m) (((H p).computed h).1 _ prep))).mpr (last.member _ _ prep a m i r)
  argument _ _ prep a m i r _ _ _ _ _ :=
    have low p : value (even (U p) p) i sc + U p sc callValueName ≤ value (even (U p) p) (.stmt (.call e args)) sc :=
      Nat.le_trans (by have := (H p).request r; have := cost_le (c := U p) (p := p) (sc := sc) m; omega)
        (((H p).computed h).2 _ prep)
    (rank_iff fun p => Nat.le_trans (Nat.le_add_right _ _) (low p)).mpr fun tie =>
      absurd (low .leading) (by rw [tie.1]; omega)
  lateCopy _ _ prep _ _ _ _ _ _ _ _ := (rank_iff fun p => by rw [copy_free]; exact Nat.zero_le _).mpr fun tie =>
    absurd (((H .leading).computed h).2 _ prep) (by rw [← tie.1, copy_free]; omega)
  dispatch _ _ prep _ _ _ _ _ _ run := by
    have q := HoistCallTailDecreases.prepared_of_outputs
      (fun e sc st m o st' m' run => out e sc o ⟨st, m, st', m', run⟩) _ _ _ _ _ _ _ _ _ run
    exact (rank_iff fun p => by
      rw [callRet_value]; exact Nat.le_trans (Nat.add_le_add_left ((H p).prepared q) _)
        (((H p).computed h).2 _ prep)).mpr (last.result _ _ prep _ q _ rfl)

/-- **`StatementFamilies.callMember`**, likewise. -/
theorem callMember {b : RawExpr} {m : String} (push : m ≠ "push") (pop : m ≠ "pop")
    (transfer : m ≠ "transfer") (H : ∀ p, Suits R (U p) p sc) (pos : 0 < U .leading sc callValueName)
    (out : AnyHoistV2.WithinV2 C R (rank U q)) (last : Last C R U q (.call (.field b m) args) sc st.1) :
    StmtArmConditional.StmtSelectedDecreasesAt C (rank U q) (.call (.field b m) args) sc st memo :=
  StatementComputedCallGeneralOrder.callMember b m args push pop transfer sc st memo out <|
    computed H pos out ⟨nofun, fun _ _ h => by cases h; simp [push, pop, transfer]⟩ last

/-- **`StatementFamilies.callValue`**, likewise. -/
theorem callValue (name : ∀ x, e ≠ .name x) (member : ∀ b m, e ≠ .field b m)
    (H : ∀ p, Suits R (U p) p sc) (pos : 0 < U .leading sc callValueName)
    (out : AnyHoistV2.WithinV2 C R (rank U q)) (last : Last C R U q (.call e args) sc st.1) :
    StmtArmConditional.StmtSelectedDecreasesAt C (rank U q) (.call e args) sc st memo :=
  StatementComputedCallGeneralOrder.callValue e args name member sc st memo out <|
    computed H pos out ⟨name, fun b m h => absurd h (member b m)⟩ last

/-! ## The last component `refined C` -/
section Refined
open RankPotential FreshCallValue RefinedPotential omit [FreshNames]

/-- **What a named call statement pays for** at `refined C`: two more than its arguments weigh. -/
theorem refined_below (low : potential C i sc ≤ 2 + weights C args) :
    refined C i sc < refined C (.stmt (.call (.name f) args)) sc := by
  by_cases h : f = callValueName ∧ Undeclared sc
  · obtain ⟨rfl, h⟩ := h
    refine (self_pays h (as := args) ?_).2 _ rfl
    have := unit_le_reserve (C := C) callValueName args.length; have := sixteen_le_unit (C := C)
    simp only [callCost, call_weight, ne_eq, not_true, false_and, if_false]; omega
  · refine transfer (fun ⟨u, as, hs⟩ => ?_) ?_
    · rcases hs with hs | ⟨s, hs, self⟩ <;> cases hs
      simp only [selfCall?] at self; split at self <;> first | exact h ⟨‹_›, u⟩ | cases self
    · refine Nat.lt_of_le_of_lt (Nat.le_trans low ?_) (charge_lt_stmtCost (s := .call (.name f) args)
        (e := .call f args) (List.mem_cons_self ..))
      have := unit_le_reserve (C := C) f args.length; have := sixteen_le_unit (C := C)
      simp only [direct, RankPotential.charge, root, if_true]; repeat' split
      all_goals (try rw [call_weight]); omega

/-- **An argument of a named call and a late copy drop at `refined C`**, whatever ties before, if the
passes make no argument heavier and outputs are `Within`. -/
theorem refined_argument {as : List RawExpr} {a : RawExpr} (within : ∀ a b, R a b → Within C a b)
    (light : weights C as ≤ weights C args) (m : a ∈ as) :
    (Requests C R a i → refined C i sc < refined C (.stmt (.call (.name f) args)) sc) ∧
    ∀ T x y, refined C (.stmt (.declMemory T y (some (.name x)))) sc <
      refined C (.stmt (.call (.name f) args)) sc := by
  refine ⟨fun h => refined_below ?_, fun T x y => refined_below (Nat.le_add_right 2 _)⟩
  have := (ReceiverPush.request_cost (sc := sc) (TailLexLift.requests_mono within h)).1
  have := hoistCost_le (C := C) a; have := weight_le_weights (C := C) m; omega

/-- A request of the first hoist is reached whatever follows. -/
theorem reached_bind {β γ : Type} {k : DecodeKnot C} {F : DecodeKnot C → ElabM β} {G : β → ElabM γ}
    {site : DecodeSite} (h : DecodeReached k F sc st memo site) :
    StmtTraceExistence.DecodeReachedV2 k (fun K => F K >>= G) sc st memo site := by
  obtain ⟨sites, trace, m⟩ := h
  cases run : F k sc st memo with
  | error => exact ⟨_, .bindError (.ofV1 trace) run, m⟩
  | ok v => exact ⟨_, .bindOk (.ofV1 trace) run (.ofV1 (.constant (G v.1.1) _ _ _)), List.mem_append_left _ m⟩
end Refined

/-- **The entry charges**: `leadV2` and the sliced payment, at least 1 and 3 at the names of `Raised`. -/
noncomputable abbrev entry : Part → ElabScope → String → Nat
  | .leading, sc => charge (Raised sc) 1 (DecodeDeclaredSlice.leadV2 sc)
  | .payment, sc => charge (Raised sc) 3 (sliced hoistWeights.call)

/-- The schemes are those of `RaisedEntry.entry`. -/
example : even (entry .leading) .leading sc = RaisedEntry.entry 1 DecodeDeclaredSlice.leadV2 .leading sc ∧
    even (entry .payment) .payment sc = RaisedEntry.payment sc := ⟨rfl, rfl⟩

omit [FreshNames] in
/-- **They meet the conditions**, if outputs keep both. -/
theorem entry_suits (p : Part) (out : ∀ a a', R a a' → cost (entry p) p sc a' ≤ cost (entry p) p sc a) :
    Suits R (entry p) p sc := by
  have top {r : Nat} {u : String → Nat} (low : ∀ g, u g ≤ r) (f) :
      charge (Raised sc) r u f ≤ charge (Raised sc) r u callValueName := by
    have := (DispatchReserve.charge_le (K := Raised sc) (r := r) u f).2; have := low f
    rw [show charge (Raised sc) r u callValueName = max (u callValueName) r from if_pos (.inl rfl)]; omega
  cases p with
  | leading =>
    refine ⟨fun f h => (if_neg (RaisedEntry.raised_written h)).trans ?_, top (DecodeDeclaredSlice.leadV2_le_one sc), out⟩
    have uncoded : f ∉ CallCodings.coders := PassCodings.coding_unwritten h
    exact (DecodeDeclaredSlice.leadV2_other fun hf => uncoded
      ((by decide : ∀ g ∈ ["abi.decode", abiDecodeName, "#sliceDecode"], g ∈ CallCodings.coders) f hf)).trans
      (LeadingCount.lead_other uncoded)
  | payment =>
    refine ⟨fun f h => (if_neg (RaisedEntry.raised_written h)).trans ?_, top fun f => (charges_low (sc := sc) f).2, out⟩
    by_cases lit : f = bytesLitName; subst lit; decide
    exact PassPaymentCharges.sliced_free.free f h lit

/-- **`abi.encode();`**: the entry reads this member as a discarded built-in call. Its hoist ties in
both components, and `refined C` rises, since the statement is not charged for the call. So the
comparison `builtin` of `StatementComputedCallGeneralOrder` fails here, for any two charges. -/
theorem member_fails {U : Part → ElabScope → String → Nat} :
    ¬ StatementComputedCallGeneralOrder.Comparisons C R (rank U (FreshCallValue.refined C))
      (.call (.field (.name "abi") "encode") []) sc Γ := fun b => by
  have prep : PreparedCall C sc Γ (.call (.field (.name "abi") "encode") [])
      (.eval [.call "abi.encode" []]) (.eval [.call "abi.encode" []]) := by
    refine ⟨.call (.field (.name "abi") "encode") [], .eval [.call "abi.encode" []],
      .eval [.call "abi.encode" []], 0, {}, {}, rfl, rfl, ?_, ?_, ?_⟩
    · simp only [entryFn, RawStmt.mapExprsM, List.mapM_cons, List.mapM_nil, fnPure_call_nil]; rfl
    · have plain (h) := PassCodings.coding_unwritten (.primitive h) (by decide : "abi.encode" ∈ CallCodings.coders)
      have plain := And.intro (Option.not_isSome_iff_eq_none.mp fun h => plain (.inl h))
        (Option.not_isSome_iff_eq_none.mp fun h => plain (.inr (.inl h)))
      simp [bytesStmt, RawStmt.mapExprsM, bytesPure, plain, show dynBytesTy "abi.encode" = false by decide,
        show "abi.encode".startsWith "#bytesPrefix" = false from
          (Correctness.Lowering.Total.FunctionTypeParserLaws.startsWith_lit _ _).trans (by decide)]
      repeat' (first | rfl | split)
    · simp only [RawStmt.mapExprsM, List.mapM_cons, List.mapM_nil, narrowPure_call]; rfl
  have low := b.builtin _ _ prep _ (.head _) _ (.call _ _) (Γ, 0) {} (Γ, 0) {} (by
    show StmtTraceExistence.DecodeReachedV2 _
      (fun K => eagerArgsWith C (callBodyRec C K).hoist [.call "abi.encode" []] true) _ _ _ _
    unfold eagerArgsWith; simp only [List.zipIdx_cons, List.zipIdx_nil, List.forIn_cons, List.forIn_nil, bind_assoc]
    refine reached_bind (F := fun K => (callBodyRec C K).hoist (.call "abi.encode" [])) (G := ?_) ?_
    exact ⟨_, DecodeTrace.call (C := C) (.hoist (.call "abi.encode" [])) sc (Γ, 0) {}, .head _⟩)
  have tie (c : ElabScope → String → Nat) (p : Part) : value (even c p) (.hoist (.call "abi.encode" [])) sc =
      value (even c p) (.stmt (.call (.field (.name "abi") "encode") [])) sc :=
    costs_call.trans (member_value (n := "abi") (m := "encode") (by decide)).symm
  have low := (rank_iff fun p => Nat.le_of_eq (tie (U p) p)).mp low ⟨tie .., tie ..⟩
  have := RankPotential.unit_le_reserve (C := C) "abi.encode" 0; have := RankPotential.sixteen_le_unit (C := C)
  open RankPotential in
  simp [FreshCallValue.refined, FreshCallValue.selfCall?, hoistCost, stmtCost, own, charges, nested, statementCallExprs,
    RawStmt.exprs, RankPotential.charge, direct, weight, weights, callValueName, RawExpr.bytesLit?] at low
  rw [if_neg (by decide)] at low; omega

/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementCalls.callName' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms callName
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementCalls.callMember' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms callMember
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementCalls.callValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms callValue
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementCalls.member_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms member_fails
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementCalls.refined_argument' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms refined_argument
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementCalls.entry_suits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms entry_suits
end Solidity.ElabKnotLaws.RankClosed.EntryStatementCalls

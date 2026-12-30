import Solidity.Correctness.Elab.KnotStable.RankClosed.DecodeDeclaredSlice
import Solidity.Correctness.Elab.KnotStable.RankClosed.RefinedPotential
import Solidity.Correctness.Elab.KnotStable.RankClosed.SliceGeneratedReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementCasesV2
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementNamedCallGeneralOrder
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementComputedCallGeneralOrder

/-! # Call statements where a head costs what its call costs -/
namespace Solidity.ElabKnotLaws.RankClosed.EntryStatementCalls
open Semantics ElabV2 ElabV3 ElabAgree ElabAgree.StmtDecreases
open ElabAgree.HoistCallTailDecreases (Requests powerBlock)
open DispatchReserve
open LoopPreparationPeak (Keeps)
open ElabLoopMeasure (stmtCount)
open SlicePayment (sliced)
open LoopPayment (hoistWeights)
open TryPushCodings (Written)
open StatementNamedCallGeneralOrder (NamedPrepared DiscardPrepared PreparesArgs undeclared wholeBuiltin
  fnArgs discardedBuiltin)
open StatementComputedCallGeneralOrder (PreparedCall)

variable {c d : ElabScope → String → Nat} {p : Part} {sc : ElabScope} {f : String}
  {args : List RawExpr} {e : RawExpr} {C : Contract} {R : RawExpr → RawExpr → Prop} {i : Call}

/-! ## The scheme and its conditions -/

/-- **A scheme where a head costs what its call costs**, for any charges of names. -/
abbrev even (c : ElabScope → String → Nat) (p : Part) (sc : ElabScope) : Scheme :=
  scheme (c sc) (c sc) p

/-- What the scheme charges an expression, and a list of them. -/
abbrev cost (c : ElabScope → String → Nat) (p : Part) (sc : ElabScope) : RawExpr → Nat :=
  exprPotential (even c p sc).w
abbrev costs (c : ElabScope → String → Nat) (p : Part) (sc : ElabScope) : List RawExpr → Nat :=
  exprPotentials (even c p sc).w

/-- **The conditions**: the names that the passes write are free, and outputs keep the charge. -/
structure Suits (R : RawExpr → RawExpr → Prop) (c : ElabScope → String → Nat) (p : Part)
    (sc : ElabScope) : Prop where
  free : ∀ f, Written f → c sc f = 0
  output : ∀ a a', R a a' → cost c p sc a' ≤ cost c p sc a

theorem cost_le {a : RawExpr} (m : a ∈ args) : cost c p sc a ≤ costs c p sc args := argument_le _ m

theorem costs_call : cost c p sc (.call f args) = c sc f + costs c p sc args := by
  rw [cost, exprPotential, (scheme_call f).1]

/-- **The hoist of a call, its `.callRet` and its call statement cost the same.** -/
theorem call_ties {res : Option (Var × PrimTy)} {w : Nat} {t c₀ rn sf : Bool} :
    value (even c p) (.stmt (.call (.name f) args)) sc = c sc f + costs c p sc args ∧
    value (even c p) (.callRet f args res w t c₀ rn sf) sc = c sc f + costs c p sc args ∧
    value (even c p) (.hoist (.call f args)) sc = c sc f + costs c p sc args := by
  refine ⟨?_, by rw [value, (scheme_call f).2], costs_call⟩
  rw [call_statement, (scheme_light _ _ p).atom, (scheme_call f).2, Nat.zero_max]

theorem Suits.request (H : Suits R c p sc) (h : Requests C R e i) :
    value (even c p) i sc ≤ cost c p sc e := by
  have rootless : (∀ s, i = .stmt s → s.flatMapDeep roots = []) ∧
      ∀ f as r w t c n x, i ≠ .callRet f as r w t c n x := by
    clear H
    induction h with
    | call | named => exact ⟨nofun, nofun⟩
    | operand _ _ ih => exact ih
    | generated g =>
      refine ⟨fun s eq => ?_, nofun⟩
      cases eq
      cases g with
      | assign | opAssign => simp [RawStmt.flatMapDeep_eq, roots, RawStmt.blocks]
      | power _ _ _ _ _ hs | shortCircuit _ _ _ hs | ternary _ _ _ hs =>
        simp only [powerBlock, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl | rfl <;> simp [RawStmt.flatMapDeep_eq, roots, RawStmt.blocks]
  have asked := fun (q : p = .leading) => TryPushCodings.requests_le (TryPushCodings.count_conditions H.free)
    (by subst q; exact H.output) h
  have paid := fun (q : p = .payment) => StatementLexLift.stays_nat_iff.mp (LoopPaymentCharges.requests_stays
    (sc := sc) (sc' := sc) (H.free _ (.fixed (by decide))) (by subst q; exact H.output) h)
  cases i with
  | callRet => exact (rootless.2 _ _ _ _ _ _ _ _ rfl).elim
  | hoist => cases p <;> first | exact asked rfl | exact paid rfl
  | stmt s =>
    cases p
    · exact Nat.le_trans (Nat.le_of_eq (SliceGeneratedReserve.payment_eq (rootless.1 s rfl))) (paid rfl)
    · exact Nat.le_trans (Nat.le_of_eq (SliceGeneratedReserve.leading_eq (rootless.1 s rfl))) (asked rfl)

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

omit [FreshNames] in
theorem maps_le {F : RawExpr → Except String RawExpr} (keep : Keeps (cost c p sc) F)
    {as bs : List RawExpr} (run : as.mapM F = .ok bs) : costs c p sc bs ≤ costs c p sc as :=
  mapM_potentials _ F keep as bs run

omit [FreshNames] in
/-- Arguments that the preparer returns cost no more than those it was given. -/
theorem Suits.prepared (H : Suits R c p sc) {as bs : List RawExpr}
    (h : HoistCallTailDecreases.Prepared R as bs) : costs c p sc bs ≤ costs c p sc as :=
  potentials_le _ _ _ fun b hb => by
    rcases h b hb with h | ⟨a, ha, ⟨x, rfl⟩ | h⟩
    · exact argument_le _ h
    · rw [exprPotential, (scheme_light _ _ p).atom]; exact Nat.zero_le _
    · exact Nat.le_trans (H.output _ _ h) (argument_le _ ha)

/-- The function-value pass keeps a call of `#callValue`. -/
theorem fnPure_value (run : fnPure C Γ (.call callValueName args) = .ok e) :
    ∃ xs, e = .call callValueName xs := by
  cases args with
  | nil => rw [fnPure_call_nil] at run; cases run; exact ⟨_, rfl⟩
  | cons h as =>
    rw [fnPure_callValue _ _ _ _ _ (by decide)
      (by simp [show encodeBuiltin callValueName = false by decide]) (by decide)] at run
    dsimp only at run
    repeat' first
      | (cases run; exact ⟨_, rfl⟩)
      | split at run
      | obtain ⟨_, _, run⟩ := bind_ok run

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
  | ordinary {as bs} : NamedPrepared C sc Γ f args as → PreparesArgs sc f → f ≠ "constructor" →
      HoistCallTailDecreases.Prepared R as bs → bs.length ≤ as.length →
      NamedSite C R f args sc Γ (.callRet f bs none 256 false false false false)
  | constructor {as bs} : NamedPrepared C sc Γ f args as → PreparesArgs sc f → f = "constructor" →
      sc.top = true → HoistCallTailDecreases.Prepared R as bs → bs.length ≤ as.length →
      NamedSite C R f args sc Γ (.callRet f bs none 256 true true false false)

theorem named_sites {α : Type} [WellFoundedRelation α] {p : Call → ElabScope → α} :
    StatementNamedCallGeneralOrder.Comparisons C R p f args sc Γ ↔ ∀ i, NamedSite C R f args sc Γ i →
      WellFoundedRelation.rel (p i sc) (p (.stmt (.call (.name f) args)) sc) where
  mp b i h := by
    cases h with
    | discard h r => exact b.discard _ h _ r
    | builtin h u w r => exact b.builtin _ h u w _ r
    | modular h u w o r => exact b.modular _ _ _ _ h u w o _ r
    | argument h g m r => exact b.argument _ h g _ m _ r
    | lateCopy h g o d => exact b.lateCopy _ h g o d _ _ _
    | ordinary h g n q l => exact b.ordinary _ h g n _ q l
    | constructor h g n t q l => subst n; exact b.constructor _ h g rfl t _ q l
  mpr b :=
    { discard := fun _ h _ r => b _ (.discard h r)
      builtin := fun _ h u w _ r => b _ (.builtin h u w r)
      modular := fun _ _ _ _ h u w o _ r => b _ (.modular h u w o r)
      argument := fun _ h g _ m _ r => b _ (.argument h g m r)
      lateCopy := fun _ h g o d _ _ _ => b _ (.lateCopy h g o d)
      ordinary := fun _ h g n _ q l => b _ (.ordinary h g n q l)
      constructor := fun _ h g n t _ q l => by subst n; exact b _ (.constructor h g rfl t q l) }

/-- **The prepared arguments of a named call** cost no more than the source ones. -/
theorem Suits.named (H : Suits R c p sc) {as : List RawExpr} (prep : NamedPrepared C sc Γ f args as) :
    costs c p sc as ≤ costs c p sc args := by
  obtain ⟨ordered, typed, widened, _, h₁, h₂, h₃, h₄⟩ := prep
  obtain ⟨order, fn, bytes, narrow⟩ := H.passes C Γ sc.unchecked
  refine Nat.le_trans (maps_le narrow h₄) (Nat.le_trans (maps_le bytes h₃) (Nat.le_trans ?_ (maps_le (order _) h₁)))
  unfold fnArgs at h₂
  split at h₂
  · obtain rfl := eq_of_beq ‹_›
    obtain ⟨v, hv, h₂⟩ := bind_ok h₂
    obtain ⟨xs, rfl⟩ := fnPure_value hv
    cases h₂
    have := fn _ _ hv
    rw [costs_call, costs_call] at this; omega
  · exact maps_le fn h₂

omit [FreshNames] in
/-- The operands of a modular operation make its requests. -/
theorem modular_operand {op : ModOp} {a b k : RawExpr} (h : Requests C R (.modular op a b k) i) :
    ∃ x ∈ [a, b, k], Requests C R x i := by
  cases h with
  | operand m h => exact ⟨_, m, h⟩
  | generated g => cases g

omit [FreshNames] in
/-- A late copy is free. -/
theorem copy_free {T : RawTy} {x y : String} :
    value (even c p) (.stmt (.declMemory T y (some (.name x)))) sc = 0 := by
  have := capture_le (S := even c p) (sc := sc) (scheme_light _ _ p) (args := [.name x])
    ⟨.name x, T, y, .inl (.head _), .inr (.inl rfl)⟩
  simpa [exprPotentials, exprPotential, (scheme_light _ _ p).atom] using this

/-- **The requests of a prepared argument leave the charge of `f` free**, so they tie only where it
is zero. -/
theorem Suits.argument (H : Suits R c p sc) {as : List RawExpr} {a : RawExpr}
    (prep : NamedPrepared C sc Γ f args as) (m : a ∈ as) (h : Requests C R a i) :
    value (even c p) i sc + c sc f ≤ value (even c p) (.stmt (.call (.name f) args)) sc := by
  have := H.request h; have := H.named prep; have := cost_le (c := c) (p := p) (sc := sc) m
  rw [call_ties (res := none) (w := 0) (t := false) (c₀ := false) (rn := false) (sf := false) |>.1]
  omega

/-- **No request of a named call statement costs more than it**, at any name. -/
theorem Suits.named_le (H : Suits R c p sc) (h : NamedSite C R f args sc Γ i) :
    value (even c p) i sc ≤ value (even c p) (.stmt (.call (.name f) args)) sc := by
  have ret {bs : List RawExpr} (t c₀ : Bool) :=
    call_ties (c := c) (p := p) (sc := sc) (f := f) (args := bs) (res := none) (w := 256) (t := t) (c₀ := c₀)
      (rn := false) (sf := false)
  cases h with
  | discard prep r =>
    obtain ⟨_, _, _, _, h₁, h₂, h₃, h₄⟩ := prep
    obtain ⟨order, fn, bytes, narrow⟩ := H.passes C Γ sc.unchecked
    have := H.request r; have := narrow _ _ h₄; have := bytes _ _ h₃; have := fn _ _ h₂
    have := maps_le (order _) h₁
    rw [costs_call] at *; rw [(ret false false).1]; omega
  | builtin prep _ _ r =>
    have := H.request r; have := H.named prep
    rw [costs_call] at *; rw [(ret false false).1]; omega
  | modular prep _ _ _ r =>
    obtain ⟨_, m, r⟩ := modular_operand r
    exact Nat.le_trans (Nat.le_add_right _ _) (H.argument prep m r)
  | argument prep _ m r => exact Nat.le_trans (Nat.le_add_right _ _) (H.argument prep m r)
  | lateCopy => rw [copy_free]; exact Nat.zero_le _
  | ordinary prep _ _ q | constructor prep _ _ _ q =>
    have := H.prepared q; have := H.named prep
    rw [(ret _ _).2.1, (ret false false).1]; omega

/-! ## A callee that is not a name -/

/-- The requests of `s` that `StatementComputedCallGeneralOrder.Comparisons` compares, at the knot
`k`: those that the discarding of a built-in member, or the preparer of `#callValue`, reaches. -/
inductive ComputedSite (C : Contract) (R : RawExpr → RawExpr → Prop) (k : DecodeKnot C) (s : RawStmt)
    (sc : ElabScope) (Γ : ECtx) : Call → Prop
  | builtin {es es' e i st memo next nextMemo} : PreparedCall C sc Γ s (.eval es) (.eval es') → e ∈ es' →
      Requests C R e i → StmtTraceExistence.DecodeReachedV2 k (fun K =>
        eagerArgsWith C (callBodyRec C K).hoist es' true) sc st memo ⟨i, sc, next, nextMemo⟩ →
      ComputedSite C R k s sc Γ i
  | argument {as as' e i st memo next nextMemo} : PreparedCall C sc Γ s (.call (.name callValueName) as)
      (.call (.name callValueName) as') → e ∈ as' → Requests C R e i → DecodeReached k (fun K =>
        (callBodyRec C K).hoistCallArgs callValueName as') sc st memo ⟨i, sc, next, nextMemo⟩ →
      ComputedSite C R k s sc Γ i
  | lateCopy {as as' T y x st memo next nextMemo} : PreparedCall C sc Γ s
      (.call (.name callValueName) as) (.call (.name callValueName) as') → DecodeReached k (fun K =>
        (callBodyRec C K).hoistCallArgs callValueName as') sc st memo
          ⟨.stmt (.declMemory T y (some (.name x))), sc, next, nextMemo⟩ →
      ComputedSite C R k s sc Γ (.stmt (.declMemory T y (some (.name x))))
  | dispatch {as as' st memo P actual next nextMemo} : PreparedCall C sc Γ s
      (.call (.name callValueName) as) (.call (.name callValueName) as') →
      (callBodyRec C k).hoistCallArgs callValueName as' sc st memo =
        .ok (((P, actual), next), nextMemo) →
      ComputedSite C R k s sc Γ (.callRet callValueName actual none 256 false false false false)

omit [FreshNames] in
/-- Named arguments put in order keep a member of a name. -/
theorem order_member {fs : List (Name × FunDecl)} {n m : String} :
    (RawExpr.field (.name n) m).orderNamed fs = .ok (.field (.name n) m) := by
  obtain ⟨k, fuel⟩ : ∃ k, RawExpr.mapMSlack + (RawExpr.field (.name n) m).fuel = k + 2 :=
    ⟨_, (Nat.sub_add_cancel (by simp only [RawExpr.mapMSlack]; omega)).symm⟩
  unfold RawExpr.orderNamed RawExpr.mapM
  rw [fuel, RawExpr.mapMFuel_succ]
  simp only [pure_bind]; rw [RawExpr.mapMFuel_succ]; rfl

omit [FreshNames] in
/-- What the entry makes of a call statement: a discarded built-in, a rewriting, or itself. -/
theorem routes (e : RawExpr) (as : List RawExpr) :
    (∃ g, entryValue (entryBuiltin C (.call e as)) = .eval [.call g as]) ∨
    entryValue (entryBuiltin C (.call e as)) = .call (.name callValueName) (e :: as) ∨
    entryValue (entryBuiltin C (.call e as)) = .call e as := by
  cases e with
  | name f => simp only [entryBuiltin]; split <;> first | exact .inl ⟨_, rfl⟩ | exact .inr (.inr rfl)
  | field b m =>
    have kept : entryValue (.call (.field b m) as) = .call (.name callValueName) (.field b m :: as) ∨
        entryValue (.call (.field b m) as) = .call (.field b m) as := by
      simp only [entryValue]; split <;> simp
    cases b with
    | name n => simp only [entryBuiltin]; split <;> first | exact .inl ⟨_, rfl⟩ | exact .inr kept
    | _ => exact .inr kept
  | _ => exact .inr (.inl rfl)

omit [FreshNames] in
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
    induction as with
    | nil => rfl
    | cons a as ih => exact congrArg (max (cost c p sc a)) ih
  rw [unary, flat]
  show max (max _ _) (max (_ + costs c p sc args) _) = _
  omega

/-- **What a computed callee is charged for**: its call statement costs what its rewriting costs, and
so does what the entry makes of it, where no name costs more than `#callValue`. -/
theorem Suits.computed (H : Suits R c p sc) (low : ∀ f, c sc f ≤ c sc callValueName)
    (name : ∀ x, e ≠ .name x)
    (kept : ∀ b m, e = .field b m → ["push", "pop", "transfer"].contains m = false) {es : List RawExpr} :
    (∀ as, PreparedCall C sc Γ (.call e args) (.eval as) (.eval es) →
      costs c p sc es ≤ value (even c p) (.stmt (.call e args)) sc) ∧
    ∀ as, PreparedCall C sc Γ (.call e args) (.call (.name callValueName) as)
      (.call (.name callValueName) es) →
      c sc callValueName + costs c p sc es ≤ value (even c p) (.stmt (.call e args)) sc := by
  obtain ⟨order, fn, bytes, narrow⟩ := H.passes C Γ sc.unchecked
  have source : (∃ n m, e = .field (.name n) m ∧ builtinMember n m = true) ∨
      value (even c p) (.stmt (.call e args)) sc = c sc callValueName + (max (cost c p sc e) (costs c p sc args)) := by
    by_cases b : ∃ n m, e = .field (.name n) m ∧ builtinMember n m = true
    · exact .inl b
    · refine .inr ((rewrite_eq (scheme_light _ _ p) name kept fun n m h => ?_).symm.trans ?_)
      · exact Bool.eq_false_iff.mpr fun h' => b ⟨n, m, h, h'⟩
      · rw [(call_ties (res := none) (w := 0) (t := false) (c₀ := false) (rn := false) (sf := false)).1]; rfl
  constructor
  · rintro as ⟨_, _, _, _, _, _, h₁, path, h₂, h₃, h₄⟩
    obtain ⟨e', he, h₁⟩ := bind_ok h₁
    obtain ⟨args', ha, h₁⟩ := bind_ok h₁
    cases h₁
    have first := maps_le (order _) ha
    have routed : costs c p sc as ≤ value (even c p) (.stmt (.call e args)) sc := by
      rcases source with ⟨n, m, rfl, b⟩ | eq
      · rw [order_member] at he
        cases he
        simp only [entryBuiltin, b, if_true, entryValue] at path
        cases path
        rw [member_value b, show costs c p sc [.call (n ++ "." ++ m) args'] =
          max (cost c p sc (.call (n ++ "." ++ m) args')) 0 from rfl, costs_call]
        omega
      · rw [eq]
        obtain ⟨g, rfl⟩ : ∃ g, as = [.call g args'] := by
          rcases routes (C := C) e' args' with ⟨g, eq⟩ | eq | eq <;> rw [eq] at path <;> cases path
          exact ⟨g, rfl⟩
        have := low g
        rw [show costs c p sc [.call g args'] = max (cost c p sc (.call g args')) 0 from rfl, costs_call]; omega
    obtain ⟨h₂, _⟩ := lift_ok (sc := sc) h₂
    obtain ⟨_, k₂, eq⟩ := bind_ok h₂; cases eq
    obtain ⟨_, h₃, eq⟩ := bind_ok h₃; cases eq
    obtain ⟨_, k₃, eq⟩ := bind_ok h₃; cases eq
    obtain ⟨_, k₄, eq⟩ := bind_ok h₄; cases eq
    exact Nat.le_trans (maps_le narrow k₄) (Nat.le_trans (maps_le bytes k₃) (Nat.le_trans (maps_le fn k₂) routed))
  · rintro as ⟨_, _, _, _, _, _, h₁, path, h₂, h₃, h₄⟩
    obtain ⟨e', he, h₁⟩ := bind_ok h₁
    obtain ⟨args', ha, h₁⟩ := bind_ok h₁
    cases h₁
    have first := maps_le (order _) ha
    have ordered : cost c p sc e' ≤ cost c p sc e := order _ _ _ he
    have routed : costs c p sc as ≤ max (cost c p sc e) (costs c p sc args) := by
      have both (a as) : costs c p sc (a :: as) = max (cost c p sc a) (costs c p sc as) := rfl
      rcases routes (C := C) e' args' with ⟨g, eq⟩ | eq | eq <;> rw [eq] at path <;> cases path
      · rw [both]; omega
      · omega
    have eq := source.resolve_left fun ⟨n, m, same, b⟩ => by
      subst same; rw [order_member] at he; cases he
      simp only [entryBuiltin, b, if_true, entryValue] at path; cases path
    rw [eq]; refine Nat.add_le_add_left (Nat.le_trans ?_ routed) _
    unfold entryFn at h₂
    simp only [beq_self_eq_true, if_true] at h₂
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
      rw [hv] at h₂; cases h₂
      obtain ⟨_, h₃, eq⟩ := bind_ok h₃; cases eq
      simp only [RawStmt.mapExprsM, (bytesPure_other C Γ).2.1, pure_bind] at h₃
      obtain ⟨_, k₃, eq⟩ := bind_ok h₃; cases eq
      simp only [RawStmt.mapExprsM, (narrowPure_other C _ Γ).2.1, pure_bind] at h₄
      obtain ⟨_, k₄, eq⟩ := bind_ok h₄; cases eq
      exact Nat.le_trans (maps_le narrow k₄) (Nat.le_trans (maps_le bytes k₃) (Nat.le_of_add_le_add_left typed))

/-- **An argument or a late copy of a computed callee leaves the charge of `#callValue` free**; the
other two sites do not rise. -/
theorem Suits.computed_le (H : Suits R c p sc) (low : ∀ f, c sc f ≤ c sc callValueName)
    (name : ∀ x, e ≠ .name x)
    (kept : ∀ b m, e = .field b m → ["push", "pop", "transfer"].contains m = false)
    {k : DecodeKnot C}
    (out : ∀ e sc st m o st' m', (callBodyRec C k).hoist e sc st m = .ok ((o, st'), m') → R e o.2)
    (h : ComputedSite C R k (.call e args) sc Γ i) :
    value (even c p) i sc ≤ value (even c p) (.stmt (.call e args)) sc ∧
    (value (even c p) i sc + c sc callValueName ≤ value (even c p) (.stmt (.call e args)) sc ∨
      (∃ es es' x, PreparedCall C sc Γ (.call e args) (.eval es) (.eval es') ∧ x ∈ es' ∧
        Requests C R x i) ∨
      ∃ as, i = .callRet callValueName as none 256 false false false false) := by
  cases h with
  | builtin prep m r _ =>
    exact ⟨Nat.le_trans (H.request r) (Nat.le_trans (argument_le _ m) ((H.computed low name kept).1 _ prep)),
      .inr (.inl ⟨_, _, _, prep, m, r⟩)⟩
  | argument prep m r _ =>
    have := H.request r; have := cost_le (c := c) (p := p) (sc := sc) m; have := (H.computed low name kept).2 _ prep
    exact ⟨by omega, .inl (by omega)⟩
  | lateCopy prep _ =>
    have := (H.computed low name kept).2 _ prep
    rw [copy_free]; exact ⟨by omega, .inl (by omega)⟩
  | dispatch prep run =>
    have := H.prepared (HoistCallTailDecreases.prepared_of_outputs out _ _ _ _ _ _ _ _ _ run)
    simp only at this
    have := (H.computed low name kept).2 _ prep
    exact ⟨by rw [call_ties.2.1]; omega, .inr (.inr ⟨_, rfl⟩)⟩

/-! ## The fields at the rank -/
section Rank
variable {V W : ElabScope → String → Nat} {q : Call → ElabScope → Nat} {j : Call} {st : ECtx × Nat}
  {memo : CallMemo}

/-- **The rank**: the leading charges `V`, the payment charges `W`, then a last component `q`. -/
abbrev rank (V W : ElabScope → String → Nat) (q : Call → ElabScope → Nat) :
    Call → ElabScope → (Nat × Nat) × Nat :=
  StatementLexLift.pair (StatementLexLift.pair (value (even V .leading)) (value (even W .payment))) q

/-- Neither of the first two components separates `i` from `j`. -/
def Tie (V W : ElabScope → String → Nat) (i j : Call) (sc : ElabScope) : Prop :=
  value (even V .leading) i sc = value (even V .leading) j sc ∧
    value (even W .payment) i sc = value (even W .payment) j sc

omit [FreshNames] in
theorem rank_iff (v : value (even V .leading) i sc ≤ value (even V .leading) j sc)
    (w : value (even W .payment) i sc ≤ value (even W .payment) j sc) :
    WellFoundedRelation.rel (rank V W q i sc) (rank V W q j sc) ↔
      (Tie V W i j sc → q i sc < q j sc) := by
  change Prod.Lex (Prod.Lex _ _) _ _ _ ↔ _
  simp only [Prod.lex_def, Tie, Prod.mk.injEq]
  change ((value _ i sc < value _ j sc ∨ _ ∧ value _ i sc < value _ j sc) ∨ _ ∧ q i sc < q j sc) ↔ _
  omega

/-- The conditions on both components. -/
structure Both (R : RawExpr → RawExpr → Prop) (V W : ElabScope → String → Nat) (sc : ElabScope) :
    Prop where
  leading : Suits R V .leading sc
  payment : Suits R W .payment sc

/-- **`StatementFamilies.callName`, at one scope and state**: `q` has to drop at the tied sites only,
and exactly there (`named_iff`). -/
theorem named_iff (H : Both R V W sc) : StatementNamedCallGeneralOrder.Comparisons C R (rank V W q) f args sc Γ ↔
    ∀ i, NamedSite C R f args sc Γ i → Tie V W i (.stmt (.call (.name f) args)) sc →
      q i sc < q (.stmt (.call (.name f) args)) sc :=
  named_sites.trans <| forall_congr' fun _ => forall_congr' fun h =>
    rank_iff (H.leading.named_le h) (H.payment.named_le h)

theorem callName (H : Both R V W sc) (out : AnyHoistV2.WithinV2 C R (rank V W q))
    (last : ∀ i, NamedSite C R f args sc st.1 i → Tie V W i (.stmt (.call (.name f) args)) sc →
      q i sc < q (.stmt (.call (.name f) args)) sc) :
    StmtArmConditional.StmtSelectedDecreasesAt C (rank V W q) (.call (.name f) args) sc st memo :=
  StatementNamedCallGeneralOrder.callName out f args sc st memo ((named_iff H).mpr last)

/-- The measured knot of a rank. -/
abbrev measured (C : Contract) (V W : ElabScope → String → Nat) (q : Call → ElabScope → Nat) :
    DecodeKnot C := knotWith (ElabV3.weightedRank C (rank V W q)) C

theorem computed_iff (H : Both R V W sc) (v : ∀ f, V sc f ≤ V sc callValueName)
    (w : ∀ f, W sc f ≤ W sc callValueName) (out : AnyHoistV2.WithinV2 C R (rank V W q))
    (name : ∀ x, e ≠ .name x)
    (kept : ∀ b m, e = .field b m → ["push", "pop", "transfer"].contains m = false) :
    StatementComputedCallGeneralOrder.Comparisons C R (rank V W q) (.call e args) sc Γ ↔
    ∀ i, ComputedSite C R (measured C V W q) (.call e args) sc Γ i →
      Tie V W i (.stmt (.call e args)) sc → q i sc < q (.stmt (.call e args)) sc := by
  have out' := fun e sc st m o st' m' run => out e sc o ⟨st, m, st', m', run⟩
  have sites (i) (h : ComputedSite C R (measured C V W q) (.call e args) sc Γ i) :=
    rank_iff (q := q) (H.leading.computed_le v name kept out' h).1 (H.payment.computed_le w name kept out' h).1
  constructor
  · intro b i h
    refine (sites i h).mp ?_
    cases h with
    | builtin p m r d => exact b.builtin _ _ p _ m _ r _ _ _ _ d
    | argument p m r d => exact b.argument _ _ p _ m _ r _ _ _ _ d
    | lateCopy p d => exact b.lateCopy _ _ p _ _ _ _ _ _ _ d
    | dispatch p run => exact b.dispatch _ _ p _ _ _ _ _ _ run
  · intro b
    have b := fun i h => (sites i h).mpr (b i h)
    exact ⟨fun _ _ p _ m _ r _ _ _ _ d => b _ (.builtin p m r d),
      fun _ _ p _ m _ r _ _ _ _ d => b _ (.argument p m r d),
      fun _ _ p _ _ _ _ _ _ _ d => b _ (.lateCopy p d),
      fun _ _ p _ _ _ _ _ _ run => b _ (.dispatch p run)⟩

theorem callMember {b : RawExpr} {m : String} (push : m ≠ "push") (pop : m ≠ "pop")
    (transfer : m ≠ "transfer") (H : Both R V W sc) (v : ∀ f, V sc f ≤ V sc callValueName)
    (w : ∀ f, W sc f ≤ W sc callValueName) (out : AnyHoistV2.WithinV2 C R (rank V W q))
    (last : ∀ i, ComputedSite C R (measured C V W q) (.call (.field b m) args) sc st.1 i →
      Tie V W i (.stmt (.call (.field b m) args)) sc → q i sc < q (.stmt (.call (.field b m) args)) sc) :
    StmtArmConditional.StmtSelectedDecreasesAt C (rank V W q) (.call (.field b m) args) sc st memo :=
  StatementComputedCallGeneralOrder.callMember b m args push pop transfer sc st memo out <|
    (computed_iff H v w out (fun _ h => by cases h) fun _ _ h => by cases h; simp [push, pop, transfer]).mpr last

theorem callValue (name : ∀ x, e ≠ .name x) (member : ∀ b m, e ≠ .field b m) (H : Both R V W sc)
    (v : ∀ f, V sc f ≤ V sc callValueName) (w : ∀ f, W sc f ≤ W sc callValueName)
    (out : AnyHoistV2.WithinV2 C R (rank V W q))
    (last : ∀ i, ComputedSite C R (measured C V W q) (.call e args) sc st.1 i →
      Tie V W i (.stmt (.call e args)) sc → q i sc < q (.stmt (.call e args)) sc) :
    StmtArmConditional.StmtSelectedDecreasesAt C (rank V W q) (.call e args) sc st memo :=
  StatementComputedCallGeneralOrder.callValue e args name member sc st memo out <|
    (computed_iff H v w out name fun b m h => absurd h (member b m)).mpr last
end Rank

/-! ## The last component `refined C` -/
section Refined
open RankPotential FreshCallValue RefinedPotential
omit [FreshNames]

/-- **What a named call statement pays for** at `refined C`: two more than its arguments weigh. -/
theorem refined_below (low : potential C i sc ≤ 2 + weights C args) :
    refined C i sc < refined C (.stmt (.call (.name f) args)) sc := by
  by_cases h : f = callValueName ∧ Undeclared sc
  · obtain ⟨rfl, h⟩ := h
    refine (self_pays h (as := args) ?_).2 _ rfl
    have := unit_le_reserve (C := C) callValueName args.length
    have := sixteen_le_unit (C := C)
    simp only [callCost, call_weight, ne_eq, not_true, false_and, if_false]; omega
  · refine transfer (fun ⟨u, as, hs⟩ => ?_) ?_
    · rcases hs with hs | ⟨s, hs, self⟩ <;> cases hs
      simp only [selfCall?] at self
      split at self <;> first | exact h ⟨‹_›, u⟩ | cases self
    · refine Nat.lt_of_le_of_lt (Nat.le_trans low ?_) (charge_lt_stmtCost (s := .call (.name f) args)
        (e := .call f args) (List.mem_cons_self ..))
      have := unit_le_reserve (C := C) f args.length; have := sixteen_le_unit (C := C)
      simp only [direct, RankPotential.charge, root, if_true]
      repeat' split
      all_goals (try rw [call_weight]); omega

/-- **An argument of a named call and a late copy drop at `refined C`**, whatever ties before, if the
passes make no argument heavier and outputs are `Within`. -/
theorem refined_argument {as : List RawExpr} {a : RawExpr} (within : ∀ a b, R a b → Within C a b)
    (light : weights C as ≤ weights C args) (m : a ∈ as) :
    (Requests C R a i → refined C i sc < refined C (.stmt (.call (.name f) args)) sc) ∧
    ∀ T x y, refined C (.stmt (.declMemory T y (some (.name x)))) sc <
      refined C (.stmt (.call (.name f) args)) sc := by
  refine ⟨fun h => refined_below ?_, fun T x y => refined_below ?_⟩
  · have := (ReceiverPush.request_cost (sc := sc) (TailLexLift.requests_mono within h)).1
    have := hoistCost_le (C := C) a
    have := weight_le_weights (C := C) m
    omega
  · exact Nat.le_add_right 2 _
end Refined

/-! ## The entry charges -/
omit [FreshNames] in
/-- **The leading charge `leadV2` with reserve 1 and the sliced payment with reserve 3**, raised at
names `K` that the passes do not write, meet the conditions, if outputs keep both charges. The
charges of `RaisedEntry.entry` have this form with `K` its raised names. -/
theorem entry_conditions {K : ElabScope → String → Prop} (kept : ∀ f, Written f → ¬ K sc f)
    (self : K sc callValueName) :
    let V := fun sc => DispatchReserve.charge (K sc) 1 (DecodeDeclaredSlice.leadV2 sc)
    let W := fun sc => DispatchReserve.charge (K sc) 3 (sliced hoistWeights.call)
    (∀ a a', R a a' → cost V .leading sc a' ≤ cost V .leading sc a ∧
      cost W .payment sc a' ≤ cost W .payment sc a) →
    Both R V W sc ∧ (∀ f, V sc f ≤ V sc callValueName) ∧ (∀ f, W sc f ≤ W sc callValueName) ∧
      0 < V sc callValueName := by
  intro V W out
  have uncoded {f} (h : Written f) : f ∉ CallCodings.coders := PassCodings.coding_unwritten h
  have top {r : Nat} {u : String → Nat} (low : ∀ g, u g ≤ r) (f) :
      DispatchReserve.charge (K sc) r u f ≤ DispatchReserve.charge (K sc) r u callValueName := by
    have := (DispatchReserve.charge_le (K := K sc) (r := r) u f).2; have := low f
    rw [show DispatchReserve.charge (K sc) r u callValueName = max (u callValueName) r from if_pos self]; omega
  refine ⟨⟨⟨fun f h => (if_neg (kept f h)).trans ?_, fun a a' h => (out a a' h).1⟩,
    ⟨fun f h => (if_neg (kept f h)).trans ?_, fun a a' h => (out a a' h).2⟩⟩,
    top (DecodeDeclaredSlice.leadV2_le_one sc), top fun f => (charges_low (sc := sc) f).2, ?_⟩
  · exact (DecodeDeclaredSlice.leadV2_other fun hf => uncoded h (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; rcases hf with rfl | rfl | rfl <;> decide)).trans
      (LeadingCount.lead_other (uncoded h))
  · by_cases lit : f = bytesLitName
    · subst lit; decide
    · exact PassPaymentCharges.sliced_free.free f h lit
  · show 0 < DispatchReserve.charge _ _ _ _
    rw [DispatchReserve.charge, if_pos self]; omega

/-! ## Where `refined C` does not drop -/

omit [FreshNames] in
/-- A request of the first hoist is reached whatever follows. -/
theorem reached_bind {β γ : Type} {k : DecodeKnot C} {F : DecodeKnot C → ElabM β}
    {G : β → ElabM γ} {memo : CallMemo} {st : ECtx × Nat} {site : DecodeSite}
    (h : DecodeReached k F sc st memo site) :
    StmtTraceExistence.DecodeReachedV2 k (fun K => F K >>= G) sc st memo site := by
  obtain ⟨sites, trace, m⟩ := h
  cases run : F k sc st memo with
  | error => exact ⟨_, .bindError (.ofV1 trace) run, m⟩
  | ok v =>
    exact ⟨_, .bindOk (.ofV1 trace) run (.ofV1 (.constant (G v.1.1) _ _ _)), List.mem_append_left _ m⟩

/-- **`abi.encode();`**: the entry reads this member as a discarded built-in call. Its hoist ties in
both components, and `refined C` rises, since the statement is not charged for the call. So the
comparison `builtin` of `StatementComputedCallGeneralOrder` fails here, for any two charges. -/
theorem member_fails {V W : ElabScope → String → Nat} :
    ¬ StatementComputedCallGeneralOrder.Comparisons C R (rank V W (FreshCallValue.refined C))
      (.call (.field (.name "abi") "encode") []) sc Γ := fun b => by
  have prep : PreparedCall C sc Γ (.call (.field (.name "abi") "encode") [])
      (.eval [.call "abi.encode" []]) (.eval [.call "abi.encode" []]) := by
    refine ⟨.call (.field (.name "abi") "encode") [], .eval [.call "abi.encode" []],
      .eval [.call "abi.encode" []], 0, {}, {}, rfl, rfl, ?_, ?_, ?_⟩
    · simp only [entryFn, RawStmt.mapExprsM, List.mapM_cons, List.mapM_nil, fnPure_call_nil]; rfl
    · have plain : bytesTy? "abi.encode" = none ∧ castTy? "abi.encode" = none := by
        constructor <;> refine Option.not_isSome_iff_eq_none.mp fun h => PassCodings.coding_unwritten
          (.primitive ?_) (by decide : "abi.encode" ∈ CallCodings.coders)
        · exact .inl h
        · exact .inr (.inl h)
      simp [bytesStmt, RawStmt.mapExprsM, bytesPure, plain, show dynBytesTy "abi.encode" = false by decide,
        show "abi.encode".startsWith "#bytesPrefix" = false from
          (Correctness.Lowering.Total.FunctionTypeParserLaws.startsWith_lit _ _).trans (by decide)]
      repeat' split
      all_goals rfl
    · simp only [RawStmt.mapExprsM, List.mapM_cons, List.mapM_nil, narrowPure_call]; rfl
  have low := b.builtin _ _ prep _ (.head _) _ (.call _ _) (Γ, 0) {} (Γ, 0) {} (by
    show StmtTraceExistence.DecodeReachedV2 _
      (fun K => eagerArgsWith C (callBodyRec C K).hoist [.call "abi.encode" []] true) _ _ _ _
    unfold eagerArgsWith
    simp only [List.zipIdx_cons, List.zipIdx_nil, List.forIn_cons, List.forIn_nil, bind_assoc]
    refine reached_bind (F := fun K => (callBodyRec C K).hoist (.call "abi.encode" [])) (G := ?_) ?_
    exact ⟨_, DecodeTrace.call (C := C) (.hoist (.call "abi.encode" [])) sc (Γ, 0) {}, .head _⟩)
  have tie (c : ElabScope → String → Nat) (p : Part) : value (even c p) (.hoist (.call "abi.encode" [])) sc =
      value (even c p) (.stmt (.call (.field (.name "abi") "encode") [])) sc :=
    costs_call.trans (member_value (n := "abi") (m := "encode") (by decide)).symm
  have low := (rank_iff (Nat.le_of_eq (tie V _)) (Nat.le_of_eq (tie W _))).mp low ⟨tie .., tie ..⟩
  open RankPotential in
  have := unit_le_reserve (C := C) "abi.encode" 0
  have := RankPotential.sixteen_le_unit (C := C)
  simp [FreshCallValue.refined, FreshCallValue.selfCall?, RankPotential.hoistCost, RankPotential.stmtCost, RankPotential.own, RankPotential.charges, RankPotential.nested, ElabV3.statementCallExprs, RawStmt.exprs, RankPotential.charge, RankPotential.direct, RankPotential.weight, RankPotential.weights, callValueName, RawExpr.bytesLit?] at low
  rw [if_neg (by decide)] at low; omega

end Solidity.ElabKnotLaws.RankClosed.EntryStatementCalls

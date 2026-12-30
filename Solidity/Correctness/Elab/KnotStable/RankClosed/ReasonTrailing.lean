import Solidity.Correctness.Elab.KnotStable.RankClosed.DispatchReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.RefinedPotential
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementOwnNested

/-!
# A last component that drops from `requireReason` to its revert

`trailing C` is three times `FreshCallValue.refined C` plus `level`: two at `requireReason`, one at
`revertReason` and `revertRaw`, zero elsewhere. It drops exactly where `refined C` does, or where
that ties and the level drops (`drop_iff`). So every strict drop of `refined C` is one of
`trailing C`, at any two entries and scopes (`of_refined`); `Landed` restates the bounds listed there.

`StatementOwnNested.TieDrops` asks for a drop at seven sites where both earlier components tie:

* `message`, `reason` and `read` hold in full, also without the tie (`trailing_scopeBounds`,
  `reason_drops`, `read_drops`). For `reason`, `literal_cost` shows that the four passes
  together make no literal reason dearer than the reason as written.
* `data` holds exactly where the hoisted value costs no more than the data as written (`data_iff`),
  `held` exactly where it costs no more than the condition or the reason (`held_iff`).
* Where the passes do not raise the cost, `own` holds (`trailing_restricted`), and `hoistOwn` at
  `Within C` except below the `transfer` call (`hoistOwn_restricted`).

`tieDrops_iff` reduces `TieDrops` to conditions for the last four. At a tie of the reserved components
of `DispatchReserve` the drop is missing below an `if`, for a request of `own` and, where `S` admits
the `if`, of `hoistOwn`; and at `data` and `held` for the prepared expression as the hoisted value,
where `S` admits the statement and `R` relates that expression to itself (`sites_stuck`). It is not
proved that a production run makes these requests. `TieDrops` fails there for every `R` and `S`, by
`own` alone (`not_tieDrops`).

The level at the reverts is for `data` at a name: a multiple of `refined C`, plus a term that agrees
on the holder and the revert, does not drop there (`data_needs_level`).
No final rank is chosen here, and `Solidity.Goals.elabKernelTotal` is not proved.
-/
namespace Solidity.ElabKnotLaws.RankClosed.ReasonTrailing
open ElabV2 ElabAgree RankPotential FreshCallValue RefinedPotential
open StmtDecreases HoistCallTailDecreases
open StatementOwnNested (Sites TieDrops)
open SlicePayment (cost withCalls)
open LoopPayment (hoistWeights)
open ElabV3 (exprPotential exprPotentials)
open DispatchReserve (value)
open ElabLoopMeasure (stmtCount)

variable {C : Contract} {sc sc' : ElabScope} {i j : Call}

/-! ## The component -/

/-- What the component adds, by the form of the call. -/
def level : Call → Nat
  | .stmt (.requireReason _ _) => 2
  | .stmt (.revertReason _) | .stmt (.revertRaw _) => 1
  | _ => 0

/-- **The last component**: `refined C` on a scale of three, plus `level`. -/
def trailing (C : Contract) (i : Call) (sc : ElabScope) : Nat := 3 * refined C i sc + level i

theorem level_le (i : Call) : level i ≤ 2 := by unfold level; split <;> decide

/-- **What drops, exactly**: `refined C`, or on a tie of it the level. -/
theorem drop_iff : trailing C i sc < trailing C j sc' ↔
    refined C i sc < refined C j sc' ∨ refined C i sc = refined C j sc' ∧ level i < level j := by
  have := level_le i; have := level_le j
  unfold trailing; omega

/-- **The transfer**, at any two entries and scopes. -/
theorem of_refined (low : refined C i sc < refined C j sc') : trailing C i sc < trailing C j sc' :=
  drop_iff.mpr (.inl low)

/-- Where the level drops it is enough that `refined C` does not rise. -/
theorem of_level (step : level i < level j) (le : refined C i sc ≤ refined C j sc') :
    trailing C i sc < trailing C j sc' :=
  drop_iff.mpr ((Nat.lt_or_eq_of_le le).imp_right (⟨·, step⟩))

/-! ## The landed comparisons

Each `trailing_x` is `refined_x` (or `transfer_hoist`, `DeclaredCallValue.callValueBounds`) at `trailing C`. -/
section Landed
open HoistBuiltinDecreases CallArm
theorem trailing_hoist {e : RawExpr} (low : potential C i sc < potential C (.hoist e) sc') :
    trailing C i sc < trailing C (.hoist e) sc' := of_refined (transfer_hoist low)
theorem trailing_bounds (C : Contract) :
    BuiltinBoundsV2 (MemberRequest C) (HoistBuiltinDecreases.Generated (Within C)) (trailing C) :=
  ⟨fun _ _ _ h => of_refined ((refined_bounds C).request _ _ _ h),
    fun _ _ _ h => of_refined ((refined_bounds C).statement _ _ _ h)⟩
theorem trailing_early (C : Contract) :
    BuiltinBoundsV2 EarlyRequest (EarlyGenerated (Within C)) (trailing C) :=
  ⟨fun _ _ _ h => of_refined ((refined_early C).request _ _ _ h),
    fun _ _ _ h => of_refined ((refined_early C).statement _ _ _ h)⟩
theorem trailing_tailBoundsV2 (C : Contract) : CallTailBoundsV2 C (Within C) (trailing C) :=
  TailLexLift.boundsV2_iff_requests.mpr fun _ _ _ _ r =>
    of_refined (TailLexLift.boundsV2_iff_requests.mp (refined_tailBoundsV2 C) _ _ _ _ r)
theorem trailing_scopeBounds (C : Contract) : ScopeBounds (trailing C) ∧
    (∀ a c ss sc, ∀ t ∈ ss, trailing C (.stmt t) {sc with top := false} < trailing C (.stmt (.loop a c ss)) sc) ∧
    ∀ c m sc, trailing C (.stmt (.revertMsg m)) {sc with top := false} <
      trailing C (.stmt (.requireMsg c m)) sc :=
  have ⟨b, body, message⟩ := refined_scopeBounds C
  ⟨⟨fun _ _ _ h => of_refined (b.block _ _ _ h), fun _ _ _ _ _ h => of_refined (b.branch _ _ _ _ _ h),
      fun _ _ _ r _ h => of_refined (b.unchecked _ _ _ r _ h),
      fun _ _ _ m _ h => of_refined (b.checked _ _ _ m _ h)⟩,
    fun _ _ _ _ _ h => of_refined (body _ _ _ _ _ h), fun _ _ _ => of_refined (message _ _ _)⟩
theorem trailing_descent {s : RawStmt} {e : RawExpr} (m : e ∈ ElabV3.statementCallExprs s)
    (whole : direct s = true → charge C sc true e = hoistCost C e) :
    trailing C (.hoist e) sc < trailing C (.stmt s) sc := of_refined (refined_descent m whole)
theorem trailing_callStatement {s : RawStmt} (f : String) (args : List RawExpr)
    (res : Option (Var × PrimTy)) (w : Nat) (t c rn sf : Bool) (other : f ≠ callValueName)
    (known : sc.funs.any (·.1 == f) = true) (dir : direct s = true)
    (own : .call f args ∈ ElabV3.statementCallExprs s) :
    trailing C (.callRet f args res w t c rn sf) sc < trailing C (.stmt s) sc :=
  of_refined (refined_callStatement f args res w t c rn sf other known dir own)
variable [FreshNames]
theorem trailing_callValueBounds (C : Contract) (h : RawExpr) (rest : List RawExpr)
    (res : Option (Var × PrimTy)) (w : Nat) (rn sf : Bool) (sc : ElabScope)
    (declared : sc.funs.all (·.1 != callValueName) = false) :
    CallValueBounds C (trailing C) sc h rest res w rn
      (trailing C (.callRet callValueName (h :: rest) res w false false rn sf) sc) :=
  LexLift.callValueBounds_imp (fun _ low => of_refined (transfer
      (fun ⟨_, _, h⟩ => h.elim nofun fun ⟨_, h, _⟩ => nomatch h) low))
    (DeclaredCallValue.callValueBounds C h rest res w rn sf sc declared)
omit [FreshNames] in
theorem trailing_keeps (C : Contract) : Keeps C (trailing C) :=
  fun f args res w t rn sf sc h i sc' same low =>
    of_refined (refined_keeps C f args res w t rn sf sc h i sc' same low)
theorem trailing_pays (C : Contract) : CapturePays C (trailing C) :=
  fun sc e as res w rn sf h top sel => of_refined (refined_pays C sc e as res w rn sf h top sel)
end Landed

/-! ## The passes at a literal reason -/
section Passes
mutual
/-- An expression that is charged holds a call, a construction or a power, and so weighs at least 16. -/
private theorem charged_weight (u : String → Nat) : ∀ e : RawExpr,
    0 < cost u e → 16 ≤ weight C e
  | .num _ | .name _ | .bool _ | .env _ => fun h => absurd h (Nat.lt_irrefl 0)
  | .field a _ | .unop _ a | .incDec _ a | .newArr _ a => fun h => by
    have := charged_weight u a
    simp only [cost, exprPotential, withCalls, hoistWeights, weight] at *; omega
  | .index a b => fun h => by
    have := charged_weight u a; have := charged_weight u b
    simp only [cost, exprPotential, withCalls, hoistWeights, weight] at *; omega
  | .binop op a b => fun h => by
    have := charged_weight u a; have := charged_weight u b
    by_cases p : op = .pow
    · subst p; simp only [weight, binary, unit]; omega
    simp only [cost, exprPotential, withCalls, hoistWeights, weight] at *; omega
  | .assign a b | .opAssign _ a b | .ternary a b _ | .modular _ a b _ => fun _ => by
    simp only [weight, unit]; omega
  | .call f as => fun _ => by
    simp only [weight]; have := unit_le_reserve (C := C) f as.length; simp only [unit] at *; omega
  | .named f _ _ => fun _ => by
    simp only [weight]; have := unit_le_reserve (C := C) f (C.structFields f).length; simp only [unit] at *; omega
  | .tuple as => fun h => by
    have := charged_weights u as
    simp only [cost, exprPotential, withCalls, hoistWeights, weight] at *; omega
private theorem charged_weights (u : String → Nat) : ∀ es : List RawExpr,
    0 < exprPotentials (withCalls u) es → 16 ≤ weights C es
  | [] => fun h => absurd h (Nat.lt_irrefl 0)
  | e :: es => fun h => by
    have := charged_weight u e; have := charged_weights u es
    simp only [cost, exprPotentials, weights] at *; omega
end

variable [FreshNames] {Γ : ECtx} {c c' m m' : RawExpr}
/-- The four passes of `Prepared`, at one expression. -/
def Passes (C : Contract) (sc : ElabScope) (Γ : ECtx) (e e' : RawExpr) : Prop :=
  ∃ a b d, e.orderNamed sc.funs = .ok a ∧ fnPure C Γ a = .ok b ∧ bytesPure C Γ b = .ok d ∧
    narrowPure C sc.unchecked Γ d = .ok e'
/-- The reason of a prepared `requireReason` went through the passes. -/
theorem passes_reason (p : Prepared C sc Γ (.requireReason c m) (.requireReason c' m')) :
    Passes C sc Γ m m' := by
  obtain ⟨s₁, s₂, s₃, h₁, h₂, h₃, h₄⟩ := p
  obtain ⟨_, _, h₁⟩ := StmtDecreases.bind_ok h₁
  obtain ⟨m₁, r₁, h₁⟩ := StmtDecreases.bind_ok h₁; cases h₁
  obtain ⟨_, _, h₂⟩ := StmtDecreases.bind_ok h₂
  obtain ⟨m₂, r₂, h₂⟩ := StmtDecreases.bind_ok h₂; cases h₂
  simp only [bytesStmt, RawStmt.mapExprsM, bind_assoc, pure_bind] at h₃
  obtain ⟨_, _, h₃⟩ := StmtDecreases.bind_ok h₃
  obtain ⟨m₃, r₃, h₃⟩ := StmtDecreases.bind_ok h₃; cases h₃
  obtain ⟨_, _, h₄⟩ := StmtDecreases.bind_ok h₄
  obtain ⟨m₄, r₄, h₄⟩ := StmtDecreases.bind_ok h₄; cases h₄
  exact ⟨m₁, m₂, m₃, r₁, r₂, r₃, r₄⟩
/-- One expression through the passes, as the only one of a statement. -/
theorem Passes.prepared (p : Passes C sc Γ m m') : ∀ w,
    w = RawStmt.revertReason ∨ w = RawStmt.revertRaw → Prepared C sc Γ (w m) (w m') := by
  obtain ⟨a, b, d, h₁, h₂, h₃, h₄⟩ := p
  intro w form
  refine ⟨w a, w b, w d, ?_, ?_, ?_, ?_⟩ <;> rcases form with rfl | rfl <;>
    simp only [bytesStmt, RawStmt.mapExprsM, h₁, h₂, h₃, h₄] <;> rfl
/-- And two, as the condition and the reason of one. -/
theorem Passes.require (q : Passes C sc Γ c c') (p : Passes C sc Γ m m') :
    Prepared C sc Γ (.requireReason c m) (.requireReason c' m') := by
  obtain ⟨a, b, d, h₁, h₂, h₃, h₄⟩ := p
  obtain ⟨a', b', d', k₁, k₂, k₃, k₄⟩ := q
  refine ⟨.requireReason a' a, .requireReason b' b, .requireReason d' d, ?_, ?_, ?_, ?_⟩ <;>
    simp only [bytesStmt, RawStmt.mapExprsM, h₁, h₂, h₃, h₄, k₁, k₂, k₃, k₄] <;> rfl
omit [FreshNames] in
/-- The passes keep a call without arguments: `orderNamed`, -/
private theorem order_nil (funs) {f : String} {m : RawExpr} (h : (RawExpr.call f []).orderNamed funs = .ok m) :
    m = .call f [] := by
  obtain ⟨n, fuel⟩ : ∃ n, RawExpr.mapMSlack + (RawExpr.call f []).fuel = n + 1 :=
    ⟨_, (Nat.sub_add_cancel (m := 1) (by unfold RawExpr.mapMSlack; omega)).symm⟩
  unfold RawExpr.orderNamed RawExpr.mapM at h
  rw [fuel, RawExpr.mapMFuel_succ] at h
  dsimp only at h
  repeat' split at h
  all_goals first | (cases h; rfl) | cases h
/-- `bytesPure`, -/
private theorem bytes_nil {Γ : ECtx} {f : String} {m : RawExpr} (h : bytesPure C Γ (.call f []) = .ok m) :
    m = .call f [] := by
  by_cases hf : f = "#array"
  · subst hf; rw [bytesPure_call_array] at h; cases h; rfl
  rw [bytesPure_call C Γ f [] hf] at h
  extract_lets mark body erc isBytes bytes strings rebuild pre at h
  have main (u : PUnit) (h : body u = .ok m) : m = .call f [] := by
    dsimp -zeta only [body] at h
    obtain ⟨bs, hs, h⟩ := StmtDecreases.bind_ok h
    cases hs
    extract_lets user abi dyn at h
    cases hty : bytesTy? f with
    | some n => simp only [hty] at h; cases h
    | none =>
      simp only [hty, pure_bind] at h
      dsimp -zeta only [dyn, abi, user] at h
      repeat' first | (cases h; done) | (cases h; rfl) | split at h |
        simp only [List.zip_nil_right, pure_bind] at h
  split at h
  · repeat' split at h
    all_goals cases h
  · simp only [pure_bind, strings, bytes, erc] at h
    repeat' first | with_reducible exact main PUnit.unit h | simp only [pure_bind] at h | split at h | cases h
/-- and all four. -/
private theorem passes_nil {f : String} (p : Passes C sc Γ (.call f []) m) : m = .call f [] := by
  obtain ⟨a, b, d, h₁, h₂, h₃, h₄⟩ := p
  cases order_nil _ h₁
  rw [fnPure_call_nil] at h₂; cases h₂
  cases bytes_nil h₃
  rw [narrowPure_call] at h₄; cases h₄; rfl
/-- **The four passes together make no literal reason dearer than the reason as written**. -/
theorem literal_cost (p : Passes C sc Γ m m') (lit : m'.bytesLit?.isSome = true) :
    hoistCost C m' ≤ hoistCost C m := by
  obtain ⟨bs, hb⟩ := Option.isSome_iff_exists.mp lit
  obtain rfl := bytesLit_shape m' bs hb
  by_cases empty : ∃ f, m = .call f []
  · obtain ⟨f, rfl⟩ := empty
    exact Nat.le_of_eq (congrArg _ (passes_nil p))
  let u := fun f : String => if f = bytesLitName then 1 else 0
  have kept : max (cost u (.bytesLit bs)) 0 ≤ max (cost u m) 0 :=
    PassPaymentCharges.prepared_peak ⟨fun _ _ ne => if_neg ne⟩ (p.prepared _ (.inl rfl))
  have one : 1 ≤ cost u (.bytesLit bs) := Nat.le_add_right 1 _
  have heavy := charged_weight (C := C) u m (by omega)
  have low := bytes_cost (C := C) bs
  cases m with
  | call f as =>
    cases as with
    | nil => exact absurd ⟨f, rfl⟩ empty
    | cons a as =>
      have := weights_lt_hoistCost (C := C) f (a :: as)
      have := weight_pos (C := C) a
      simp only [weights] at *; omega
  | _ => simp only [hoistCost] at *; omega
end Passes

/-! ## The sites of `TieDrops` -/
section TieSites
variable [FreshNames] {R : RawExpr → RawExpr → Prop} {S : RawStmt → Prop}
  {leading payment : Call → ElabScope → Nat} {c m v : RawExpr}
omit [FreshNames] in
/-- `refined C` at the statements of the sites: four times one more than the dearest expression. -/
theorem refined_costs (sc : ElabScope) (c m : RawExpr) :
    (∀ w, w = RawStmt.revertReason ∨ w = RawStmt.revertRaw →
      refined C (.stmt (w m)) sc = 4 * (1 + hoistCost C m)) ∧
    (∀ T x, refined C (.stmt (holder T x m)) sc = 4 * (1 + hoistCost C m)) ∧
    refined C (.stmt (.requireReason c m)) sc = 4 * (1 + max (hoistCost C c) (hoistCost C m)) := by
  have one : 1 + max (max (hoistCost C m) 0) 0 = 1 + hoistCost C m := by omega
  refine ⟨?_, fun _ _ => congrArg (4 * ·) one, congrArg (4 * ·) ?_⟩
  · rintro _ (rfl | rfl) <;> exact congrArg (4 * ·) one
  · show 1 + max (max (hoistCost C c) (max (hoistCost C m) 0)) 0 = _
    omega
/-- **The site `reason`**, at every prepared literal reason. -/
theorem reason_drops {c' m' : RawExpr} {Γ : ECtx}
    (prep : Prepared C sc Γ (.requireReason c m) (.requireReason c' m'))
    (lit : m'.bytesLit?.isSome = true) :
    trailing C (.stmt (.revertReason m')) {sc with top := false} <
      trailing C (.stmt (.requireReason c m)) sc := by
  refine of_level (by decide : 1 < 2) ?_
  rw [(refined_costs _ c m').1 _ (.inl rfl), (refined_costs sc c m).2.2]
  have := literal_cost (passes_reason prep) lit
  omega
omit [FreshNames] in
/-- **The site `read`**. -/
theorem read_drops (c m : RawExpr) (x : String) (sc : ElabScope) :
    trailing C (.stmt (.revertReason (.name x))) {sc with top := false} <
      trailing C (.stmt (.requireReason c m)) sc := by
  refine of_level (by decide : 1 < 2) ?_
  rw [(refined_costs _ c _).1 _ (.inl rfl), (refined_costs sc c m).2.2]
  have := hoistCost_pos (C := C) m
  show 4 * (1 + 1) ≤ _
  omega
omit [FreshNames] in
/-- **The site `data`, exactly**: the hoisted value costs no more than the data as written. -/
theorem data_iff {w : RawExpr → RawStmt} (form : w = .revertReason ∨ w = .revertRaw) (x : String) :
    trailing C (.stmt (holder "bytes" x v)) sc < trailing C (.stmt (w m)) sc ↔
      hoistCost C v ≤ hoistCost C m := by
  have up : level (.stmt (w m)) = 1 := by rcases form with rfl | rfl <;> rfl
  rw [drop_iff, up, (refined_costs sc m v).2.1, (refined_costs sc m m).1 w form]
  show _ ∨ _ ∧ 0 < 1 ↔ _
  omega
omit [FreshNames] in
/-- **The site `held`, exactly**: the same, or the condition covers the value. -/
theorem held_iff (x : String) :
    trailing C (.stmt (holder "string" x v)) sc < trailing C (.stmt (.requireReason c m)) sc ↔
      hoistCost C v ≤ max (hoistCost C c) (hoistCost C m) := by
  rw [drop_iff, (refined_costs sc m v).2.1, (refined_costs sc c m).2.2]
  show _ ∨ _ ∧ 0 < 2 ↔ _
  omega
/-- What the sites `own`, `hoistOwn`, `data` and `held` ask at a tie of both reserved components. -/
structure Residuals (C : Contract) (R : RawExpr → RawExpr → Prop) (S : RawStmt → Prop)
    (leading payment : Call → ElabScope → Nat) : Prop where
  own : ∀ s s' Γ sc, ownHoisted s = true → Prepared C sc Γ s s' → ∀ e ∈ s'.exprs, quiet e = true →
    ∀ r ∈ requests C e, leading (.hoist r) sc = leading (.stmt s) sc →
      payment (.hoist r) sc = payment (.stmt s) sc → trailing C (.hoist r) sc < trailing C (.stmt s) sc
  hoistOwn : ∀ s s' Γ sc, S s → hoistOnly sc s = true → Prepared C sc Γ s s' → ∀ e ∈ s'.exprs,
    ∀ i, Requests C R e i → leading i sc = leading (.stmt s) sc →
      payment i sc = payment (.stmt s) sc → trailing C i sc < trailing C (.stmt s) sc
  data : ∀ w, w = RawStmt.revertReason ∨ w = RawStmt.revertRaw → ∀ m m' v x Γ sc, S (w m) →
    Prepared C sc Γ (w m) (w m') → R m' v →
      leading (.stmt (holder "bytes" x v)) sc = leading (.stmt (w m)) sc →
      payment (.stmt (holder "bytes" x v)) sc = payment (.stmt (w m)) sc → hoistCost C v ≤ hoistCost C m
  held : ∀ c c' m m' v x Γ sc, S (.requireReason c m) →
    Prepared C sc Γ (.requireReason c m) (.requireReason c' m') → R m' v →
      leading (.stmt (holder "string" x v)) sc = leading (.stmt (.requireReason c m)) sc →
      payment (.stmt (holder "string" x v)) sc = payment (.stmt (.requireReason c m)) sc →
      hoistCost C v ≤ max (hoistCost C c) (hoistCost C m)
/-- **`TieDrops` at `trailing C` is exactly these four**: `message`, `reason` and `read` hold in full,
whatever the reserved components are. -/
theorem tieDrops_iff : TieDrops C R S leading payment (trailing C) ↔ Residuals C R S leading payment where
  mp t := ⟨t.own, t.hoistOwn,
    fun w form m m' v x Γ sc s p out a b => (data_iff form x).mp (t.data w form m m' v x Γ sc s p out a b),
    fun c c' m m' v x Γ sc s p out a b => (held_iff x).mp (t.held c c' m m' v x Γ sc s p out a b)⟩
  mpr r :=
    { own := r.own, hoistOwn := r.hoistOwn
      message := fun c m sc _ _ => (trailing_scopeBounds C).2.2 c m sc
      reason := fun _ _ _ _ _ _ prep lit _ _ => reason_drops prep lit
      data := fun w form m m' v x Γ sc s p out a b =>
        (data_iff form x).mpr (r.data w form m m' v x Γ sc s p out a b)
      held := fun c c' m m' v x Γ sc s p out a b =>
        (held_iff x).mpr (r.held c c' m m' v x Γ sc s p out a b)
      read := fun c m x sc _ _ _ => read_drops c m x sc }
/-- **`own` and `clause` where the passes raise no cost**. -/
theorem trailing_restricted (C : Contract) : OwnBounds C (trailing C) ∧ ClauseBounds C (trailing C) :=
  have ⟨own, clause⟩ := refined_restricted C
  have le {e e₀ : RawExpr} {sc} (h : trailing C (.hoist e) sc ≤ trailing C (.hoist e₀) sc) :
      refined C (.hoist e) sc ≤ refined C (.hoist e₀) sc := by
    change 3 * _ + 0 ≤ 3 * _ + 0 at h; omega
  ⟨fun s s' Γ sc one prep e he ⟨e₀, h₀, low⟩ hq r hr =>
      of_refined (own s s' Γ sc one prep e he ⟨e₀, h₀, le low⟩ hq r hr),
    fun a a' c c' ss Γ sc prep e he hq r hr ⟨e₀, h₀, low⟩ =>
      of_refined (clause a a' c c' ss Γ sc prep e he hq r hr ⟨e₀, h₀, le low⟩)⟩
omit [FreshNames] in
/-- **`hoistOwn` at `Within C` where the passes raise no cost**, but for the `transfer` call. -/
theorem hoistOwn_restricted {s : RawStmt} {e : RawExpr} (one : hoistOnly sc s = true)
    (plain : direct s = false) (req : Requests C (Within C) e i)
    (low : ∃ e₀ ∈ s.exprs, trailing C (.hoist e) sc ≤ trailing C (.hoist e₀) sc) :
    trailing C i sc < trailing C (.stmt s) sc := by
  obtain ⟨e₀, h₀, low⟩ := low
  have a := refined_eq (C := C) (.hoist e) sc
  have b := refined_eq (C := C) (.hoist e₀) sc
  change 3 * _ + 0 ≤ 3 * _ + 0 at low
  have own : e₀ ∈ ElabV3.statementCallExprs s := by
    cases s <;> first | exact h₀ | cases plain | cases one
  have none : selfCall? s = none := by cases s <;> first | rfl | cases plain | cases one
  have := slack_hoist_le e sc; have := slack_hoist_le e₀ sc
  refine of_refined (transfer_stmt none (Nat.lt_of_le_of_lt (Try.request_le req)
    (Nat.lt_of_le_of_lt ?_ (hoist_descent (sc := sc) own (by rw [plain]; nofun)))))
  omega
/-- **Why the reverts have a level**: at a name, which the passes keep, a multiple of `refined C` plus
a term that agrees on the holder of that name and the statement does not drop. -/
theorem data_needs_level (C : Contract) (Γ : ECtx) (sc : ElabScope) (x y : String) (n : Nat)
    (b : Call → Nat) {w : RawExpr → RawStmt} (form : w = .revertReason ∨ w = .revertRaw)
    (flat : b (.stmt (holder "bytes" x (.name y))) = b (.stmt (w (.name y)))) :
    Prepared C sc Γ (w (.name y)) (w (.name y)) ∧
      ¬ n * refined C (.stmt (holder "bytes" x (.name y))) sc + b (.stmt (holder "bytes" x (.name y))) <
        n * refined C (.stmt (w (.name y))) sc + b (.stmt (w (.name y))) :=
  ⟨Passes.prepared ⟨_, _, _, (orderNamed_leaves sc.funs).2.1 y, (fnPure_other C Γ).2.1 y,
      (bytesPure_other C Γ).2.1 y, (narrowPure_other C _ Γ).2.1 y⟩ w form, by
    rw [flat, (refined_costs sc (.name y) _).2.1, (refined_costs sc (.name y) _).1 w form]
    exact Nat.lt_irrefl _⟩

/-! ## Where the others fail -/
/-- `x[y] == b` through the passes, for a `bytes32` `x`. -/
private def test : RawExpr := byteTest (.name "y")
private def lowered : RawExpr := .binop .eqB (byteAt (.name "y")) (.name "b")

private theorem test_ite (C : Contract) (sc : ElabScope) :
    Prepared C sc byteCtx (.ite test [] []) (.ite lowered [] []) :=
  byteTest_prepared (j := .name "y") (k := .name "y") [] [] rfl ((fnPure_other C byteCtx).2.1 "y")
    ((bytesPure_other C byteCtx).2.1 "y") (by simp only [RawExpr.hasIncDec, RawExpr.any]; rfl) rfl
    ((narrowPure_other C sc.unchecked byteCtx).2.1 "y")

private theorem test_passes (C : Contract) (sc : ElabScope) : Passes C sc byteCtx test lowered := by
  obtain ⟨s₁, s₂, s₃, h₁, h₂, h₃, h₄⟩ := test_ite C sc
  obtain ⟨a, r₁, h₁⟩ := StmtDecreases.bind_ok h₁; cases h₁
  obtain ⟨b, r₂, h₂⟩ := StmtDecreases.bind_ok h₂; cases h₂
  simp only [bytesStmt, RawStmt.mapExprsM, bind_assoc, pure_bind] at h₃
  obtain ⟨d, r₃, h₃⟩ := StmtDecreases.bind_ok h₃; cases h₃
  obtain ⟨_, r₄, h₄⟩ := StmtDecreases.bind_ok h₄; cases h₄
  exact ⟨a, b, d, r₁, r₂, r₃, r₄⟩
omit [FreshNames] in
/-- The reserved components charge nothing for either expression. -/
private theorem test_free (sc : ElabScope) : ∀ A, A = DispatchReserve.leading ∨ A = DispatchReserve.payment →
    exprPotential (A sc).w test = 0 ∧ exprPotential (A sc).w lowered = 0 ∧
      exprPotential (A sc).w (byteAt (.name "y")) = 0 := by
  have ⟨pay, count⟩ := DispatchReserve.reserved_passes (K := (· = callValueName))
    (fun f w eq => DispatchReserve.callable_written f w (.inl eq)) sc
  have paid (f) (h : f ∈ ["uint8", bytesIndexName]) := pay.free f
    (.fixed (by revert f; decide)) (by revert f; decide)
  have led (f) (h : f ∈ ["uint8", bytesIndexName]) := Nat.le_zero.mp
    (count.written f [] (.fixed (by revert f; decide)))
  simp only [OutputCodings.count, exprPotential, exprPotentials, OutputCodings.callWeights,
    hoistWeights, Nat.add_zero, List.forall_mem_cons] at paid led
  rintro A (rfl | rfl) <;>
    simp [test, lowered, byteTest, byteAt, DispatchReserve.held, DispatchReserve.scheme, exprPotential,
      exprPotentials, OutputCodings.callWeights, withCalls, hoistWeights, paid, led]
/-- A request below a statement at a tie of both reserved components, where `trailing C` does not drop. -/
def Stuck (C : Contract) (sc : ElabScope) (i : Call) (s : RawStmt) : Prop :=
  value DispatchReserve.leading i sc = value DispatchReserve.leading (.stmt s) sc ∧
    value DispatchReserve.payment i sc = value DispatchReserve.payment (.stmt s) sc ∧
      ¬ trailing C i sc < trailing C (.stmt s) sc
/-- **No drop at a tie of both reserved components**, in every contract and scope: below an `if`, for
a request of `e'`, and from a revert or `requireReason` to the holder of `e'`. -/
theorem sites_stuck (C : Contract) (sc : ElabScope) : ∃ e e' r,
    (Prepared C sc byteCtx (.ite e [] []) (.ite e' [] []) ∧ quiet e' = true ∧ r ∈ requests C e' ∧
      (∀ R, Requests C R e' (.hoist r)) ∧ Stuck C sc (.hoist r) (.ite e [] [])) ∧
    (∀ w, w = RawStmt.revertReason ∨ w = RawStmt.revertRaw → Prepared C sc byteCtx (w e) (w e') ∧
      ∀ x, Stuck C sc (.stmt (holder "bytes" x e')) (w e)) ∧
    Prepared C sc byteCtx (.requireReason e e) (.requireReason e' e') ∧
      ∀ x, Stuck C sc (.stmt (holder "string" x e')) (.requireReason e e) := by
  have p := test_passes C sc
  have big := sixteen_le_unit (C := C)
  have dear : 4 + (unit C * 1 + 0 + (unit C * 6 + 0 + 1)) ≤ hoistCost C lowered :=
    Nat.add_le_add_left (Nat.le_max_left ..) 4
  have light : hoistCost C test = 6 := rfl
  have ties (i s) (h : ∀ A, A = DispatchReserve.leading ∨ A = DispatchReserve.payment →
      value A i sc = value A (.stmt s) sc) (high : ¬ trailing C i sc < trailing C (.stmt s) sc) :
      Stuck C sc i s := ⟨h _ (.inl rfl), h _ (.inr rfl), high⟩
  have root {s} (A) (h : s.flatMapDeep DispatchReserve.roots = [] ∧ stmtCount s = 0) :
      value A (.stmt s) sc = LoopCodings.peak (exprPotential (A sc).w) s := by
    simp only [value, DispatchReserve.Scheme.weight, h, LoopCodings.most, Nat.max_zero, Nat.mul_zero,
      Nat.add_zero]
  refine ⟨test, lowered, byteAt (.name "y"),
    ⟨test_ite C sc, rfl, List.mem_cons_self, fun R => .operand List.mem_cons_self (.call ..),
      ties _ _ (fun A h => ?_) fun low => ?_⟩,
    fun w form => ⟨p.prepared w form, fun x => ties _ _ (fun A h => ?_) fun low => ?_⟩,
    p.require p, fun x => ties _ _ (fun A h => ?_) fun low => ?_⟩
  · have ⟨a, _, b⟩ := test_free sc A h
    rw [root A ⟨by rw [RawStmt.flatMapDeep_eq]; rfl, rfl⟩]
    show exprPotential (A sc).w (byteAt _) = max (exprPotential (A sc).w test) (max 0 0)
    rw [a, b]; rfl
  · have := refined_eq (C := C) (.hoist (byteAt (.name "y"))) sc
    have : 3 * (4 * _) + 0 < 3 * (4 * (1 + max (max (hoistCost C test) 0) (max 0 0))) + 0 := low
    rw [light] at this
    change 3 * (4 * (unit C * 1 + 0 + (unit C * 6 + 0 + 1))) + 0 < _ at this
    omega
  · have ⟨a, b, _⟩ := test_free sc A h
    rcases form with rfl | rfl <;>
      rw [root A ⟨by rw [RawStmt.flatMapDeep_eq]; rfl, rfl⟩, root A ⟨by rw [RawStmt.flatMapDeep_eq]; rfl, rfl⟩] <;>
      exact congrArg (max · 0) (b.trans a.symm)
  · have := (data_iff form x).mp low
    omega
  · have ⟨a, b, _⟩ := test_free sc A h
    rw [root A ⟨by rw [RawStmt.flatMapDeep_eq]; rfl, rfl⟩, root A ⟨by rw [RawStmt.flatMapDeep_eq]; rfl, rfl⟩]
    show max (exprPotential (A sc).w lowered) 0 =
      max (exprPotential (A sc).w test) (max (exprPotential (A sc).w test) 0)
    rw [a, b]; rfl
  · have := (held_iff x).mp low
    omega
/-- So `TieDrops` fails at the reserved components of `DispatchReserve`, whatever `R` and `S` are. -/
theorem not_tieDrops (C : Contract) (R : RawExpr → RawExpr → Prop) (S : RawStmt → Prop) :
    ¬ TieDrops C R S (value DispatchReserve.leading) (value DispatchReserve.payment) (trailing C) :=
  fun t =>
    have ⟨_, _, _, ⟨prep, calm, req, _, a, b, high⟩, _⟩ := sites_stuck C {funs := []}
    high (t.own _ _ _ _ rfl prep _ List.mem_cons_self calm _ req a b)
end TieSites

/-- info: 'Solidity.ElabKnotLaws.RankClosed.ReasonTrailing.tieDrops_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms tieDrops_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.ReasonTrailing.not_tieDrops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms not_tieDrops

end Solidity.ElabKnotLaws.RankClosed.ReasonTrailing

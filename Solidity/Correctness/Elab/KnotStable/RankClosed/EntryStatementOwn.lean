import Solidity.Correctness.Elab.KnotStable.RankClosed.AnyHoistV2
import Solidity.Correctness.Elab.KnotStable.RankClosed.DispatchReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.RefinedPotential
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementOwnCharges

/-!
# Statements whose own expressions generate statements: the bounds at two schemes

`rank A B q` compares `DispatchReserve.value` at two schemes, then a last component `q`.

| input of `AnyHoistV2` | neither scheme rises | the relation |
|---|---|---|
| `BranchBoundsV2` | `branch_stays` | `branchBounds`: in full |
| `HoistBoundsV2` | `hoist_stays` | `hoistBounds`: at `Covered` statements |
| `low` at one `transfer` | `hoist_stays` | `transfer_low`: if its operands are `Paid` |
| `low` at one lowered loop | `hoist_stays` | `loop_low`: if its clauses are `Paid` |

The last two are what `AnyHoistV2.anyTransferArgsV2` and `anyLoopV2` take at one statement.

**Assumed.** `Steady` and `Keeps` say what a scheme has to meet; `Keeps.keep`, `within` and `cheap` are
facts about the output relation. `LastDrops` lists the drops of `q`: every strict drop of `refined C`, and
four more, from `requireReason` to its two reverts and to a holder, and from `revertReason` or `revertRaw`
to a holder. No scheme and no `q` that meet them are given here. Where both schemes tie, `Paid` asks that
an expression as written is charged at least what hoisting the prepared one costs.
**`Solidity.Goals.elabKernelTotal` is not proved here.**
-/
namespace Solidity.ElabKnotLaws.RankClosed.EntryStatementOwn
open Semantics ElabV2 ElabV3 ElabAgree StmtDecreases
open RankPotential hiding charge roots Within
open HoistCallTailDecreases (Requests)
open LoopCodings (peak)
open StatementLexLift (Falls rel_iff stays_nat_iff)
open DispatchReserve (Scheme Light value roots)
open FreshCallValue (refined selfCall?)
open RefinedPotential (transfer_stmt)
open StmtArmConditional (StmtSelectedDecreasesAt)
open AnyHoistV2 (BranchBoundsV2 HoistBoundsV2)

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {S : RawStmt → Prop}
  {A B : ElabScope → Scheme} {q : Call → ElabScope → Nat} {sc sc' : ElabScope} {Γ : ECtx}
  {i : Call} {s s' : RawStmt} {e : RawExpr} {n : Nat}

/-! ## The conditions -/

/-- The rank of two schemes and a last component. -/
abbrev rank (A B : ElabScope → Scheme) (q : Call → ElabScope → Nat) : Call → ElabScope → (Nat × Nat) × Nat :=
  StatementLexLift.pair (StatementLexLift.pair (value A) (value B)) q

/-- What a scheme has to meet at the sites: names are free, `top` is not read, and the passes raise no
own expression above the costliest one of the statement. With `Keeps` it asks at all scopes what
`TryPushReserve.Keeps` asks at one, `passes` for each own expression only, and `light` besides. -/
structure Steady [FreshNames] (C : Contract) (A : ElabScope → Scheme) : Prop where
  light : ∀ sc, Light (A sc)
  top : ∀ sc, A {sc with top := false} = A sc
  passes : ∀ {sc Γ s s'}, Prepared C sc Γ s s' → ∀ e ∈ s'.exprs,
    exprPotential (A sc).w e ≤ peak (exprPotential (A sc).w) s

/-- What a scheme has to meet at the outputs of hoisting. `keep` is a fact about the output relation. -/
structure Keeps (C : Contract) (R : RawExpr → RawExpr → Prop) (A : ElabScope → Scheme) : Prop where
  requests : ∀ {e i}, Requests C R e i → ∀ sc, value A i sc ≤ value A (.hoist e) sc
  keep : ∀ sc e v, R e v → exprPotential (A sc).w v ≤ exprPotential (A sc).w e

/-- **The drops of the last component that are used**: each strict drop of `refined C`; from a
`requireReason` to its revert, for a prepared literal and for the name of a holder; and to a holder, from
`revertReason` or `revertRaw` if its value costs no more than the thrown data, and from `requireReason` if
it costs no more than the dearer of condition and reason. -/
structure LastDrops [FreshNames] (C : Contract) (q : Call → ElabScope → Nat) : Prop where
  refined : ∀ {i j sc sc'}, refined C i sc < refined C j sc' → q i sc < q j sc'
  reason : ∀ {c c' m m' Γ sc}, Prepared C sc Γ (.requireReason c m) (.requireReason c' m') →
    m'.bytesLit?.isSome = true →
    q (.stmt (.revertReason m')) {sc with top := false} < q (.stmt (.requireReason c m)) sc
  read : ∀ c m x sc,
    q (.stmt (.revertReason (.name x))) {sc with top := false} < q (.stmt (.requireReason c m)) sc
  data : ∀ w, w = RawStmt.revertReason ∨ w = RawStmt.revertRaw → ∀ m v x sc,
    hoistCost C v ≤ hoistCost C m → q (.stmt (holder "bytes" x v)) sc < q (.stmt (w m)) sc
  held : ∀ c m v x sc, hoistCost C v ≤ max (hoistCost C c) (hoistCost C m) →
    q (.stmt (holder "string" x v)) sc < q (.stmt (.requireReason c m)) sc

/-- **The condition on one prepared expression** `e` of the statement `s`: if both components tie, the
statement was written with an expression that is charged at least what hoisting `e` costs. -/
def Paid (C : Contract) (A B : ElabScope → Scheme) (sc : ElabScope) (s : RawStmt) (e : RawExpr) : Prop :=
  value A (.hoist e) sc = value A (.stmt s) sc → value B (.hoist e) sc = value B (.stmt s) sc →
    ∃ e₀ ∈ statementCallExprs s, hoistCost C e ≤ RankPotential.charge C sc (direct s) e₀

/-- The statements whose prepared own expressions are all `Paid`, in every scope. -/
def Covered [FreshNames] (C : Contract) (A B : ElabScope → Scheme) (s : RawStmt) : Prop :=
  ∀ Γ sc s', Prepared C sc Γ s s' → ∀ e ∈ s'.exprs, Paid C A B sc s e

/-- The prepared receiver and arguments of `e.transfer(as);` at `sc` are `Paid`. -/
def OperandsPaid [FreshNames] (C : Contract) (A B : ElabScope → Scheme) (e : RawExpr) (as : List RawExpr)
    (sc : ElabScope) : Prop :=
  ∀ Γ e' as', Prepared C sc Γ (.call (.field e "transfer") as) (.call (.field e' "transfer") as') →
    ∀ x, x = e' ∨ x ∈ as' → Paid C A B sc (.call (.field e "transfer") as) x

/-- The prepared condition and clauses of a lowered loop at `sc` are `Paid`. -/
def ClausesPaid [FreshNames] (C : Contract) (A B : ElabScope → Scheme) (a : RawLoopSpec) (c : RawExpr)
    (ss : List RawStmt) (sc : ElabScope) : Prop :=
  ∀ Γ a' c', Prepared C sc Γ (.loop a c ss) (.loop a' c' ss) →
    ∀ e ∈ loopHoists a' c', Paid C A B sc (.loop a c ss) e

section Low
variable [FreshNames] {α : Type} [WellFoundedRelation α]

/-- The hypothesis `low` of `AnyHoistV2.anyTransferArgsV2`: that of `AnyHoistV2.transfer` at one statement
and one scope. -/
def TransferLow (C : Contract) (R : RawExpr → RawExpr → Prop) (p : Call → ElabScope → α) (e : RawExpr)
    (as : List RawExpr) (sc : ElabScope) : Prop :=
  ∀ Γ e' as', Prepared C sc Γ (.call (.field e "transfer") as) (.call (.field e' "transfer") as') →
    ∀ i, (Requests C R e' i ∨ ∃ a ∈ as', Requests C R a i) →
      WellFoundedRelation.rel (p i sc) (p (.stmt (.call (.field e "transfer") as)) sc)

/-- The hypothesis `low` of `AnyHoistV2.anyLoopV2`: that of `AnyHoistV2.loweredLoop` at one loop and one
scope. -/
def LoopLow (C : Contract) (R : RawExpr → RawExpr → Prop) (p : Call → ElabScope → α) (a : RawLoopSpec)
    (c : RawExpr) (ss : List RawStmt) (sc : ElabScope) : Prop :=
  ∀ Γ a' c', Prepared C sc Γ (.loop a c ss) (.loop a' c' ss) → ∀ e ∈ loopHoists a' c',
    ∀ i, Requests C R e i → WellFoundedRelation.rel (p i sc) (p (.stmt (.loop a c ss)) sc)

section
variable [DecidableRel (WellFoundedRelation.rel (α := α))] {p : Call → ElabScope → α}
  (out : AnyHoistV2.WithinV2 C R p) (b : BranchBoundsV2 C p)

/-- At one statement they are what the drops of `AnyHoistV2` take. -/
example (e as sc st memo) (t : TransferLow C R p e as sc) :
    StmtSelectedDecreasesAt C p (.call (.field e "transfer") as) sc st memo :=
  AnyHoistV2.anyTransferArgsV2 out e as sc st memo t

example (a c ss sc st memo) (l : LoopLow C R p a c ss sc) :
    StmtSelectedDecreasesAt C p (.loop a c ss) sc st memo :=
  AnyHoistV2.anyLoopV2 b out a c ss sc st memo l

/-- At every statement they are what its two fields take. -/
example (t : ∀ e as sc, TransferLow C R p e as sc) (l : ∀ a c ss sc, LoopLow C R p a c ss sc) :
    (∀ e as, StatementCasesV2.Always C p (.call (.field e "transfer") as)) ∧
      ∀ a c ss, StatementCasesV2.Always C p (.loop a c ss) :=
  ⟨AnyHoistV2.transfer out fun e as Γ e' as' sc => t e as sc Γ e' as',
    AnyHoistV2.loweredLoop b out fun a c ss Γ a' c' sc => l a c ss sc Γ a' c'⟩
end
end Low

/-! ## One component -/

/-- A statement of one expression, without a call statement. -/
private theorem flat {m : RawExpr} (h : exprPotential (A sc).w m ≤ n) :
    value A (.stmt (.revertReason m)) sc ≤ n ∧ ∀ T x, value A (.stmt (holder T x m)) sc ≤ n := by
  have one {s : RawStmt} (count : ElabLoopMeasure.stmtCount s = 0) (exprs : s.exprs = [m])
      (none : roots s = []) (blocks : s.blocks = []) : value A (.stmt s) sc ≤ n :=
    DispatchReserve.Fits.value ⟨count, DispatchReserve.weight_le.mpr
      ⟨by simpa [exprs] using h, by rw [none]; exact Nat.zero_le _, by rw [blocks]; nofun⟩⟩
  exact ⟨one rfl rfl rfl rfl, fun _ _ => one rfl rfl rfl rfl⟩

/-- An own expression costs at most the statement. -/
private theorem own_le (h : exprPotential (A sc).w e ≤ peak (exprPotential (A sc).w) s) :
    value A (.hoist e) sc ≤ value A (.stmt s) sc :=
  Nat.le_trans h (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_add_right _ _))

/-- **What a lowered loop hoists** costs at most its costliest own expression, at any light scheme;
`StatementOwnCharges.loopHoists_cost` is this for the weights of the payment, and
`StatementCodings.loopHoists_le` bounds what `requests` lists instead. -/
theorem loopHoists_le (L : Light (A sc)) (a : RawLoopSpec) (c : RawExpr) (ss : List RawStmt)
    (all : ∀ e ∈ (RawStmt.loop a c ss).exprs, exprPotential (A sc).w e ≤ n) :
    ∀ e ∈ loopHoists a c, exprPotential (A sc).w e ≤ n := by
  have andAll (es : List RawExpr) (c : RawExpr) (h : ∀ e ∈ es, exprPotential (A sc).w e ≤ n)
      (hc : exprPotential (A sc).w c ≤ n) : exprPotential (A sc).w (RawExpr.andAll es c) ≤ n := by
    induction es with
    | nil => exact hc
    | cons e es ih =>
      have := h e (.head _); have := ih fun e he => h e (.tail _ he)
      have := L.binary .and nofun
      simp only [RawExpr.andAll, List.foldr_cons, exprPotential] at *; omega
  simp only [RawStmt.exprs, RawLoopSpec.exprs] at all
  have clauses (inv : List RawExpr) (hi : ∀ i ∈ inv, i ∈ a.inv ∨ i = .bool true) :
      ∀ e ∈ clauseHoists { a with inv }, exprPotential (A sc).w e ≤ n := by
    have low (i) (h : i ∈ inv) : exprPotential (A sc).w i ≤ n := by
      rcases hi i h with h | rfl
      · exact all i (by simp [h])
      · simp only [exprPotential, L.atom]; exact Nat.zero_le _
    intro e he
    simp only [clauseHoists, List.mem_append] at he
    rcases he with he | he | he
    · cases inv with
      | nil => cases he
      | cons i is =>
        cases List.mem_singleton.mp he
        refine andAll _ _ (fun e he => low e (List.dropLast_subset _ he)) (low _ ?_)
        rw [List.getLast?_eq_getLast (List.cons_ne_nil i is)]
        exact List.getLast_mem _
    · split at he
      · rename_i ds dec
        exact Nat.le_trans (part_potential_le _ (.tuple ds) e he) (all _ (by simp [dec]))
      · exact all e (by simp only [List.mem_append]; simp_all)
    · exact all e (by simp only [List.mem_append]; simp_all)
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · exact all _ (by simp)
  · unfold loopNormal at he
    split at he <;> exact clauses _ (by simp +contextual) e he

section Stays
variable [FreshNames]

/-- A prepared own expression costs at most the statement. -/
private theorem Steady.own (a : Steady C A) (prep : Prepared C sc Γ s s') (he : e ∈ s'.exprs) :
    value A (.hoist e) sc ≤ value A (.stmt s) sc := own_le (a.passes prep e he)

/-- What a prepared lowered loop hoists costs at most the loop. -/
private theorem Steady.loop (a : Steady C A) {i i' : RawLoopSpec} {c c' : RawExpr} {ss : List RawStmt}
    (prep : Prepared C sc Γ (.loop i c ss) (.loop i' c' ss)) (he : e ∈ loopHoists i' c') :
    value A (.hoist e) sc ≤ value A (.stmt (.loop i c ss)) sc :=
  own_le (loopHoists_le (a.light sc) i' c' ss (a.passes prep) e he)

/-- The receiver and the arguments of a prepared `transfer` cost at most the statement. -/
private theorem Steady.transfer (a : Steady C A) {e e' x : RawExpr} {as as' : List RawExpr}
    (prep : Prepared C sc Γ (.call (.field e "transfer") as) (.call (.field e' "transfer") as'))
    (hx : x = e' ∨ x ∈ as') : value A (.hoist x) sc ≤ value A (.stmt (.call (.field e "transfer") as)) sc := by
  rcases hx with rfl | hx
  · exact Nat.le_trans (part_potential_le (A sc).w (.field x "transfer") x List.mem_cons_self)
      (a.own prep List.mem_cons_self)
  · exact a.own prep (List.mem_cons_of_mem _ hx)

/-- **A steady component does not rise at the four sites of `BranchBoundsV2`.** The first two are
`StatementStructuralReserve.branch` and `.body` without its condition on the readers of `checked` and
`unchecked` (`Kept`).
`StatementOwnReserve.leading_reserved` and `payment_reserved` have the last two at their two charges, the
fourth for a literal reason only. -/
theorem branch_stays (a : Steady C A) :
    (∀ c t e sc, ∀ s, s ∈ t ∨ s ∈ e →
      value A (.stmt s) {sc with top := false} ≤ value A (.stmt (.ite c t e)) sc) ∧
    (∀ i c ss sc, ∀ t ∈ ss, value A (.stmt t) {sc with top := false} ≤ value A (.stmt (.loop i c ss)) sc) ∧
    (∀ c m sc, value A (.stmt (.revertMsg m)) {sc with top := false} ≤ value A (.stmt (.requireMsg c m)) sc) ∧
    ∀ c c' m m' Γ sc, Prepared C sc Γ (.requireReason c m) (.requireReason c' m') →
      value A (.stmt (.revertReason m')) {sc with top := false} ≤ value A (.stmt (.requireReason c m)) sc := by
  refine ⟨fun c t e sc s hs => ?_, fun i c ss sc t ht =>
    DispatchReserve.nested_le (b := ss) List.mem_cons_self ht (a.top sc), fun _ _ _ =>
      DispatchReserve.Fits.value ⟨rfl, DispatchReserve.weight_le.mpr ⟨nofun, Nat.zero_le _, nofun⟩⟩,
    fun c c' m m' Γ sc prep => (flat (by
      rw [a.top]; exact own_le (a.passes prep m' (by simp [RawStmt.exprs])))).1⟩
  rcases hs with hs | hs
  · exact DispatchReserve.nested_le (b := t) (by simp [RawStmt.blocks]) hs (a.top sc)
  · exact DispatchReserve.nested_le (b := e) (by simp [RawStmt.blocks]) hs (a.top sc)

/-- **Nor at the sites of `HoistBoundsV2` and of the two inputs `low`**, for every statement: `own` and
the loop, the holders and the revert that reads one, and the operands of `transfer`.
`StatementOwnReserve.leading_reserved` and `payment_reserved` have the own expressions, the thrown data and
the holders at their two charges; this is for any scheme, with the loop and `transfer` besides. -/
theorem hoist_stays (a : Steady C A) (ka : Keeps C R A) :
    StatementOwnCharges.HoistStays C R S (value A) ∧ StatementOwnCharges.HolderStays C R S (value A) ∧
    ∀ e as Γ e' as' sc,
      Prepared C sc Γ (.call (.field e "transfer") as) (.call (.field e' "transfer") as') →
      ∀ i, (Requests C R e' i ∨ ∃ a ∈ as', Requests C R a i) →
        value A i sc ≤ value A (.stmt (.call (.field e "transfer") as)) sc := by
  have hold {sc Γ s s' m' v} (prep : Prepared C sc Γ s s') (he : m' ∈ s'.exprs) (out : R m' v) (T x) :
      value A (.stmt (holder T x v)) sc ≤ value A (.stmt s) sc :=
    (flat (Nat.le_trans (ka.keep sc _ _ out) (a.own prep he))).2 T x
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact fun s s' Γ sc _ _ prep e he i req =>
      stays_nat_iff.mpr (Nat.le_trans (ka.requests req sc) (a.own prep he))
  · exact fun i i' c c' ss Γ sc _ prep e he j req =>
      stays_nat_iff.mpr (Nat.le_trans (ka.requests req sc) (a.loop prep he))
  · exact fun w form m m' v x Γ sc _ prep out => stays_nat_iff.mpr
      (hold prep (by rcases form with rfl | rfl <;> simp [RawStmt.exprs]) out _ x)
  · exact fun c c' m m' v x Γ sc _ prep out =>
      stays_nat_iff.mpr (hold prep (by simp [RawStmt.exprs]) out _ x)
  · exact fun c m x sc _ => stays_nat_iff.mpr (flat (by
      simp only [exprPotential, (a.light _).atom]; exact Nat.zero_le _)).1
  · rintro e as Γ e' as' sc prep i (req | ⟨x, hx, req⟩)
    · exact Nat.le_trans (ka.requests req sc) (a.transfer prep (.inl rfl))
    · exact Nat.le_trans (ka.requests req sc) (a.transfer prep (.inr hx))
end Stays

/-! ## Both components, before the last -/

/-- **The rule at a site**: neither component rises, and the last one drops where both tie. -/
private theorem falls {m₁ m₂ m₃ : Nat} (first : value A i sc ≤ m₁) (second : value B i sc ≤ m₂)
    (last : value A i sc = m₁ → value B i sc = m₂ → q i sc < m₃) :
    Falls (StatementLexLift.pair (value A) (value B)) q i sc (m₁, m₂) m₃ := by
  rcases Nat.lt_or_eq_of_le first with less | eq
  · exact .first (rel_iff.mpr (.first less))
  rcases Nat.lt_or_eq_of_le second with less | eq'
  · exact .first (rel_iff.mpr (.inr ⟨eq, less⟩))
  · exact .inr ⟨Prod.ext eq eq', last eq eq'⟩

/-- **A request of hoisting** falls below a statement that covers and pays for the expression. -/
private theorem request_falls (last : ∀ {i j sc sc'}, refined C i sc < refined C j sc' → q i sc < q j sc')
    (a : Keeps C R A) (b : Keeps C R B) (within : ∀ e v, R e v → RankPotential.Within C e v)
    (other : selfCall? s = none) (first : value A (.hoist e) sc ≤ value A (.stmt s) sc)
    (second : value B (.hoist e) sc ≤ value B (.stmt s) sc) (paid : Paid C A B sc s e)
    (req : Requests C R e i) :
    Falls (StatementLexLift.pair (value A) (value B)) q i sc (value A (.stmt s) sc, value B (.stmt s) sc)
      (q (.stmt s) sc) := by
  have la := a.requests req sc
  have lb := b.requests req sc
  refine falls (Nat.le_trans la first) (Nat.le_trans lb second) fun ta tb => ?_
  obtain ⟨e₀, own, le⟩ := paid (Nat.le_antisymm first (ta ▸ la)) (Nat.le_antisymm second (tb ▸ lb))
  exact last (transfer_stmt other (Nat.lt_of_le_of_lt (Nat.le_trans
    (Try.request_le (TailLexLift.requests_mono within req)) le) (charge_lt_stmtCost own)))

section Bounds
variable [FreshNames] (a : Steady C A) (b : Steady C B) (last : LastDrops C q)
include a b last

/-- **`BranchBoundsV2` at the rank**, in full. -/
theorem branchBounds : BranchBoundsV2 C (rank A B q) := by
  have ⟨scope, body, message⟩ := RefinedPotential.refined_scopeBounds C
  have ⟨a₁, a₂, a₃, a₄⟩ := branch_stays a
  have ⟨b₁, b₂, b₃, b₄⟩ := branch_stays b
  exact AnyHoistV2.branchBoundsV2_pair.mpr
    ⟨fun c t e sc s hs => falls (a₁ c t e sc s hs) (b₁ c t e sc s hs) fun _ _ =>
        last.refined (scope.branch c t e sc s hs),
      fun i c ss sc t ht => falls (a₂ i c ss sc t ht) (b₂ i c ss sc t ht) fun _ _ =>
        last.refined (body i c ss sc t ht),
      fun c m sc => falls (a₃ c m sc) (b₃ c m sc) fun _ _ => last.refined (message c m sc),
      fun c c' m m' Γ sc prep lit => falls (a₄ c c' m m' Γ sc prep) (b₄ c c' m m' Γ sc prep) fun _ _ =>
        last.reason prep lit⟩

variable (ka : Keeps C R A) (kb : Keeps C R B) (within : ∀ e v, R e v → RankPotential.Within C e v)
include ka kb within

/-- **`HoistBoundsV2` at the rank**, for the statements that are `Covered`. -/
theorem hoistBounds (cheap : ∀ e v, R e v → hoistCost C v ≤ hoistCost C e)
    (covered : ∀ s, S s → Covered C A B s) : HoistBoundsV2 C R (rank A B q) S := by
  obtain ⟨-, a₃, -⟩ := hoist_stays (S := S) a ka
  obtain ⟨-, b₃, -⟩ := hoist_stays (S := S) b kb
  have pay {sc Γ s s' m' v} (hs : S s) (prep : Prepared C sc Γ s s') (he : m' ∈ s'.exprs) (out : R m' v)
      (T x) (ta : value A (.stmt (holder T x v)) sc = value A (.stmt s) sc)
      (tb : value B (.stmt (holder T x v)) sc = value B (.stmt s) sc) :
      ∃ e₀ ∈ statementCallExprs s, hoistCost C v ≤ RankPotential.charge C sc (direct s) e₀ := by
    have la := (flat (ka.keep sc _ _ out)).2 T x
    have lb := (flat (kb.keep sc _ _ out)).2 T x
    obtain ⟨e₀, own, le⟩ := covered s hs _ _ _ prep _ he
      (Nat.le_antisymm (a.own prep he) (ta ▸ la)) (Nat.le_antisymm (b.own prep he) (tb ▸ lb))
    exact ⟨e₀, own, Nat.le_trans (cheap _ _ out) le⟩
  refine AnyHoistV2.hoistBoundsV2_pair.mpr ⟨?_, ?_, ?_, ?_⟩
  · intro s s' Γ sc hs one prep e he i req
    exact request_falls last.refined ka kb within
      (by unfold hoistOnly at one; split at one <;> first | rfl | cases one)
      (a.own prep he) (b.own prep he) (covered s hs _ _ _ prep e he) req
  · intro w form m m' v x Γ sc hs prep out
    refine falls (stays_nat_iff.mp (a₃.data w form m m' v x Γ sc hs prep out))
      (stays_nat_iff.mp (b₃.data w form m m' v x Γ sc hs prep out)) fun ta tb => ?_
    obtain ⟨e₀, own, le⟩ :=
      pay hs prep (by rcases form with rfl | rfl <;> simp [RawStmt.exprs]) out _ x ta tb
    refine last.data w form m v x sc ?_
    rcases form with rfl | rfl <;> (cases List.mem_singleton.mp own; exact le)
  · intro c c' m m' v x Γ sc hs prep out
    refine falls (stays_nat_iff.mp (a₃.held c c' m m' v x Γ sc hs prep out))
      (stays_nat_iff.mp (b₃.held c c' m m' v x Γ sc hs prep out)) fun ta tb => last.held c m v x sc ?_
    obtain ⟨e₀, own, le⟩ := pay hs prep (by simp [RawStmt.exprs]) out _ x ta tb
    simp only [statementCallExprs, RawStmt.exprs, List.mem_cons, List.not_mem_nil, or_false] at own
    rcases own with rfl | rfl
    · exact Nat.le_trans le (Nat.le_max_left _ _)
    · exact Nat.le_trans le (Nat.le_max_right _ _)
  · exact fun c m x sc hs => falls (stays_nat_iff.mp (a₃.read c m x sc hs))
      (stays_nat_iff.mp (b₃.read c m x sc hs)) fun _ _ => last.read c m x sc

/-- **The input `low` at one `transfer`** whose prepared receiver and arguments are `Paid`. -/
theorem transfer_low {as : List RawExpr} (paid : OperandsPaid C A B e as sc) :
    TransferLow C R (rank A B q) e as sc := by
  intro Γ e' as' prep i req
  have go {x} (hx : x = e' ∨ x ∈ as') (req : Requests C R x i) := rel_iff.mpr
    (request_falls last.refined ka kb within rfl (a.transfer prep hx) (b.transfer prep hx)
      (paid Γ e' as' prep x hx) req)
  rcases req with req | ⟨x, hx, req⟩
  · exact go (.inl rfl) req
  · exact go (.inr hx) req

/-- **The input `low` at one lowered loop** whose prepared condition and clauses are `Paid`. -/
theorem loop_low {i : RawLoopSpec} {c : RawExpr} {ss : List RawStmt} (paid : ClausesPaid C A B i c ss sc) :
    LoopLow C R (rank A B q) i c ss sc := by
  intro Γ i' c' prep e he j req
  exact rel_iff.mpr (request_falls last.refined ka kb within rfl (a.loop prep he) (b.loop prep he)
    (paid Γ i' c' prep e he) req)
end Bounds

/-- For a statement that is not an assignment or a call statement, `Covered` holds where the passes make
no own expression dearer than one that was written. -/
theorem covered_of_kept [FreshNames] (plain : direct s = false)
    (kept : ∀ Γ sc s', Prepared C sc Γ s s' → ∀ e ∈ s'.exprs,
      ∃ e₀ ∈ statementCallExprs s, hoistCost C e ≤ hoistCost C e₀) : Covered C A B s :=
  fun Γ sc s' prep e he _ _ => by
    obtain ⟨e₀, own, le⟩ := kept Γ sc s' prep e he
    exact ⟨e₀, own, by rw [plain]; exact le⟩

/-- The passes keep a conditional and a lowered loop on a name. -/
private theorem name_kept [FreshNames] (y : String) {s : RawStmt}
    (form : s = .ite (.name y) [] [] ∨ s = .loop {} (.name y) []) : Prepared C sc Γ s s := by
  refine ⟨s, s, s, ?_, ?_, ?_, ?_⟩ <;> rcases form with rfl | rfl
  all_goals simp only [bytesStmt, RawStmt.mapExprsM, (orderNamed_leaves sc.funs).2.1, (fnPure_other C Γ).2.1,
    (bytesPure_other C Γ).2.1, (narrowPure_other C sc.unchecked Γ).2.1]
  all_goals rfl

/-- **`Covered` is met** at any two schemes, by `if (y) {}`. -/
example [FreshNames] (y : String) : Covered C A B (.ite (.name y) [] []) :=
  covered_of_kept rfl fun _ _ _ prep e he => by
    cases prepared_unique prep (name_kept y (.inl rfl)); exact ⟨e, he, Nat.le_refl _⟩

/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementOwn.branchBounds' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms branchBounds
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementOwn.hoistBounds' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms hoistBounds
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementOwn.transfer_low' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms transfer_low
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementOwn.loop_low' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms loop_low
end Solidity.ElabKnotLaws.RankClosed.EntryStatementOwn

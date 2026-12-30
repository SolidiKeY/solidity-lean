import Solidity.Correctness.Elab.KnotStable.RankClosed.AnyHoistV2
import Solidity.Correctness.Elab.KnotStable.RankClosed.DecodeDeclaredSlice
import Solidity.Correctness.Elab.KnotStable.RankClosed.RaisedEntry
import Solidity.Correctness.Elab.KnotStable.RankClosed.ReasonTrailing
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementOwnCharges
import Solidity.Correctness.Elab.KnotStable.RankClosed.TryPushReserve

/-!
# Statements whose own expressions generate statements, at the entry rank

`rank A B q` compares `DispatchReserve.value` at two schemes, then a last component `q`. The entry rank
has the schemes `leading` (reserve 1 over `DecodeDeclaredSlice.leadV2`) and `payment` (reserve 3 over
`sliced hoistWeights.call`), each charging a call and a head alike and raising the names in `K sc`.

| input of `AnyHoistV2` | neither scheme rises | the relation |
|---|---|---|
| `BranchBoundsV2` | `branch_stays` | `branchBounds`, `entry_branch`: in full |
| `HoistBoundsV2` | `hoist_stays` | `hoistBounds`, `entry_hoist`: at `Covered` statements |
| `low` at one `transfer` | `hoist_stays` | `transfer_low`, `entry_transfer`: if its operands are `Paid` |
| `low` at one lowered loop | `hoist_stays` | `loop_low`, `entry_loop`: if its clauses are `Paid` |

The last two are what `AnyHoistV2.anyTransferArgsV2` and `anyLoopV2` take at one statement. The fields
`transfer` and `loweredLoop` take them at every statement, which fails for the `q` below; for `transfer`, in a
contract without a function of that name.

**Conditions.** `Steady` and `Keeps` say what a scheme has to meet. For charges that may read the scope but
not `top`, where a call of a name that the passes write is free, `steady` gives the first, and `keeps` the
second if the outputs of hoisting are charged no more than their sources. Of `K` only that is asked: it
holds no name of `TryPushCodings.Written` and does not read `top`.

**Hypotheses.** `Outputs` holds the facts about the output relation, which `et3r-rank-open-discharge` is
to supply. `LastDrops` lists the drops of `q`: every strict drop of `refined C`, and four more, from
`requireReason` to its two reverts and to a holder, and from `revertReason` or `revertRaw` to a holder. Those are apart because `refined C` can
tie there (`holder_ties`; `StatementOwnCharges.reason_fails` has the tie of the part that it refines).

**At landed components.** `raisedRank C` takes `RaisedEntry.Raised` for `K`, which holds no written name
(`RaisedEntry.raised_written`) and does not read `top`, and `ReasonTrailing.trailing C` for `q`, which has the
`LastDrops` (`trailing_last`). So `BranchBoundsV2` holds there without a hypothesis (`raised_branch`), and the
other inputs under `Outputs`, at `Covered` statements and `Paid` expressions (`raised_inputs`). It is not
the final rank: what is false below is false there (`raised_fails`), so its last component has to change.

**What is false.** Where both schemes tie, `Paid` asks that an expression as written is charged at least
what hoisting the prepared one costs. Without it the bounds fail for every `q` that keeps the strict drops
of `refined C`, whatever the output relation:

| false | statement form | the strict drop of `refined C` that `q` keeps |
|---|---|---|
| `HoistBoundsV2` where `S` has the form (`own_fails`) | `if (x[y] == b) {}`, `x` a `bytes32` | from the hoist of `uint8(#bytesIndex(x, y, 32))` to the statement |
| `low` of `loweredLoop` (`loop_fails`) | the lowered `while (x[y] == b) {}` | from a hoist that a prepared clause requests to the loop |
| `low` of `transfer` (`transfer_fails`) | `msg.sender.transfer(f())`, `f` declared, no function `transfer` | from the hoist of `f()` to the statement |

The theorems ask that `q` keeps all strict drops of `refined C`; each proof uses the one in its row. In the
first two rows the passes write a conversion that is free at both schemes and dearer at `refined C`. In the
third they change nothing, and `refined C` charges the statement for the arguments of `f` alone. All three
are asked for by the inputs of `StatementClosed.selected`: `hoist` at `Chosen`, `Own.loweredLoop` and
`Own.transfer`. So these inputs are not all met at such a rank.

`entry_fails` has these at the entry rank. They refute statements about the rank, not a run of the
elaborator. What is left are the statements outside `Covered` and `Paid`. At the three examples a
last component has to give up some strict drops of `refined C`, so `LastDrops.refined` has to be weakened
with it, for example by charging what the passes write, and a declared call in `transfer` for more than
its arguments. Whether that is enough is not shown.
**`Solidity.Goals.elabKernelTotal` is not proved here.**
-/
namespace Solidity.ElabKnotLaws.RankClosed.EntryStatementOwn
open Semantics ElabV2 ElabV3 ElabAgree StmtDecreases
open RankPotential hiding charge roots Within
open HoistCallTailDecreases (Requests)
open LoopCodings (most peak peak_le)
open LoopPayment (hoistWeights)
open OutputCodings (count)
open SlicePayment (cost paymentAt sliced)
open StatementLexLift (Falls rel_iff stays_nat_iff)
open TryPushCodings (asked Written)
open DispatchReserve (Scheme Light scheme scheme_light value roots charge)
open FreshCallValue (refined selfCall?)
open RefinedPotential (transfer_stmt refined_eq slack_hoist_le)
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

/-! ## The schemes -/

section Schemes
variable {c h : ElabScope → String → Nat} {p p₁ p₂ : DispatchReserve.Part}
  {c₁ c₂ h₁ h₂ : ElabScope → String → Nat}

/-- The passes raise no own expression, calls being free on the names that they write. -/
private theorem passes_le [FreshNames] (free : ∀ sc f, Written f → c sc f = 0)
    (prep : Prepared C sc Γ s s') (e) (he : e ∈ s'.exprs) :
    exprPotential (scheme (c sc) (h sc) p).w e ≤ peak (exprPotential (scheme (c sc) (h sc) p).w) s := by
  refine Nat.le_trans (StatementCodings.expr_le he) ?_
  cases p with
  | payment => exact PassPaymentCharges.prepared_peak ⟨fun f hf _ => free sc f hf⟩ prep
  | leading => exact PassCodings.prepared_peak (TryPushCodings.count_conditions (free sc)) prep

/-- **Both parts are steady**, at charges that do not read `top`, calls being free on the names that the
passes write. The heads may cost anything. -/
theorem steady [FreshNames] (free : ∀ sc f, Written f → c sc f = 0)
    (top : ∀ sc, c {sc with top := false} = c sc ∧ h {sc with top := false} = h sc) :
    Steady C fun sc => scheme (c sc) (h sc) p where
  light _ := scheme_light ..
  top sc := by simp only [(top sc).1, (top sc).2]
  passes := passes_le free

/-- **Both parts keep the requests of hoisting**, where its outputs are charged no more than their
sources: `out` is not proved here. `TryPushReserve.leading_keeps` and `payment_keeps` are the case of the
reserve at `#callValue` alone. -/
theorem keeps (free : ∀ sc f, Written f → c sc f = 0) (out : ∀ sc e v, R e v →
      exprPotential (scheme (c sc) (h sc) p).w v ≤ exprPotential (scheme (c sc) (h sc) p).w e) :
    Keeps C R fun sc => scheme (c sc) (h sc) p where
  keep := out
  requests {e i} req sc := by
    have shape := TryPushReserve.request_rootless req
    cases p with
    | payment =>
      have low : paymentAt (c sc) i sc ≤ cost (c sc) e := stays_nat_iff.mp
        (LoopPaymentCharges.requests_stays (sc := sc) (sc' := sc) (free sc _ (.fixed (by decide)))
          (out sc) req)
      rcases shape with ⟨a, rfl⟩ | ⟨s, rfl, none⟩
      · exact low
      · refine Nat.le_trans (Nat.le_of_eq ?_) low
        simp only [value, Scheme.weight, none, most, Nat.max_zero]
        show _ + 1 * _ = peak _ s + _
        rw [Nat.one_mul]; rfl
    | leading =>
      have low : asked (count (c sc)) i ≤ count (c sc) e :=
        TryPushCodings.requests_le (TryPushCodings.count_conditions (free sc)) (out sc) req
      rcases shape with ⟨a, rfl⟩ | ⟨s, rfl, none⟩
      · exact low
      · refine Nat.le_trans (Nat.le_of_eq ?_) low
        simp only [value, Scheme.weight, none, most, Nat.max_zero]
        show _ + 0 * _ = _
        rw [Nat.zero_mul]; rfl

/-! ## Where the drop is false -/

/-- The test `x[y] == b`, as written, is free at both parts. -/
private theorem byteTest_free (c h : String → Nat) :
    exprPotential (scheme c h p).w (byteTest (.name "y")) = 0 := by cases p <;> rfl

/-- No drop where both components tie and the last one rises. -/
private theorem not_below {j : Call} (first : value A i sc = value A j sc)
    (second : value B i sc = value B j sc) (up : q j sc < q i sc) :
    ¬ WellFoundedRelation.rel (rank A B q i sc) (rank A B q j sc) := fun h => by
  rcases rel_iff.mp h with h | ⟨-, h⟩
  · rcases rel_iff.mp h with h | ⟨-, h⟩
    · exact Nat.ne_of_lt h first
    · exact Nat.ne_of_lt h second
  · exact Nat.lt_asymm h up

/-- `refined C` rises to a hoist wherever the landed potential does. -/
private theorem refined_up (up : potential C (.stmt s) sc < potential C (.hoist e) sc) :
    refined C (.stmt s) sc < refined C (.hoist e) sc := by
  have := refined_eq (C := C) (.stmt s) sc; have := refined_eq (C := C) (.hoist e) sc
  have := slack_hoist_le e sc; omega

variable [FreshNames] (free₁ : ∀ sc f, Written f → c₁ sc f = 0) (free₂ : ∀ sc f, Written f → c₂ sc f = 0)
  (last : ∀ {i j sc sc'}, refined C i sc < refined C j sc' → q i sc < q j sc')
include last

section Bytes
include free₁ free₂

/-- **`own` is false** at `if (x[y] == b) {}` with `x` a `bytes32`, for any charges where a call of a name that the
passes write is free, and any last component that keeps the drops of `refined C`: the passes write `uint8(#bytesIndex(x, y, 32))`, which is free at
both parts and dearer than the statement at `refined C`. `RefinedPotential.residuals_fail` has the rise of
`refined C` alone at this statement; here the two schemes tie as well. -/
theorem own_fails (chosen : S (.ite (byteTest (.name "y")) [] [])) :
    ¬ HoistBoundsV2 C R (rank (fun sc => scheme (c₁ sc) (h₁ sc) p₁) (fun sc => scheme (c₂ sc) (h₂ sc) p₂) q) S := by
  intro b
  let sc : ElabScope := { funs := [] }
  have prep : Prepared C sc byteCtx (.ite (byteTest (.name "y")) [] []) _ :=
    byteTest_prepared (j := .name "y") (k := .name "y") [] [] rfl ((fnPure_other C byteCtx).2.1 "y")
      ((bytesPure_other C byteCtx).2.1 "y") (by simp only [RawExpr.hasIncDec, RawExpr.any]; rfl) rfl
      ((narrowPure_other C sc.unchecked byteCtx).2.1 "y")
  have tie {c h : ElabScope → String → Nat} {p} (free : ∀ sc f, Written f → c sc f = 0) :
      value (fun sc => scheme (c sc) (h sc) p) (.hoist (byteAt (.name "y"))) sc =
        value (fun sc => scheme (c sc) (h sc) p) (.stmt (.ite (byteTest (.name "y")) [] [])) sc := by
    have := free sc "uint8" (.fixed (by decide)); have := free sc bytesIndexName (.fixed (by decide))
    have parent : value (fun sc => scheme (c sc) (h sc) p)
        (.stmt (.ite (byteTest (.name "y")) [] [])) sc = 0 := Nat.le_zero.mp (DispatchReserve.Fits.value
      ⟨rfl, DispatchReserve.weight_le.mpr ⟨by simp [RawStmt.exprs, byteTest_free], Nat.zero_le _,
        by simp [RawStmt.blocks]⟩⟩)
    rw [parent]
    cases p <;> simp_all [value, byteAt, exprPotential, exprPotentials, scheme, SlicePayment.withCalls,
      hoistWeights, OutputCodings.callWeights]
  refine not_below (tie free₁) (tie free₂) (last (refined_up ?_))
    (b.own _ _ byteCtx sc chosen rfl prep _ List.mem_cons_self _
      (.operand (a := byteAt (.name "y")) List.mem_cons_self (.call ..)))
  have := sixteen_le_unit (C := C)
  have : potential C (.hoist (byteAt (.name "y"))) sc = unit C * 1 + 0 + (unit C * 6 + 0 + 1) := rfl
  have : potential C (.stmt (.ite (byteTest (.name "y")) [] [])) sc = 7 := rfl
  omega

/-- **The input `low` is false** at the lowered `while (x[y] == b) {}`, likewise. -/
theorem loop_fails : ¬ LoopLow C R
    (rank (fun sc => scheme (c₁ sc) (h₁ sc) p₁) (fun sc => scheme (c₂ sc) (h₂ sc) p₂) q)
    {} (byteTest (.name "y")) [] { funs := [] } := by
  intro b
  let sc : ElabScope := { funs := [] }
  obtain ⟨i', c', prep, e, he, -, r, hr, high⟩ := Loops.clause_obstruction C sc
  have tie {c h : ElabScope → String → Nat} {p} (free : ∀ sc f, Written f → c sc f = 0) :
      value (fun sc => scheme (c sc) (h sc) p) (.hoist r) sc =
        value (fun sc => scheme (c sc) (h sc) p) (.stmt (.loop {} (byteTest (.name "y")) [])) sc := by
    have parent : value (fun sc => scheme (c sc) (h sc) p)
        (.stmt (.loop {} (byteTest (.name "y")) [])) sc = 0 := Nat.le_zero.mp (DispatchReserve.Fits.value
      ⟨rfl, DispatchReserve.weight_le.mpr ⟨by simp [RawStmt.exprs, RawLoopSpec.exprs, byteTest_free],
        Nat.zero_le _, by simp [RawStmt.blocks]⟩⟩)
    have zero : peak (exprPotential (scheme (c sc) (h sc) p).w)
        (.loop {} (byteTest (.name "y")) []) = 0 := Nat.le_zero.mp (peak_le.mpr
      ⟨by simp [RawStmt.exprs, RawLoopSpec.exprs, byteTest_free], by simp [RawStmt.blocks, LoopCodings.peaks]⟩)
    rw [parent]
    refine Nat.le_zero.mp (Nat.le_trans ((keeps (R := fun _ _ => False) free fun _ _ _ => nofun).requests
      (ReceiverPushDecreases.requests_mem e r hr) sc) (zero ▸ ?_))
    exact loopHoists_le (A := fun sc => scheme (c sc) (h sc) p) (scheme_light ..) i' c' []
      (passes_le free prep) e he
  exact not_below (tie free₁) (tie free₂) (last (refined_up high))
    (b _ _ _ prep e he _ (ReceiverPushDecreases.requests_mem e r hr))
end Bytes

omit last in
/-- The passes keep `msg.sender.transfer(a);` if they keep `a` and the contract has no function `transfer`. -/
private theorem send_kept (absent : lookupBy "transfer" C.funs = none) {a : RawExpr}
    (order : a.orderNamed sc.funs = .ok a) (pure : fnPure C Γ a = .ok a) (bytes : bytesPure C Γ a = .ok a)
    (narrow : narrowPure C sc.unchecked Γ a = .ok a) :
    let s := RawStmt.call (.field (.env .msgSender) "transfer") [a]
    Prepared C sc Γ s s := by
  have orderField : (RawExpr.field (.env .msgSender) "transfer").orderNamed sc.funs =
      .ok (.field (.env .msgSender) "transfer") := rfl
  have callee : fnPure C Γ (.field (.env .msgSender) "transfer") =
      .ok (.field (.env .msgSender) "transfer") := by
    have ext : extMember? C Γ (.field (.env .msgSender) "transfer") = none := by
      simp [extMember?, absent]
    rw [fnPure_field, if_neg (by decide)]
    simp only [extMember?_match_eq, ext, (fnPure_other C Γ).2.2.2]; rfl
  intro s
  refine ⟨s, s, s, ?_, ?_, ?_, ?_⟩ <;> dsimp only [s]
  · simp only [RawStmt.mapExprsM, orderField, order, List.mapM_cons, List.mapM_nil]; rfl
  · simp only [RawStmt.mapExprsM, callee, pure, List.mapM_cons, List.mapM_nil]; rfl
  · simp only [bytesStmt, RawStmt.mapExprsM, bytesPure_field C Γ _ "transfer" (by decide), bytes,
      (bytesPure_other C Γ).2.2.2, List.mapM_cons, List.mapM_nil]; rfl
  · simp only [RawStmt.mapExprsM, narrowPure_field, narrow, (narrowPure_other C _ Γ).2.2.2,
      List.mapM_cons, List.mapM_nil]; rfl

omit last in
/-- The passes keep `msg.sender.transfer(f());`, likewise. -/
private theorem send_prepared (absent : lookupBy "transfer" C.funs = none) (sc : ElabScope) :
    let s := RawStmt.call (.field (.env .msgSender) "transfer") [.call "f" []]
    Prepared C sc [] s s := by
  have order : (RawExpr.call "f" []).orderNamed sc.funs = .ok (.call "f" []) := by
    obtain ⟨n, fuel⟩ : ∃ n, RawExpr.mapMSlack + (RawExpr.call "f" []).fuel = n + 1 :=
      ⟨_, (Nat.sub_add_cancel (m := 1) (by unfold RawExpr.mapMSlack; omega)).symm⟩
    unfold RawExpr.orderNamed RawExpr.mapM
    rw [fuel, RawExpr.mapMFuel_succ]
    simp only [show ModOp.ofName? "f" = none by decide, ite_self]; rfl
  have width : bytesTy? "f" = none := if_neg (by
    rw [HoistConditional.prefix_first_ne_export _ _ (by decide) (by decide)]; decide)
  have bytes : bytesPure C [] (.call "f" []) = .ok (.call "f" []) := by
    rw [bytesPure_call C [] _ _ (by decide)]
    simp only [List.mapM_nil, show "f".startsWith "#bytesPrefix" = false by decide, width,
      show ("f" == "string.concat") = false by decide, show ("f" == "bytes.concat") = false by decide,
      show ("f" == "erc7201") = false by decide, show dynBytesTy "f" = false by decide,
      show encodeBuiltin "f" = false by decide, Bool.false_and, Bool.false_eq_true, if_false]
    cases lookupBy "f" C.funs with
    | none => rfl
    | some d => cases h : d.params <;> simp [h, pure, Except.pure, bind, Except.bind]
  exact send_kept absent order (by rw [fnPure_call_nil]; rfl) bytes (by rw [narrowPure_call]; rfl)

/-- **The input `low` is false** at `msg.sender.transfer(f());` in a scope that declares
`f`, in a contract without a function `transfer`, for any charges and any last component that keeps the
drops of `refined C`: both schemes tie at the hoist of `f()`, and `refined C` charges the statement for the arguments of `f` alone. So
`HoistBoundsV2` is false too for any `S` with this statement. -/
theorem transfer_fails (absent : lookupBy "transfer" C.funs = none) :
    (¬ TransferLow C R (rank (fun sc => scheme (c₁ sc) (h₁ sc) p₁) (fun sc => scheme (c₂ sc) (h₂ sc) p₂) q)
      (.env .msgSender) [.call "f" []] { funs := [("f", { params := [], body := [] })] }) ∧
    (S (.call (.field (.env .msgSender) "transfer") [.call "f" []]) → ¬ HoistBoundsV2 C R
      (rank (fun sc => scheme (c₁ sc) (h₁ sc) p₁) (fun sc => scheme (c₂ sc) (h₂ sc) p₂) q) S) := by
  let sc : ElabScope := { funs := [("f", { params := [], body := [] })] }
  let s := RawStmt.call (.field (.env .msgSender) "transfer") [.call "f" []]
  have prep : Prepared C sc [] s s := send_prepared absent sc
  have tie (c h : ElabScope → String → Nat) (p) : value (fun sc => scheme (c sc) (h sc) p)
      (.hoist (.call "f" [])) sc = value (fun sc => scheme (c sc) (h sc) p) (.stmt s) sc := by
    cases p <;> simp [s, value, Scheme.weight, peak, RawStmt.exprs, roots, RawStmt.flatMapDeep, scheme,
      exprPotential, exprPotentials, most, ElabLoopMeasure.stmtCount, SlicePayment.withCalls, hoistWeights,
      OutputCodings.callWeights]
  have cheap : potential C (.stmt s) sc < potential C (.hoist (.call "f" [])) sc := by
    have := unit_le_reserve (C := C) "f" 0
    have := sixteen_le_unit (C := C)
    have : potential C (.stmt s) sc = 1 + max (max 2 (max (2 + 0) 0)) 0 := rfl
    have : potential C (.hoist (.call "f" [])) sc = callReserve C "f" 0 + 0 := rfl
    omega
  have no : ¬ WellFoundedRelation.rel
      (rank (fun sc => scheme (c₁ sc) (h₁ sc) p₁) (fun sc => scheme (c₂ sc) (h₂ sc) p₂) q
        (.hoist (.call "f" [])) sc)
      (rank (fun sc => scheme (c₁ sc) (h₁ sc) p₁) (fun sc => scheme (c₂ sc) (h₂ sc) p₂) q (.stmt s) sc) :=
    not_below (tie c₁ h₁ p₁) (tie c₂ h₂ p₂) (last (refined_up cheap))
  exact ⟨fun h => no (h _ _ _ prep _ (.inr ⟨_, List.mem_cons_self, .call ..⟩)),
    fun hs h => no (h.own s s [] sc hs rfl prep _ (by simp [s, RawStmt.exprs]) _ (.call ..))⟩

end Schemes

/-! ## At the entry rank -/

/-- The scheme of the entry step: a name in `K sc` costs at least `r`, for a call and for a head. -/
noncomputable abbrev entry (K : ElabScope → String → Prop) (r : Nat) (u : ElabScope → String → Nat)
    (p : DispatchReserve.Part) (sc : ElabScope) : Scheme :=
  scheme (charge (K sc) r (u sc)) (charge (K sc) r (u sc)) p

/-- The leading scheme: reserve 1 over `DecodeDeclaredSlice.leadV2`. -/
noncomputable abbrev leading (K : ElabScope → String → Prop) : ElabScope → Scheme :=
  entry K 1 DecodeDeclaredSlice.leadV2 .leading

/-- The payment scheme: reserve 3 over `sliced hoistWeights.call`. -/
noncomputable abbrev payment (K : ElabScope → String → Prop) : ElabScope → Scheme :=
  entry K 3 (fun _ => sliced hoistWeights.call) .payment

/-- **What is assumed of the output relation**; the step `et3r-rank-open-discharge` is to supply it. -/
structure Outputs (C : Contract) (R : RawExpr → RawExpr → Prop) (K : ElabScope → String → Prop) : Prop where
  within : ∀ e v, R e v → RankPotential.Within C e v
  cheap : ∀ e v, R e v → hoistCost C v ≤ hoistCost C e
  first : ∀ sc e v, R e v → exprPotential (leading K sc).w v ≤ exprPotential (leading K sc).w e
  second : ∀ sc e v, R e v → exprPotential (payment K sc).w v ≤ exprPotential (payment K sc).w e

section Entry
variable {K : ElabScope → String → Prop} (out : ∀ sc f, Written f → ¬ K sc f)
include out

/-- The names that the passes write are free at both charges. -/
theorem entry_free (sc : ElabScope) (f : String) (hf : Written f) :
    charge (K sc) 1 (DecodeDeclaredSlice.leadV2 sc) f = 0 ∧ charge (K sc) 3 (sliced hoistWeights.call) f = 0 := by
  refine ⟨(if_neg (out sc f hf)).trans ?_, (if_neg (out sc f hf)).trans ?_⟩
  · have := PassCodings.coding_unwritten hf
    refine (DecodeDeclaredSlice.leadV2_other fun h => this ?_).trans (LeadingCount.lead_other this)
    exact (by decide : ∀ g ∈ ["abi.decode", abiDecodeName, "#sliceDecode"], g ∈ CallCodings.coders) f h
  · by_cases lit : f = bytesLitName
    · subst lit; decide
    · exact PassPaymentCharges.sliced_free.free f hf lit

/-- Both schemes keep the requests of hoisting. -/
theorem Outputs.keeps (o : Outputs C R K) : Keeps C R (leading K) ∧ Keeps C R (payment K) :=
  ⟨EntryStatementOwn.keeps (fun sc f hf => (entry_free out sc f hf).1) o.first,
    EntryStatementOwn.keeps (fun sc f hf => (entry_free out sc f hf).2) o.second⟩

section Bounds
variable [FreshNames] (top : ∀ sc, K {sc with top := false} = K sc)
include top

/-- Both schemes are steady. -/
theorem entry_steady : Steady C (leading K) ∧ Steady C (payment K) :=
  ⟨steady (fun sc f hf => (entry_free out sc f hf).1) fun sc => by
      have : DecodeDeclaredSlice.leadV2 {sc with top := false} = DecodeDeclaredSlice.leadV2 sc := rfl
      simp only [top sc, this, and_self],
    steady (fun sc f hf => (entry_free out sc f hf).2) fun sc => by simp only [top sc, and_self]⟩

variable (last : LastDrops C q)
include last

/-- **`BranchBoundsV2` at the entry rank.** -/
theorem entry_branch : BranchBoundsV2 C (rank (leading K) (payment K) q) :=
  branchBounds (entry_steady out top).1 (entry_steady out top).2 last

variable (o : Outputs C R K)
include o

/-- **`HoistBoundsV2` at the entry rank**, for `Covered` statements. -/
theorem entry_hoist (covered : ∀ s, S s → Covered C (leading K) (payment K) s) :
    HoistBoundsV2 C R (rank (leading K) (payment K) q) S :=
  hoistBounds (entry_steady out top).1 (entry_steady out top).2 last (o.keeps out).1 (o.keeps out).2
    o.within o.cheap covered

/-- **The input `low` at the entry rank**, at one `transfer` with `Paid` operands. -/
theorem entry_transfer {as : List RawExpr} (paid : OperandsPaid C (leading K) (payment K) e as sc) :
    TransferLow C R (rank (leading K) (payment K) q) e as sc :=
  transfer_low (entry_steady out top).1 (entry_steady out top).2 last (o.keeps out).1 (o.keeps out).2
    o.within paid

/-- **The input `low` at the entry rank**, at one lowered loop with `Paid` clauses. -/
theorem entry_loop {i : RawLoopSpec} {c : RawExpr} {ss : List RawStmt}
    (paid : ClausesPaid C (leading K) (payment K) i c ss sc) :
    LoopLow C R (rank (leading K) (payment K) q) i c ss sc :=
  loop_low (entry_steady out top).1 (entry_steady out top).2 last (o.keeps out).1 (o.keeps out).2
    o.within paid

omit top last o in
/-- **Without `Covered` and `Paid` these fail at the entry rank**, for any `q` that keeps the strict drops
of `refined C`: `HoistBoundsV2` for any selection with `if (x[y] == b) {}`. `low` does not hold at all
loops (`loop_fails` has the one), nor, in a contract without a function `transfer`, at all `transfer`s
(`transfer_fails`). -/
theorem entry_fails (last : ∀ {i j sc sc'}, refined C i sc < refined C j sc' → q i sc < q j sc') :
    (S (.ite (byteTest (.name "y")) [] []) → ¬ HoistBoundsV2 C R (rank (leading K) (payment K) q) S) ∧
    (¬ ∀ a c ss sc, LoopLow C R (rank (leading K) (payment K) q) a c ss sc) ∧
    (lookupBy "transfer" C.funs = none →
      ¬ ∀ e as sc, TransferLow C R (rank (leading K) (payment K) q) e as sc) :=
  have free₁ := fun sc f hf => (entry_free out sc f hf).1
  have free₂ := fun sc f hf => (entry_free out sc f hf).2
  ⟨own_fails free₁ free₂ last, fun h => loop_fails free₁ free₂ last (h _ _ _ _),
    fun absent h => (transfer_fails (S := S) last absent).1 (h _ _ _)⟩

end Bounds
end Entry

/-! ## At the raised names and the trailing component -/

section Raised
variable [FreshNames]

/-- **`ReasonTrailing.trailing` has the drops** that are asked of the last component. -/
theorem trailing_last (C : Contract) : LastDrops C (ReasonTrailing.trailing C) where
  refined := ReasonTrailing.of_refined
  reason := ReasonTrailing.reason_drops
  read := ReasonTrailing.read_drops
  data _ form _ _ x _ le := (ReasonTrailing.data_iff form x).mpr le
  held _ _ _ x _ le := (ReasonTrailing.held_iff x).mpr le

/-- The rank with the raised names of `RaisedEntry` and the last component of `ReasonTrailing`. -/
noncomputable abbrev raisedRank (C : Contract) : Call → ElabScope → (Nat × Nat) × Nat :=
  rank (leading RaisedEntry.Raised) (payment RaisedEntry.Raised) (ReasonTrailing.trailing C)

/-- The schemes are `RaisedEntry.entry`. The leading one is over `leadV2`, where `RaisedEntry.leading` is over
`LeadingCount.lead`. -/
example : leading RaisedEntry.Raised = RaisedEntry.entry 1 DecodeDeclaredSlice.leadV2 .leading ∧
    payment RaisedEntry.Raised = RaisedEntry.payment := ⟨rfl, rfl⟩

/-- **`BranchBoundsV2` at `raisedRank`**, without a hypothesis. -/
theorem raised_branch (C : Contract) : BranchBoundsV2 C (raisedRank C) :=
  entry_branch (fun _ _ => RaisedEntry.raised_written) (fun _ => rfl) (trailing_last C)

/-- **The other inputs at `raisedRank`**, under `Outputs`: `HoistBoundsV2` for `Covered` statements, and `low`
at one `transfer` with `Paid` operands and at one lowered loop with `Paid` clauses. -/
theorem raised_inputs (o : Outputs C R RaisedEntry.Raised) :
    let A := leading RaisedEntry.Raised; let B := payment RaisedEntry.Raised
    ((∀ s, S s → Covered C A B s) → HoistBoundsV2 C R (raisedRank C) S) ∧
    (∀ e as sc, OperandsPaid C A B e as sc → TransferLow C R (raisedRank C) e as sc) ∧
    (∀ i c ss sc, ClausesPaid C A B i c ss sc → LoopLow C R (raisedRank C) i c ss sc) :=
  have out := fun _ _ => RaisedEntry.raised_written
  ⟨entry_hoist out (fun _ => rfl) (trailing_last C) o,
    fun _ _ _ => entry_transfer out (fun _ => rfl) (trailing_last C) o,
    fun _ _ _ _ => entry_loop out (fun _ => rfl) (trailing_last C) o⟩

/-- **Without `Covered` and `Paid` these fail at `raisedRank`**, for every `R`: `entry_fails` there. -/
theorem raised_fails :
    (S (.ite (byteTest (.name "y")) [] []) → ¬ HoistBoundsV2 C R (raisedRank C) S) ∧
    (¬ ∀ a c ss sc, LoopLow C R (raisedRank C) a c ss sc) ∧
    (lookupBy "transfer" C.funs = none → ¬ ∀ e as sc, TransferLow C R (raisedRank C) e as sc) :=
  entry_fails (fun _ _ => RaisedEntry.raised_written) ReasonTrailing.of_refined
end Raised

/-- `refined C` ties at a holder of the name that is thrown, so its strict drops alone give no `data`. -/
theorem holder_ties (y x : String) (sc : ElabScope) :
    refined C (.stmt (holder "bytes" x (.name y))) sc = refined C (.stmt (.revertReason (.name y))) sc := rfl

section Met
variable [FreshNames]

/-- **The conditions are met**, `Covered` above: `Outputs` by the relation that has every name as an output, -/
example {K : ElabScope → String → Prop} : Outputs C (fun _ v => ∃ x, v = .name x) K where
  within := by rintro e _ ⟨x, rfl⟩; simpa [RankPotential.Within, weight] using weight_pos e
  cheap := by rintro e _ ⟨x, rfl⟩; simpa [hoistCost, weight] using hoistCost_pos e
  first := by rintro sc e _ ⟨x, rfl⟩; exact Nat.zero_le _
  second := by rintro sc e _ ⟨x, rfl⟩; exact Nat.zero_le _

/-- `ClausesPaid` by the lowered `while (y) {}`, -/
example (y : String) : ClausesPaid C A B {} (.name y) [] sc := fun _ _ _ prep e he _ _ => by
  cases prepared_unique prep (name_kept y (.inr rfl))
  exact ⟨e, by simpa [loopHoists, loopNormal, clauseHoists, statementCallExprs, RawStmt.exprs, RawLoopSpec.exprs] using he, Nat.le_refl _⟩

/-- and `OperandsPaid` by `msg.sender.transfer(y);` in a contract without a function `transfer`. -/
example (absent : lookupBy "transfer" C.funs = none) (y : String) :
    OperandsPaid C A B (.env .msgSender) [.name y] sc := fun Γ _ _ prep x hx _ _ => by
  cases prepared_unique prep (send_kept absent ((orderNamed_leaves sc.funs).2.1 y)
    ((fnPure_other C Γ).2.1 y) ((bytesPure_other C Γ).2.1 y) ((narrowPure_other C _ Γ).2.1 y))
  refine ⟨.name y, by simp [statementCallExprs, RawStmt.exprs], ?_⟩
  rcases hx with rfl | hx
  · exact Nat.le_refl _
  · cases List.mem_singleton.mp hx; exact Nat.le_refl _
end Met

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
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementOwn.own_fails' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms own_fails
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementOwn.transfer_fails' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms transfer_fails
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementOwn.entry_branch' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms entry_branch
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementOwn.entry_hoist' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms entry_hoist
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementOwn.entry_transfer' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms entry_transfer
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementOwn.entry_loop' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms entry_loop
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementOwn.entry_fails' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms entry_fails
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementOwn.raised_branch' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms raised_branch
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementOwn.raised_inputs' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms raised_inputs
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementOwn.raised_fails' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms raised_fails

end Solidity.ElabKnotLaws.RankClosed.EntryStatementOwn

import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementOwnNested
import Solidity.Correctness.Elab.KnotStable.RankClosed.DispatchReserve

/-!
# The seven sites of `StatementOwnNested.Sites` at the raised rank

Neither component of the raised rank rises at `own`, `hoistOwn`, `message`, `reason`, `data`, `held`
or `read`, each side read at its own scope: `raised_leading` for
`value (raised K 1 LeadingCount.lead .leading)`, and `raised_payment` for
`value (raised K 3 (fun _ => sliced hoistWeights.call) .payment)`. `callable_sites` has both at
`Callable`.

The proof has three parts.

* **The components without heads.** `count_sites` is for the largest value of an expression, at any
  value that meets `TryPushCodings.Conditions` and does not read `top`; `StatementOwnNested.pathBounds`
  is the case of the scoped path count. `cost_sites` is for `paymentAt`, at any charge that is free on
  the names that the passes write.
* **The heads.** A site compares its statement with a hoist or with an `Emitted` statement
  (`requests_shape`). `Raises` says that a component adds nothing at these and takes nothing from a
  parent; `Raises.sites` then carries all seven comparisons over.
* **The dispatch roots.** They are used in `emitted_roots` and `value_raises` alone: an emitted
  statement makes no call statement, so it has no root, at any depth. `emitted_none` is the same for
  any other function that is empty at the forms in `Plain`, which leave out `.call`, `.tryCall` and
  `.send`. Another definition of the roots and of `value` thus needs its own `Raises`, over
  `paymentAt` and `asked` or over `value`, and nothing else from this file.

`leading_sites` and `payment_sites` are at any charge of heads, which may read the scope. They ask
neither that the reserve bounds the charges nor that `#callValue` is in `K`; `raised_leading` and
`raised_payment` ask of `K` only that it holds no name in `TryPushCodings.Written`.

**Hypotheses.** `CountKeep K R` and `PaymentKeep K R`: what hoisting returns is charged no more than its
source. `et3r-rank-open-discharge` is to supply them.

**Not here.** Every comparison is `≤`. At the empty literal reason the last component has to drop
(`StatementOwnNested.emptyReason_iff`), which is left to `et3r-rank-closed-reason-trailing`.
`transfers` gives the premises `transfer` and `transferPayment` of `StatementOwnNested.decreases`; its
premise `tie` stays open. `Solidity.Goals.elabKernelTotal` is not proved.
-/
namespace Solidity.ElabKnotLaws.RankClosed.RaisedStatementOwn
open Semantics ElabV2 ElabV3 ElabAgree StmtDecreases
open HoistCallTailDecreases (Requests Generated powerBlock)
open LoopCodings (most peak most_le peak_le)
open LoopPayment (hoistWeights)
open OutputCodings (count)
open SlicePayment (cost paymentAt sliced)
open StatementLexLift (stays_nat_iff)
open StatementOwnNested (Sites Transfers PaymentTransfers)
open TryPushCodings (asked Conditions Written)
open DispatchReserve (Scheme Callable scheme value roots charge raised)

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {S : RawStmt → Prop}
  {low high : Call → ElabScope → Nat}

/-! ## What the sites emit -/

/-- **The statements that a site compares with its parent**: the reverts, the holders, and what
hoisting a structural node writes. -/
inductive Emitted (R : RawExpr → RawExpr → Prop) : RawStmt → Prop
  | message (m : String) : Emitted R (.revertMsg m)
  | reason (m : RawExpr) : Emitted R (.revertReason m)
  | holder (T x : String) (v : RawExpr) : Emitted R (holder T x v)
  | hoisted {e s} : Generated R e s → Emitted R s

/-- The forms of the emitted statements and of the statements in their blocks. -/
def Plain : RawStmt → Prop
  | .assign .. | .decl .. | .declMemory .. | .opAssign .. | .ite .. | .whileLoop ..
  | .revertMsg _ | .revertReason _ | .revertRaw _ => True
  | _ => False

/-- **A function that is empty at the plain forms is empty in an emitted statement**, at any depth. -/
theorem emitted_none {α : Type} {f : RawStmt → List α} (none : ∀ s, Plain s → f s = [])
    {s : RawStmt} (h : Emitted R s) : s.flatMapDeep f = [] := by
  cases h with
  | message | reason | holder => simp [RawStmt.flatMapDeep, none, Plain]
  | hoisted g =>
    cases g with
    | power T r i _ _ hs =>
      simp only [powerBlock, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl <;> simp [RawStmt.flatMapDeep, none, Plain]
    | shortCircuit x _ _ hs =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl <;> simp [RawStmt.flatMapDeep, none, Plain]
    | ternary T x _ hs =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;> simp [RawStmt.flatMapDeep, none, Plain]
    | assign | opAssign => simp [RawStmt.flatMapDeep, none, Plain]

/-- **An emitted statement has no dispatch root.** -/
theorem emitted_roots {s : RawStmt} (h : Emitted R s) : s.flatMapDeep roots = [] :=
  emitted_none (fun s plain => by cases s <;> first | rfl | cases plain) h

/-- A request of hoisting is a hoist or an emitted statement, never a `.callRet`. -/
theorem requests_shape {e : RawExpr} {i : Call} (h : Requests C R e i) :
    (∃ a, i = .hoist a) ∨ ∃ s, i = .stmt s ∧ Emitted R s := by
  induction h with
  | call | named => exact .inl ⟨_, rfl⟩
  | operand _ _ ih => exact ih
  | generated g => exact .inr ⟨_, rfl, .hoisted g⟩

/-! ## From a component without heads to one with heads -/

/-- `high` is at least `low` at a statement, and at most `low` at what a site compares with one. -/
structure Raises (R : RawExpr → RawExpr → Prop) (low high : Call → ElabScope → Nat) : Prop where
  parent : ∀ s sc, low (.stmt s) sc ≤ high (.stmt s) sc
  hoist : ∀ e sc, high (.hoist e) sc ≤ low (.hoist e) sc
  emitted : ∀ s sc, Emitted R s → high (.stmt s) sc ≤ low (.stmt s) sc

/-- **The seven comparisons carry over.** -/
theorem Raises.sites [FreshNames] (h : Raises R low high)
    (b : Sites C R S fun i sc s parent => low i sc ≤ low (.stmt s) parent) :
    Sites C R S fun i sc s parent => high i sc ≤ high (.stmt s) parent :=
  have step {i : Call} {sc parent : ElabScope} {s : RawStmt} (child : high i sc ≤ low i sc)
      (le : low i sc ≤ low (.stmt s) parent) : high i sc ≤ high (.stmt s) parent :=
    Nat.le_trans child (Nat.le_trans le (h.parent s parent))
  { own := fun s s' Γ sc one prep e he quiet r hr =>
      step (h.hoist _ _) (b.own s s' Γ sc one prep e he quiet r hr)
    hoistOwn := fun s s' Γ sc chosen one prep e he i req =>
      step (by
        rcases requests_shape req with ⟨a, rfl⟩ | ⟨t, rfl, ht⟩
        · exact h.hoist a sc
        · exact h.emitted t sc ht) (b.hoistOwn s s' Γ sc chosen one prep e he i req)
    message := fun c m sc => step (h.emitted _ _ (.message m)) (b.message c m sc)
    reason := fun c c' m m' Γ sc prep lit =>
      step (h.emitted _ _ (.reason m')) (b.reason c c' m m' Γ sc prep lit)
    data := fun w form m m' v x Γ sc chosen prep out =>
      step (h.emitted _ _ (.holder _ x v)) (b.data w form m m' v x Γ sc chosen prep out)
    held := fun c c' m m' v x Γ sc chosen prep out =>
      step (h.emitted _ _ (.holder _ x v)) (b.held c c' m m' v x Γ sc chosen prep out)
    read := fun c m x sc chosen => step (h.emitted _ _ (.reason _)) (b.read c m x sc chosen) }

/-- **Any scheme raises the one with its weights and free heads.** -/
theorem value_raises (A : ElabScope → Scheme) :
    Raises R (value fun sc => {A sc with head := fun _ => 0}) (value A) where
  parent s sc := by
    obtain ⟨own, root⟩ := (DispatchReserve.statement_le_iff (S := A)).mp
      (Nat.le_refl (value A (.stmt s) sc))
    refine DispatchReserve.statement_le_iff.mpr
      ⟨own, Nat.le_trans (Nat.add_le_add_right (most_le.mpr fun e he => ?_) _) root⟩
    refine Nat.le_trans ?_ (TryPushCodings.le_most he)
    cases e <;> first | exact Nat.le_refl 0 | exact Nat.add_le_add_right (Nat.zero_le _) _
  hoist _ _ := Nat.le_refl _
  emitted s sc h := by
    simp only [value, Scheme.weight, emitted_roots h, most]; exact Nat.le_refl _

/-! ## The components without heads -/

section Sites
variable [FreshNames]

/-- **The largest value of an expression does not rise at the sites**, if the passes and the outputs of
hoisting raise no value. -/
theorem count_sites {g : ElabScope → RawExpr → Nat} (cond : ∀ sc, Conditions (g sc))
    (top : ∀ sc, g {sc with top := false} = g sc) (keep : ∀ sc e v, R e v → g sc v ≤ g sc e) :
    Sites C R S fun i sc s parent => asked (g sc) i ≤ asked (g parent) (.stmt s) :=
  have own {sc Γ s s' e} (prep : Prepared C sc Γ s s') (he : e ∈ s'.exprs) :
      g sc e ≤ peak (g sc) s :=
    Nat.le_trans (StatementCodings.expr_le he) (PassCodings.prepared_peak (cond sc) prep)
  have one {sc v n} (h : g sc v ≤ n) : max (g sc v) 0 ≤ n := Nat.max_le.mpr ⟨h, Nat.zero_le _⟩
  { own := fun _ _ _ sc _ prep e he _ r hr => PassCodings.own_le (cond sc) prep e he r hr
    hoistOwn := fun _ _ _ sc _ _ prep _ he _ req =>
      Nat.le_trans (TryPushCodings.requests_le (cond sc) (keep sc) req) (own prep he)
    message := fun _ _ _ => Nat.zero_le _
    reason := fun _ _ _ _ _ sc prep _ => by
      rw [top sc]; exact one (own prep (by simp [RawStmt.exprs]))
    data := fun _ form _ _ _ _ _ sc _ prep out => one <| Nat.le_trans (keep sc _ _ out)
      (own prep (by rcases form with rfl | rfl <;> simp [RawStmt.exprs]))
    held := fun _ _ _ _ _ _ _ sc _ prep out => one <| Nat.le_trans (keep sc _ _ out)
      (own prep (by simp [RawStmt.exprs]))
    read := fun _ _ _ _ _ => one (Nat.le_trans ((cond _).node_le (m := 0) rfl nofun) (Nat.zero_le _)) }

/-- **`paymentAt` does not rise at the sites**, if the names that the passes write and byte literals are
free and the outputs of hoisting raise no charge. -/
theorem cost_sites {c : String → Nat} (free : PassPaymentCharges.FreeWrites c)
    (literal : c bytesLitName = 0) (keep : LoopPaymentCharges.OutputsKeep c R) :
    Sites C R S fun i sc s parent => paymentAt c i sc ≤ paymentAt c (.stmt s) parent :=
  have passes (sc : ElabScope) (Γ : ECtx) (s : RawStmt) :
      StatementCodings.PassesKeep C (cost c) sc Γ s :=
    StatementOwnCharges.passes_of_peak fun _ => PassPaymentCharges.prepared_peak free
  have fields := StatementOwnCharges.fieldStays passes
  have hoists := StatementOwnCharges.hoistStays (S := S) literal keep passes
  have holders := StatementOwnCharges.holderStays (S := S) keep passes
  { own := fun s s' Γ sc one prep e he quiet r hr =>
      stays_nat_iff.mp (fields.own s s' Γ sc one prep e he quiet r hr)
    hoistOwn := fun s s' Γ sc chosen one prep e he i req =>
      stays_nat_iff.mp (hoists.own s s' Γ sc chosen one prep e he i req)
    message := fun c m sc => stays_nat_iff.mp (fields.message c m sc)
    reason := fun c c' m m' Γ sc prep lit => stays_nat_iff.mp (fields.reason c c' m m' Γ sc prep lit)
    data := fun w form m m' v x Γ sc chosen prep out =>
      stays_nat_iff.mp (holders.data w form m m' v x Γ sc chosen prep out)
    held := fun c c' m m' v x Γ sc chosen prep out =>
      stays_nat_iff.mp (holders.held c c' m m' v x Γ sc chosen prep out)
    read := fun c m x sc chosen => stays_nat_iff.mp (holders.read c m x sc chosen) }

/-! ## At any charge of heads -/

/-- **The leading component**, at charges `c` of calls that do not read `top` and any charges `h` of
heads. -/
theorem leading_sites {c : ElabScope → String → Nat} (h : ElabScope → String → Nat)
    (cond : ∀ sc, Conditions (count (c sc))) (top : ∀ sc, c {sc with top := false} = c sc)
    (keep : ∀ sc e v, R e v → count (c sc) v ≤ count (c sc) e) :
    Sites C R S fun i sc s parent => value (fun sc => scheme (c sc) (h sc) .leading) i sc ≤
      value (fun sc => scheme (c sc) (h sc) .leading) (.stmt s) parent := by
  refine (value_raises _).sites ?_
  change Sites C R S fun i sc s parent =>
    value (fun sc => scheme (c sc) (fun _ => 0) .leading) i sc ≤
      value (fun sc => scheme (c sc) (fun _ => 0) .leading) (.stmt s) parent
  simp only [DispatchReserve.value_count]
  exact count_sites cond (fun sc => by rw [top sc]) keep

/-- **The payment component**, at charges `c` of calls and any charges `h` of heads. -/
theorem payment_sites {c : String → Nat} (h : ElabScope → String → Nat)
    (free : PassPaymentCharges.FreeWrites c) (literal : c bytesLitName = 0)
    (keep : LoopPaymentCharges.OutputsKeep c R) :
    Sites C R S fun i sc s parent => value (fun sc => scheme c (h sc) .payment) i sc ≤
      value (fun sc => scheme c (h sc) .payment) (.stmt s) parent := by
  refine (value_raises _).sites ?_
  change Sites C R S fun i sc s parent => value (fun _ => scheme c (fun _ => 0) .payment) i sc ≤
    value (fun _ => scheme c (fun _ => 0) .payment) (.stmt s) parent
  simp only [DispatchReserve.value_payment]
  exact cost_sites free literal keep

end Sites

/-! ## At the raised rank -/

/-- The leading component of the raised rank. -/
noncomputable abbrev leading (K : String → Prop) : Call → ElabScope → Nat :=
  value (raised K 1 LeadingCount.lead .leading)

/-- The payment component of the raised rank. -/
noncomputable abbrev payment (K : String → Prop) : Call → ElabScope → Nat :=
  value (raised K 3 (fun _ => sliced hoistWeights.call) .payment)

/-- What hoisting returns counts no more than its source. Assumed where it is used, not proved. -/
abbrev CountKeep (K : String → Prop) (R : RawExpr → RawExpr → Prop) : Prop :=
  ∀ sc e v, R e v → count (charge K 1 (LeadingCount.lead sc)) v ≤
    count (charge K 1 (LeadingCount.lead sc)) e

/-- What hoisting returns is charged no more than its source. Assumed where it is used, not proved. -/
abbrev PaymentKeep (K : String → Prop) (R : RawExpr → RawExpr → Prop) : Prop :=
  LoopPaymentCharges.OutputsKeep (charge K 3 (sliced hoistWeights.call)) R

variable [FreshNames] {K : String → Prop}

/-- **The leading component does not rise at the seven sites.** -/
theorem raised_leading (out : ∀ f, Written f → ¬ K f) (keep : CountKeep K R) :
    Sites C R S fun i sc s parent => leading K i sc ≤ leading K (.stmt s) parent :=
  leading_sites (c := fun sc => charge K 1 (LeadingCount.lead sc)) _
    (fun sc => (DispatchReserve.reserved_passes out sc).2) (fun _ => rfl) keep

/-- **The payment component does not rise at the seven sites.** -/
theorem raised_payment (out : ∀ f, Written f → ¬ K f) (keep : PaymentKeep K R) :
    Sites C R S fun i sc s parent => payment K i sc ≤ payment K (.stmt s) parent :=
  payment_sites _ (DispatchReserve.reserved_passes out { funs := [] }).1
    ((if_neg (out _ (.fixed (by decide)))).trans (by decide)) keep

/-- **Both components at `Callable`**, which holds `#callValue` and no name that the passes write. -/
theorem callable_sites (keepCount : CountKeep Callable R) (keepPayment : PaymentKeep Callable R) :
    Sites C R S (fun i sc s parent => leading Callable i sc ≤ leading Callable (.stmt s) parent) ∧
    Sites C R S (fun i sc s parent => payment Callable i sc ≤ payment Callable (.stmt s) parent) :=
  ⟨raised_leading DispatchReserve.callable_written keepCount,
    raised_payment DispatchReserve.callable_written keepPayment⟩

/-- **The two transfer premises of `StatementOwnNested.decreases`** at the raised rank. -/
theorem transfers (out : ∀ f, Written f → ¬ K f) (keepCount : CountKeep K R)
    (keepPayment : PaymentKeep K R) :
    Transfers C R S (leading K) ∧ PaymentTransfers C R S (leading K) (payment K) :=
  have a := raised_leading (C := C) (S := S) out keepCount
  have b := raised_payment (C := C) (S := S) out keepPayment
  ⟨{ own := fun s s' Γ sc one prep e he quiet r hr _ => a.own s s' Γ sc one prep e he quiet r hr
     hoistOwn := fun s s' Γ sc chosen one prep e he i req _ =>
       a.hoistOwn s s' Γ sc chosen one prep e he i req
     message := fun c m sc _ => a.message c m sc
     reason := fun c c' m m' Γ sc prep lit _ => a.reason c c' m m' Γ sc prep lit
     data := fun w form m m' v x Γ sc chosen prep out _ =>
       a.data w form m m' v x Γ sc chosen prep out
     held := fun c c' m m' v x Γ sc chosen prep out _ =>
       a.held c c' m m' v x Γ sc chosen prep out
     read := fun c m x sc chosen _ => a.read c m x sc chosen },
    { own := fun s s' Γ sc one prep e he quiet r hr _ _ => b.own s s' Γ sc one prep e he quiet r hr
      hoistOwn := fun s s' Γ sc chosen one prep e he i req _ _ =>
        b.hoistOwn s s' Γ sc chosen one prep e he i req
      message := fun c m sc _ _ => b.message c m sc
      reason := fun c c' m m' Γ sc prep lit _ _ => b.reason c c' m m' Γ sc prep lit
      data := fun w form m m' v x Γ sc chosen prep out _ _ =>
        b.data w form m m' v x Γ sc chosen prep out
      held := fun c c' m m' v x Γ sc chosen prep out _ _ =>
        b.held c c' m m' v x Γ sc chosen prep out
      read := fun c m x sc chosen _ _ => b.read c m x sc chosen }⟩

/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementOwn.raised_leading' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms raised_leading
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementOwn.raised_payment' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms raised_payment
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementOwn.callable_sites' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms callable_sites
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementOwn.transfers' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms transfers

end Solidity.ElabKnotLaws.RankClosed.RaisedStatementOwn

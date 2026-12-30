import Solidity.Correctness.Elab.KnotStable.RankClosed.DispatchReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementPushManyGeneralOrder
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementPushValueGeneralOrder
import Solidity.Correctness.Elab.KnotStable.RankClosed.TryPushNested
import Solidity.Correctness.Elab.UncheckedNegationEntryV2

/-! The comparisons of `f(as).push(a);`, `b.push(…);` and `b.pop(…);` at the raised rank: `raised` of
`DispatchReserve` with reserve 1 at `LeadingCount.lead`, then with reserve 3 at the sliced payment.
Nothing here proves `elabKernelTotal`.

Neither component rises at a request in `Asked` (`own_le`; `raised_le` for any charges), so the
requests drop exactly if the last component does where both tie (`own_rel_iff`, `Last`).
Premises: `K` holds no name in `Written` (as `Callable`), `Outputs`, and `Entries` for getter calls.
`Asked` holds the requests of the landed `PushAsked` (`receiverPush_rel`), of the bounds of `pushValue`
(`pushValue_bounds`) and of `pushMany`, whose field follows (`pushMany_always`). That it holds every
request of `b.push();` and `b.pop(…);` is not proved. No getter is entered where the
arity is refused (`refused_rel`, also `b.pop(a, …);`).

These statements charge no head (`own_roots`), so a getter in `K` pays for itself and one outside pays only
if charged the reserve (`entryOutside_iff`); at both components `Entries` holds exactly if each getter
is in `K` (`entries_iff`). **The getter `uint()` does not pay**: production calls it (`uint_asks`), the
count rises (`uint_rises`), and the fields `receiverPush`, `pushEmpty` and `pop` are false at this rank
whatever comes last (`families_fail`). -/
namespace Solidity.ElabKnotLaws.RankClosed.RaisedStatementPush

open Semantics ElabV2 ElabV3 ElabAgree StatementLexLift
open ElabAgree.StmtDecreases (Prepared)
open ElabAgree.HoistCallTailDecreases (Requests Generated powerBlock)
open ElabAgree.ReceiverPushDecreases (pushOn getterCall hoistedFirst Received)
open LoopCodings (most peak peak_le)
open LoopPayment (hoistWeights)
open SlicePayment (sliced)
open TryPushCodings (Written)
open StatementCasesV2 (Always)
open DispatchReserve (Scheme Part raised charge value roots base scheme)

/-- `b.m(args);`, for `m` one of `push` and `pop`. -/
abbrev own (m : String) (b : RawExpr) (args : List RawExpr) : RawStmt := .call (.field b m) args

/-- What is hoisted before the final arm of a prepared `r.m(args);`: the arguments of a getter
alone, or another receiver and then `args`. -/
def hoistedOwn (args : List RawExpr) : RawExpr → List RawExpr
  | .call _ as => as
  | r => r :: args

/-- The getter call `g(as)` that the final arm receives for the prepared receiver `r`: `r` itself at
prepared arguments, or what hoisting another receiver returned. -/
inductive Getter (R : RawExpr → RawExpr → Prop) : RawExpr → String → List RawExpr → Prop
  | prepared {g as as'} : HoistCallTailDecreases.Prepared R as as' → Getter R (.call g as) g as'
  | hoisted {r g as} : (∀ g as, r ≠ .call g as) → R r (.call g as) → Getter R r g as

/-- The argument lists at which the final arm calls a getter; it refuses the others first. -/
def Calls (m : String) (args : List RawExpr) : Prop := args = [] ∨ m = "push" ∧ ∃ a, args = [a]

section Requests
variable [FreshNames] (C : Contract) (R : RawExpr → RawExpr → Prop) (m : String) (b : RawExpr)
  (args : List RawExpr) (sc : ElabScope)

/-- **A getter call that `b.m(args);` reaches.** -/
def Reached (g : String) (as : List RawExpr) : Prop := Calls m args ∧
  ∃ Γ r args', Prepared C sc Γ (own m b args) (own m r args') ∧ Getter R r g as

/-- **What production requests at `b.m(args);`**, at the reader of the statement: the late copy of a
storage argument of a getter, at every type and name; what is hoisted before the final arm; the
getter call; and the pushed argument, hoisted after that call. -/
inductive Asked : Call → Prop
  | late (T y x) : Asked (.stmt (.declMemory T y (some (.name x))))
  | first {Γ r args' e i} : Prepared C sc Γ (own m b args) (own m r args') →
      e ∈ hoistedOwn args' r → Requests C R e i → Asked i
  | getter {g as} : Reached C R m b args sc g as → Asked (getterCall g as)
  | pushed {Γ r a x i} : Prepared C sc Γ (own m b args) (own m r [a]) →
      x = a ∨ R a x → Requests C R x i → Asked i
end Requests

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {m : String} {b : RawExpr}
  {args : List RawExpr} {sc : ElabScope} {i : Call}

/-- The parts of a landed `Received`. -/
theorem received_getter {r a x : RawExpr} {g : String} {as : List RawExpr}
    (h : Received R a r g as x) : Getter R r g as ∧ (x = a ∨ R a x) := by
  cases h with
  | getter _ prep => exact ⟨.prepared prep, .inl rfl⟩
  | value call to low => exact ⟨.hoisted call to, .inr low⟩

theorem hoistedFirst_eq (a r : RawExpr) : hoistedFirst a r = hoistedOwn [a] r := by cases r <;> rfl

/-- **Every request that `PushAsked` lists for the receiver push is in `Asked`.** -/
theorem Asked.of_push [FreshNames] {f : String} {as : List RawExpr} {a : RawExpr}
    (h : TryPushPaymentCharges.PushAsked C R f as a sc i) : Asked C R "push" (.call f as) [a] sc i := by
  cases h with
  | late T y x => exact .late T y x
  | request prep q =>
    cases q with
    | first he hi => exact .first prep (hoistedFirst_eq _ _ ▸ he) hi
    | getter got => exact .getter ⟨.inr ⟨rfl, _, rfl⟩, _, _, _, prep, (received_getter got).1⟩
    | pushed got hi => exact .pushed prep (received_getter got).2 hi

/-- **What the comparisons use of a value `V`** of the entries, whose expressions cost what `w` says:
names and the late copy are free, a statement pays for its expressions after the passes, an expression
for what hoisting it requests, and hoisting returns nothing costlier. Neither the heads that a
statement charges nor `DispatchReserve.roots` occur here. -/
structure Reads [FreshNames] (C : Contract) (R : RawExpr → RawExpr → Prop)
    (V : Call → ElabScope → Nat) (w : ExprWeights) (sc : ElabScope) : Prop where
  atom : w.atom = 0
  late : ∀ T y x, V (.stmt (.declMemory T y (some (.name x)))) sc = 0
  passes : ∀ {Γ s s'}, Prepared C sc Γ s s' → ∀ e ∈ s'.exprs, exprPotential w e ≤ V (.stmt s) sc
  request : ∀ {e i}, Requests C R e i → V i sc ≤ exprPotential w e
  output : ∀ {a a'}, R a a' → exprPotential w a' ≤ exprPotential w a

/-- The getter call, as an expression, costs no more than the prepared receiver. -/
theorem getter_le [FreshNames] {V w} (P : Reads C R V w sc) {r : RawExpr} {g : String} {as : List RawExpr}
    (h : Getter R r g as) : exprPotential w (.call g as) ≤ exprPotential w r := by
  cases h with
  | hoisted _ to => exact P.output to
  | prepared prep =>
    refine Nat.add_le_add_left (potentials_le _ as _ fun x hx => ?_) _
    rcases prep x hx with hx | ⟨y, hy, ⟨_, rfl⟩ | out⟩
    · exact argument_le _ hx
    · rw [exprPotential, P.atom]; exact Nat.zero_le _
    · exact Nat.le_trans (P.output out) (argument_le _ hy)

/-- **No request of `b.m(args);` costs more than the statement**, if entering each getter call that is
reached costs no more than its call in an expression. -/
theorem asked_le [FreshNames] {V w} (P : Reads C R V w sc)
    (entry : ∀ g as, Reached C R m b args sc g as → V (getterCall g as) sc ≤ exprPotential w (.call g as))
    (h : Asked C R m b args sc i) : V i sc ≤ V (.stmt (own m b args)) sc := by
  have receiver {Γ r args'} (prep : Prepared C sc Γ (own m b args) (own m r args')) :
      exprPotential w r ≤ V (.stmt (own m b args)) sc :=
    Nat.le_trans (part_potential_le w (.field r m) r (.head _)) (P.passes prep _ (.head _))
  cases h with
  | late => rw [P.late]; exact Nat.zero_le _
  | @first _ r args' e _ prep he hi =>
    refine Nat.le_trans (P.request hi) ?_
    unfold hoistedOwn at he
    split at he
    · exact Nat.le_trans (part_potential_le w (.call _ _) e he) (receiver prep)
    · exact (List.mem_cons.mp he).elim (· ▸ receiver prep) fun he => P.passes prep _ (.tail _ he)
  | getter reached =>
    have ⟨_, _, _, _, prep, got⟩ := reached
    exact Nat.le_trans (entry _ _ reached) (Nat.le_trans (getter_le P got) (receiver prep))
  | pushed prep hx hi =>
    refine Nat.le_trans (P.request hi) (Nat.le_trans ?_ (P.passes prep _ (.tail _ (.head _))))
    exact hx.elim (fun h => h ▸ Nat.le_refl _) P.output

/-! ## The uses of `roots`

A version of `value` with more roots needs these two lemmas again, and `raised_reads`. -/

/-- The statements that hoisting writes make no call. -/
theorem generated_roots {e : RawExpr} {s : RawStmt} (h : Generated R e s) :
    s.flatMapDeep roots = [] := by
  cases h <;> (try rename_i hs) <;>
    (try simp only [powerBlock, List.mem_cons, List.not_mem_nil, or_false] at hs) <;>
    (try rcases hs with rfl | rfl | rfl | rfl) <;> (try rcases hs with rfl | rfl) <;>
    simp [RawStmt.flatMapDeep_eq, RawStmt.blocks, roots]

/-- **`b.push(…);` and `b.pop(…);` charge no head.** -/
theorem own_roots (hm : m = "push" ∨ m = "pop") : (own m b args).flatMapDeep roots = [] := by
  rw [RawStmt.flatMapDeep_eq]
  rcases hm with rfl | rfl <;> cases b <;> simp [roots, RawStmt.blocks, builtinMember]

variable {K : String → Prop} {r : Nat} {u : ElabScope → String → Nat} {p : Part}

/-- What hoisting returns costs no more than its source at the charges of the raised form: the count
at `.leading`, the payment at `.payment`. -/
def OutputsKeep (R : RawExpr → RawExpr → Prop) (K : String → Prop) (r : Nat)
    (u : ElabScope → String → Nat) (p : Part) : Prop :=
  ∀ sc a a', R a a' → exprPotential (raised K r u p sc).w a' ≤ exprPotential (raised K r u p sc).w a

/-- A statement without a call of its own has the value without heads. -/
theorem rootless_value {s : RawStmt} (none : s.flatMapDeep roots = []) :
    value (raised K r u p) (.stmt s) sc = base (fun sc => charge K r (u sc)) p (.stmt s) sc := by
  cases p <;> simp [value, Scheme.weight, none, most, raised, scheme]

/-- **The raised form meets what the comparisons use**, if the passes write no name in `K` and no
charged name. No bound of `u` by `r` is needed. -/
theorem raised_reads [FreshNames] (out : ∀ f, Written f → ¬ K f)
    (free : ∀ f, Written f → u sc f = 0) (keep : OutputsKeep R K r u p) :
    Reads C R (value (raised K r u p)) (raised K r u p sc).w sc := by
  have written (f) (h : Written f) : charge K r (u sc) f = 0 := (if_neg (out f h)).trans (free f h)
  have conditions := TryPushCodings.count_conditions written
  refine ⟨by cases p <;> rfl, fun T y x => ?_, fun {Γ s s'} prep e he => ?_, fun {e i} q => ?_,
    keep sc _ _⟩
  · refine Nat.le_zero.mp (DispatchReserve.Fits.value ⟨rfl, DispatchReserve.weight_le.mpr
      ⟨fun e he => ?_, Nat.le_refl _, nofun⟩⟩)
    cases List.mem_singleton.mp he; cases p <;> exact Nat.le_refl _
  · refine Nat.le_trans ((peak_le.mp (Nat.le_refl _)).1 e he) (Nat.le_trans ?_
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_add_right _ _)))
    cases p with
    | leading => exact PassCodings.prepared_peak conditions prep
    | payment => exact PassPaymentCharges.prepared_peak ⟨fun f h _ => written f h⟩ prep
  · have same : value (raised K r u p) i sc = base (fun sc => charge K r (u sc)) p i sc := by
      clear keep
      induction q with
      | call | named => cases p <;> rfl
      | operand _ _ ih => exact ih
      | generated g => exact rootless_value (generated_roots g)
    rw [same]
    cases p with
    | leading =>
      rw [base, DispatchReserve.value_count]
      exact TryPushCodings.requests_le conditions (keep sc) q
    | payment =>
      have same : base (fun sc => charge K r (u sc)) .payment i sc = value (fun _ => scheme
        (charge K r (u sc)) (fun _ => 0) .payment) i sc := by cases i <;> rfl
      rw [same, DispatchReserve.value_payment]
      exact (stays_nat_iff.mp (LoopPaymentCharges.requests_stays (sc := sc)
          (written _ (.fixed (by decide))) (keep sc) q))

section Enter
variable [FreshNames]
/-- **The named input**: at each getter call of a name outside `K` that `b.m(args);` reaches, the left
side of `DispatchReserve.hoist_callRet_iff`. It is not proved here. -/
def EntryOutside (C : Contract) (R : RawExpr → RawExpr → Prop) (K : String → Prop) (r : Nat)
    (u : ElabScope → String → Nat) (p : Part) (m : String) (b : RawExpr) (args : List RawExpr)
    (sc : ElabScope) : Prop :=
  ∀ g as, Reached C R m b args sc g as → ¬ K g →
    value (raised K r u p) (getterCall g as) sc ≤ value (raised K r u p) (.hoist (.call g as)) sc

/-- **A getter pays for its head exactly if it is in `K` or charged the reserve.** -/
theorem entryOutside_iff : EntryOutside C R K r u p m b args sc ↔
    ∀ g as, Reached C R m b args sc g as → K g ∨ r ≤ u sc g :=
  forall_congr' fun g => forall_congr' fun as => forall_congr' fun _ => by
    rw [getterCall, DispatchReserve.hoist_callRet_iff, (DispatchReserve.raised_enter g).2]
    by_cases h : K g <;> simp [h]

/-- **The comparisons at the raised form**, for any charges `u` that are free at the names that the
passes write. A getter in `K` pays for itself. -/
theorem raised_le (out : ∀ f, Written f → ¬ K f) (free : ∀ f, Written f → u sc f = 0)
    (keep : OutputsKeep R K r u p) (entry : EntryOutside C R K r u p m b args sc)
    (h : Asked C R m b args sc i) :
    value (raised K r u p) i sc ≤ value (raised K r u p) (.stmt (own m b args)) sc :=
  asked_le (raised_reads out free keep) (fun g as reached =>
    DispatchReserve.hoist_callRet_iff.mpr
      ((DispatchReserve.raised_enter g).2.mpr (entryOutside_iff.mp entry g as reached))) h
end Enter

/-- The leading component of the raised common rank: the count of calls with a reserve of one. -/
noncomputable abbrev leading (K : String → Prop) : Call → ElabScope → Nat :=
  value (raised K 1 LeadingCount.lead .leading)
/-- The payment component, with a reserve of three. -/
noncomputable abbrev payment (K : String → Prop) : Call → ElabScope → Nat :=
  value (raised K 3 (fun _ => sliced hoistWeights.call) .payment)
/-- The two components before any last one. -/
noncomputable abbrev rank (K : String → Prop) (q : Call → ElabScope → Nat) :
    Call → ElabScope → (Nat × Nat) × Nat := pair (pair (leading K) (payment K)) q

/-- **The facts about the output relation**, supplied by `et3r-rank-open-discharge`. -/
structure Outputs (R : RawExpr → RawExpr → Prop) (K : String → Prop) : Prop where
  count : OutputsKeep R K 1 LeadingCount.lead .leading
  payment : OutputsKeep R K 3 (fun _ => sliced hoistWeights.call) .payment

/-- The passes write no charged name. -/
theorem written_free (sc : ElabScope) (f : String) (h : Written f) :
    LeadingCount.lead sc f = 0 ∧ sliced hoistWeights.call f = 0 :=
  ⟨LeadingCount.lead_other (PassCodings.coding_unwritten h), if lit : f = bytesLitName then
    lit ▸ TryPushPaymentCharges.sliced_literal else PassPaymentCharges.sliced_free.free f h lit⟩

section Rank
variable [FreshNames]
/-- The named input at both components. -/
structure Entries (C : Contract) (R : RawExpr → RawExpr → Prop) (K : String → Prop) (m : String)
    (b : RawExpr) (args : List RawExpr) (sc : ElabScope) : Prop where
  count : EntryOutside C R K 1 LeadingCount.lead .leading m b args sc
  payment : EntryOutside C R K 3 (fun _ => sliced hoistWeights.call) .payment m b args sc

/-- **It holds at both exactly if every getter that is reached is in `K`**: no name is charged one by
the count and three by the payment. -/
theorem entries_iff : Entries C R K m b args sc ↔ ∀ g as, Reached C R m b args sc g as → K g := by
  constructor
  · intro ⟨count, pay⟩ g as reached
    refine (entryOutside_iff.mp count g as reached).elim id fun one =>
      (entryOutside_iff.mp pay g as reached).elim id fun three => absurd one ?_
    have slice : g = "#slice" ∨ g = "#sliceCopy" := Decidable.byContradiction fun no => by
      simp [sliced, hoistWeights, not_or.mp no] at three
    rw [LeadingCount.lead_other (by rcases slice with rfl | rfl <;> decide)]; decide
  · exact fun all => ⟨entryOutside_iff.mpr fun g as reached => .inl (all g as reached),
      entryOutside_iff.mpr fun g as reached => .inl (all g as reached)⟩

variable {q : Call → ElabScope → Nat} {f : String} {as : List RawExpr} {a : RawExpr}
  (out : ∀ f, Written f → ¬ K f) (keep : Outputs R K)
include out keep

/-- **Neither component rises at a request of `b.push(…);` or `b.pop(…);`.** -/
theorem own_le (entry : Entries C R K m b args sc) (h : Asked C R m b args sc i) :
    leading K i sc ≤ leading K (.stmt (own m b args)) sc ∧
      payment K i sc ≤ payment K (.stmt (own m b args)) sc :=
  ⟨raised_le out (fun f h => (written_free sc f h).1) keep.count entry.count h,
    raised_le out (fun f h => (written_free sc f h).2) keep.payment entry.payment h⟩

/-- What a last component `q` still owes: it drops at each request where both components tie. It is a
premise below, not a result. -/
def Last (C : Contract) (R : RawExpr → RawExpr → Prop) (K : String → Prop)
    (q : Call → ElabScope → Nat) (m : String) (b : RawExpr) (args : List RawExpr) (sc : ElabScope) : Prop :=
  ∀ i, Asked C R m b args sc i → leading K i sc = leading K (.stmt (own m b args)) sc →
    payment K i sc = payment K (.stmt (own m b args)) sc → q i sc < q (.stmt (own m b args)) sc

/-- **The comparison at the raised rank**: every request drops exactly if `Last` holds. -/
theorem own_rel_iff (entry : Entries C R K m b args sc) :
    (∀ i, Asked C R m b args sc i →
      WellFoundedRelation.rel (rank K q i sc) (rank K q (.stmt (own m b args)) sc)) ↔
      Last C R K q m b args sc := by
  refine forall_congr' fun i => forall_congr' fun h => ?_
  have ⟨first, second⟩ := own_le out keep entry h
  rw [rank, rel_iff, Falls, rel_iff, falls_nat_iff, Prod.mk.injEq]
  omega

/-- **`f(as).push(a);`** at each request of `PushAsked`. -/
theorem receiverPush_rel (entry : Entries C R K "push" (.call f as) [a] sc)
    (last : Last C R K q "push" (.call f as) [a] sc) (h : TryPushPaymentCharges.PushAsked C R f as a sc i) :
    WellFoundedRelation.rel (rank K q i sc) (rank K q (.stmt (pushOn (.call f as) a)) sc) :=
  (own_rel_iff out keep entry).mpr last i (.of_push h)

/-- **Where the number of arguments is refused there is no entry to pay**: `b.push(a, a', …);` and
`b.pop(a, …);`, for every `b`. -/
theorem refused_rel (refused : ¬ Calls m args) (last : Last C R K q m b args sc)
    (h : Asked C R m b args sc i) :
    WellFoundedRelation.rel (rank K q i sc) (rank K q (.stmt (own m b args)) sc) :=
  (own_rel_iff out keep (entries_iff.mpr fun _ _ reached => (refused reached.1).elim)).mpr last i h

/-- **`b.push(a);`**, `b` no call: the bounds of `StatementPushValueGeneralOrder.pushValue`. -/
theorem pushValue_bounds (entry : ∀ sc, Entries C R K "push" b [a] sc)
    (last : ∀ sc, Last C R K q "push" b [a] sc) :
    StatementPushValueGeneralOrder.PushValueBounds C R (rank K q) b a :=
  have drop sc := (own_rel_iff out keep (entry sc)).mpr (last sc)
  ⟨fun sc _ _ _ prep _ he i hi => drop sc i (.first prep (hoistedFirst_eq _ _ ▸ he) hi),
    fun sc _ _ _ _ _ _ _ T y z => drop sc _ (.late T y z),
    fun sc _ _ _ _ _ _ prep got => drop sc _
      (.getter ⟨.inr ⟨rfl, _, rfl⟩, _, _, _, prep, (received_getter got).1⟩),
    fun sc _ _ _ _ _ _ prep got _ _ _ _ _ _ _ i hi => drop sc i (.pushed prep (received_getter got).2 hi)⟩

/-- **`b.push(a, a', …);`**, for every `b`: the field `pushMany`. -/
theorem pushMany_always {a' : RawExpr} (within : AnyHoistV2.WithinV2 C R (rank K q))
    (last : ∀ sc, Last C R K q "push" b (a :: a' :: args) sc) :
    Always C (rank K q) (.call (.field b "push") (a :: a' :: args)) := fun sc st memo => by
  have drop i := refused_rel out keep (i := i) (by simp [Calls]) (last sc)
  refine StatementPushManyGeneralOrder.pushMany within b a a' args sc st memo
    (fun _ _ _ _ _ prep _ he i hi => drop i (.first prep he hi))
    (fun _ _ _ _ _ _ _ _ T y x => drop _ (.late T y x))
    fun e _ _ _ ordinary prep x hx i hi => drop i (.first prep ?_ hi)
  cases e <;> first | exact hx | exact (ordinary _ _ rfl).elim
end Rank

/-! ## `uint()` as a getter

The passes write the name `uint`, so it is outside `K`: its call is free and its head costs the
reserve. -/

/-- `uint().push(0);`, `uint().push();` and `uint().pop();`. -/
def Uint (m : String) (args : List RawExpr) : Prop :=
  (m = "push" ∨ m = "pop") ∧ args = [] ∨ m = "push" ∧ args = [.num 0]

private abbrev uint (m : String) (args : List RawExpr) : RawStmt := own m (.call "uint" []) args

/-- The passes keep these statements. -/
private theorem uint_passes [FreshNames] (hm : Uint m args) (Γ : ECtx) :
    (uint m args).mapExprsM (RawExpr.orderNamed []) = .ok (uint m args) ∧
    (uint m args).mapExprsM (fnPure C Γ) = .ok (uint m args) ∧
    bytesStmt C Γ (uint m args) = .ok (uint m args) ∧
    (uint m args).mapExprsM (narrowPure C false Γ) = .ok (uint m args) := by
  have order : RawExpr.orderNamed [] (.field (.call "uint" []) m) = .ok (.field (.call "uint" []) m) := by
    unfold RawExpr.orderNamed RawExpr.mapM
    cases h : RawExpr.mapMSlack + _ with
    | zero => simp [RawExpr.mapMSlack] at h
    | succ fuel => cases fuel with
      | zero => exact absurd h (by simp [RawExpr.mapMSlack, RawExpr.fuel]; try omega)
      | succ fuel => simp [RawExpr.mapMFuel, show ModOp.ofName? "uint" = none from by decide]; try rfl
  have fn : fnPure C Γ (.field (.call "uint" []) m) = .ok (.field (.call "uint" []) m) := by
    rw [fnPure_field, if_neg (by rcases hm with ⟨rfl | rfl, _⟩ | ⟨rfl, _⟩ <;> decide), extMember?_match_eq,
      show extMember? C Γ (.field (.call "uint" []) m) = none by simp [extMember?, extRecv?, synth], fnPure_call_nil]; rfl
  have call : bytesPure C Γ (.call "uint" []) = .ok (.call "uint" []) := by
    rw [bytesPure_call C Γ _ _ (by decide)]
    simp [show bytesTy? "uint" = none from by decide, dynBytesTy, encodeBuiltin,
      show "uint".startsWith "#bytesPrefix" = false from by decide]
    split <;> rfl
  have bytes : bytesPure C Γ (.field (.call "uint" []) m) = .ok (.field (.call "uint" []) m) := by
    rw [bytesPure_field C Γ _ m (by rcases hm with ⟨rfl | rfl, _⟩ | ⟨rfl, _⟩ <;> decide), call]; rfl
  have narrow : narrowPure C false Γ (.field (.call "uint" []) m) = .ok (.field (.call "uint" []) m) := by
    rw [narrowPure_field, narrowPure_call]; rfl
  have lit (n) : toBytesAt? C Γ n (.num 0) (.num 0) = .ok (.num 0) := by
    cases n <;> simp only [toBytesAt?, toBytesAt, (bytesOf?_other C Γ).1] <;> rfl
  rcases hm with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [bytesStmt, RawStmt.mapExprsM, order, fn, bytes, narrow, List.mapM_cons, List.mapM_nil,
      (orderNamed_leaves _).1, (fnPure_other C _).1, (bytesPure_other C _).1, (narrowPure_other C _ _).1]
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · refine ⟨rfl, rfl, ?_, rfl⟩
    change (toBytesAt? C Γ _ (.num 0) (.num 0) >>= _) = _
    rw [lit]; rfl

/-- A stage that keeps the state, in front of the rest. -/
private theorem pass {β γ : Type} {F : ElabM β} {G : β → ElabM γ} {sc st memo v out}
    (run : F sc st memo = .ok ((v, st), memo)) (rest : G v sc st memo = out) :
    (F >>= G) sc st memo = out := by
  change (F sc st memo >>= fun v => G v.1.1 sc v.1.2 v.2) = _
  rw [run]; exact rest

private theorem lifted {β : Type} {x : Except String β} {v : β} (h : x = .ok v) (sc st memo) :
    ElabM.lift x sc st memo = .ok ((v, st), memo) := by rw [h]; rfl

/-- **Production calls the getter `uint()` at these statements**, in a scope without functions, in
every contract: a refusal of that call refuses the statement. -/
theorem uint_asks [FreshNames] (hm : Uint m args) (st memo) (K : DecodeKnot C) (err : String)
    (refuses : ∀ st m, K (getterCall "uint" []) {funs := []} st m = .error err) :
    knotF C K (.stmt (own m (.call "uint" []) args)) {funs := []} st memo = .error err := by
  have ⟨order, fn, bytes, narrow⟩ := uint_passes (C := C) hm st.1
  have whole : narrowWholeUse? C st.1 (.field (.call "uint" []) m) = none := by
    have inner : narrowWholeUse? C st.1 (.call "uint" []) = none := by rw [narrowWholeUse?]; simp
    rw [narrowWholeUse?]; simp [narrowBase?, narrowWhole, inner, placeShape, widthPath?]
  have zero : narrowWholeUse? C st.1 (.num 0) = none := by rw [narrowWholeUse?] <;> nofun
  have ⟨e, syn⟩ : ∃ e, synth C st.1.toNCtx (.call "uint" []) = .error e :=
    ⟨_, by rw [synth] <;> first | rfl | simp⟩
  have prep (st memo) : (callBodyRec C K).hoistStmt (uint m args) {funs := []} st memo =
      .ok ((([], uint m args), st), memo) := by
    rw [StmtConditional.statementPrepare_eq]
    rcases hm with ⟨rfl | rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      (change (hoistCallArgsWith C _ _ "uint" [] {funs := []} st memo >>= _) = _
       unfold hoistCallArgsWith
       refine Eq.trans (congrArg (· >>= _) (?_ : _ = .ok ((([], []), st), memo))) rfl
       refine pass rfl (pass rfl ?_)
       generalize (fnTyOf? C _ "uint").isSome = b
       cases b <;> rfl)
  rw [StmtConditional.statementEntry_eq, elabStmtPClosedWith]
  unfold elabStmtPWith
  rcases hm with ⟨rfl | rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    repeat' first
      | refine pass (lifted order _ _ _) ?_
      | refine pass (lifted fn _ _ _) ?_
      | refine pass (lifted bytes _ _ _) ?_
      | refine pass rfl ?_
    dsimp only [own]
    rw [if_neg (by first | exact Bool.false_ne_true | (rw [syn]; exact Bool.false_ne_true))]
    try (refine pass rfl ?_; dsimp only; rw [if_neg Bool.false_ne_true])
    refine pass (F := forIn _ _ _) (v := PUnit.unit) (by
      simp only [RawStmt.exprs, List.map, List.forIn_cons, List.forIn_nil, whole, zero]; rfl) ?_
    refine pass rfl (pass rfl (pass rfl (pass (lifted narrow _ _ _) ?_)))
    refine pass (F := (callBodyRec C K).hoistStmt _) (prep _ _) ?_
    refine pass rfl (pass rfl ?_)
    change ((callBodyRec C K).elabStmt1 (own _ _ _) _ st memo >>= _) = _
    rw [StmtConditional.statementFinal_eq]
    change ((K (getterCall "uint" []) {funs := []} st memo >>= _) >>= _) = _
    rw [refuses]; rfl

open Classical in
/-- **A getter call whose refusal refuses the statement is a site of every certificate**, so the selected
decrease holds only if the rank drops to it. -/
theorem refused_drops [FreshNames] {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))] {d : Call → ElabScope → α} {s : RawStmt}
    {g : String} {as : List RawExpr} {sc st memo}
    (asks : ∀ (K : DecodeKnot C) err, (∀ st m, K (getterCall g as) sc st m = .error err) →
      knotF C K (.stmt s) sc st memo = .error err)
    (h : StmtArmConditional.StmtSelectedDecreasesAt C d s sc st memo) :
    WellFoundedRelation.rel (d (getterCall g as) sc) (d (.stmt s) sc) := by
  obtain ⟨sites, trace, low⟩ := h
  refine Classical.byContradiction fun high => ?_
  let K (err : String) : DecodeKnot C := fun j sc' st m =>
    if j = getterCall g as ∧ sc' = sc then .error err else knotWith (ElabV3.weightedRank C d) C j sc' st m
  have run (err) := (UncheckedNegationEntryV2.traceV2_agree_sites (other := K err) trace
    fun site hs => (if_neg fun ⟨same, scope⟩ => high (by
      have := low site hs
      rw [same, scope] at this
      cases this with
      | left _ _ h => exact absurd h (WellFoundedRelation.wf.induction
          (C := fun x => ¬ WellFoundedRelation.rel x x) _ fun x ih h => ih x h h)
      | right _ h => exact h)).symm).trans (asks (K err) err fun _ _ => if_pos ⟨rfl, rfl⟩)
  exact absurd (Except.error.inj ((run "a").symm.trans (run "b"))) (by decide)

/-- **The leading component rises from `uint().m(args);` to its getter call**, from zero to one. -/
theorem uint_rises (out : ¬ K "uint") (hm : Uint m args) :
    leading K (.stmt (own m (.call "uint" []) args)) sc = 0 ∧ leading K (getterCall "uint" []) sc = 1 := by
  have zero : LeadingCount.lead sc "uint" = 0 := LeadingCount.lead_other (by decide)
  constructor
  · have rootless := own_roots (b := .call "uint" []) (args := args) (hm.elim (·.1) (.inl ·.1))
    rcases hm with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      simp [value, Scheme.weight, rootless, peak, most, RawStmt.exprs, raised, scheme, charge, out,
        zero, exprPotential, exprPotentials, OutputCodings.callWeights]
  · simp [value, raised, scheme, zero, exprPotentials]

/-- **The families `receiverPush`, `pushEmpty` and `pop` fail at the raised rank**, for every
contract, every `K` without the name `uint` and every last component. -/
theorem families_fail [FreshNames] (C : Contract) (out : ¬ K "uint") (q : Call → ElabScope → Nat) :
    (¬ ∀ f as a, Always C (rank K q) (.call (.field (.call f as) "push") [a])) ∧
    (¬ ∀ b, Always C (rank K q) (.call (.field b "push") [])) ∧
    ¬ ∀ b args, Always C (rank K q) (.call (.field b "pop") args) := by
  have fails {m args} (hm : Uint m args)
      (always : Always C (rank K q) (own m (.call "uint" []) args)) : False := by
    have low := refused_drops (fun K err => uint_asks hm ([], 0) {} K err) (always {funs := []} ([], 0) {})
    have ⟨zero, one⟩ := uint_rises (sc := {funs := []}) out hm
    rw [rank, rel_iff, Falls, rel_iff, falls_nat_iff, Prod.mk.injEq] at low
    omega
  exact ⟨fun all => fails (.inr ⟨rfl, rfl⟩) (all _ _ _), fun all => fails (.inl ⟨.inl rfl, rfl⟩) (all _),
    fun all => fails (.inl ⟨.inr rfl, rfl⟩) (all _ _)⟩

/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementPush.families_fail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms families_fail

/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementPush.pushMany_always' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pushMany_always

end Solidity.ElabKnotLaws.RankClosed.RaisedStatementPush

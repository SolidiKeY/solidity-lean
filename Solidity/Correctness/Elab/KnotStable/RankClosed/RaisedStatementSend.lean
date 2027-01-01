import Solidity.Correctness.Elab.KnotStable.RankClosed.DispatchReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementAllGasSendGeneralOrder

/-!
# The all-gas send at the raised components of the common rank

`Request` lists what the arm of `(x, ) = r.call{value: a}("");` and of its declaration asks of the knot,
with the guards of `StatementAllGasSendGeneralOrder.anyValueSendV2`. `leads K` and `pays K` are the
leading count and the payment at `DispatchReserve.raised`, with the reserves 1 and 3.

* `request_le`: no request costs more than `n`, at any scheme with `Fit` and any component `V` with
  `Extends V S`, if `n` is at least the value of the send and the charge of the receive request
  (`SelfCovered`). It rests on `prepared_le` for the passes, `Fit.requests` for the hoists, `receive_value`
  for `receive` at `receiveReader`, and `write_value` for the write here and the false write in a branch.
* `raised_fit`: `Fit` at a raised form whose `K` and `u` meet `Admits`, from `OutputsKeep`.
* `final_descends_iff`: at `leads K` and `pays K`, if `K` has no name in `TryPushCodings.Written` and the
  named inputs hold, neither component rises, so before any last component `q` the rank descends at a
  request exactly if `q` drops where both tie. That `q` drops is not treated here.
* `always`: the field `StatementCasesV2.StatementFamilies.sendAllGas` from a descent at every `Request`, in
  any decidable well-founded order. A declared target that is not a name is refused (`refused`).

**The named inputs.**

* `OutputsKeep`, that a hoisted value costs no more than its source at each component, and `WithinV2` in
  `always`: for `et3r-rank-open-discharge`.
* `SelfCovered`: `DispatchReserve.roots` does not list the receive request, so it can fail at `value`
  (`landed_receive_rises`). `et3r-rank-closed-self-call-heads` is to give it by a version of the value.
* The entry inequality of `DispatchReserve.hoist_callRet_iff` is not needed: hoisting requests no
  `.callRet` (`request_callRet`).

**Other versions of the value.** `roots` is read only through `unrooted_value`; the list is empty by
`roots_callsOnly` at a `Bare` entry, and by computation in `send_value`. Every request is `Bare`: it holds
no call, `try` or send statement, so a version that charges only these more meets `Extends`.

**What fails.** At `value` with a positive reserve the receive request rises (`landed_receive_rises`),
and, with `#callValue` in `K`, so does the write to a declared target that is not a name
(`declared_write_rises`). By `rise_fails` a rise of the first component refutes the descent, whatever
follows it. **`Solidity.Goals.elabKernelTotal` is not proved here** and stays open.
-/
namespace Solidity.ElabKnotLaws.RankClosed.RaisedStatementSend
open Semantics ElabV2 ElabV3 ElabAgree StmtDecreases
open ElabAgree.HoistCallTailDecreases (Requests powerBlock)
open AnyHoistV2 (WithinV2 low_hoistsV2)
open DispatchReserve (Scheme Part scheme value raised charge roots)
open LoopCodings (most peak)
open StatementCasesV2 (Always)
open StatementLexLift (pair)

/-! ## The requests of the arm -/

/-- **What `.send T x r a true` requests**, with the guards and the preprocessing of `anyValueSendV2`.
A write is listed for any target of an assignment and for a name in a declaration; the arm refuses
any other declared target (`refused`). -/
inductive Request [FreshNames] (C : Contract) (R : RawExpr → RawExpr → Prop) (T : Option RawTy)
    (x r a : RawExpr) (sc : ElabScope) : Call → ElabScope → Prop
  | operand {Γ x' r' a' e i} : Prepared C sc Γ (.send T x r a true) (.send T x' r' a' true) →
      e = r' ∨ e = a' → Requests C R e i → Request C R T x r a sc i sc
  | receive {Γ x' r' a' v d} : Prepared C sc Γ (.send T x r a true) (.send T x' r' a' true) →
      R a' v → sc.funs.find? (·.1 == "receive") = some ("receive", d) →
      (d.params.isEmpty && d.rets.isEmpty && d.mods.isEmpty) = true →
      Request C R T x r a sc (.callRet "receive" [v] none 256 true false false true) (receiveReader d sc)
  | write {Γ x' r' a'} (b : Bool) : Prepared C sc Γ (.send T x r a true) (.send T x' r' a' true) →
      T = none ∨ (∃ n, x' = .name n) → Request C R T x r a sc (.stmt (.assign x' (.bool b))) sc
  | nested {Γ x' r' a'} : Prepared C sc Γ (.send T x r a true) (.send T x' r' a' true) →
      T = none ∨ (∃ n, x' = .name n) →
      Request C R T x r a sc (.stmt (.assign x' (.bool false))) {sc with top := false}

/-! ## The calls that a statement makes -/

/-- A call, a `try` or a send. -/
def calling : RawStmt → Bool
  | .call .. | .tryCall .. | .send .. => true
  | _ => false

/-- `f` lists something only at a call, a `try` or a send. -/
def CallsOnly (f : RawStmt → List RawExpr) : Prop := ∀ s, calling s = false → f s = []

theorem roots_callsOnly : CallsOnly roots := fun s h => by cases s <;> first | rfl | cases h

/-- No statement in the entry is a call, a `try` or a send, read off any such list. -/
def Bare (i : Call) : Prop := ∀ f, CallsOnly f → ∀ s, i = .stmt s → s.flatMapDeep f = []

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {T : Option RawTy} {x r a x' r' a' e : RawExpr}
  {sc sc' : ElabScope} {Γ : ECtx} {S : ElabScope → Scheme} {V : Call → ElabScope → Nat} {i : Call} {n : Nat}

/-- **What hoisting requests is bare.** -/
theorem request_bare (q : Requests C R e i) : Bare i := by
  induction q with
  | call | named => exact fun _ _ _ eq => nomatch eq
  | operand _ _ ih => exact ih
  | generated g =>
    rintro f (only : ∀ s, calling s = false → f s = []) _ ⟨⟩
    cases g with
    | assign | opAssign => simp [RawStmt.flatMapDeep, only, calling]
    | power _ _ _ _ _ hs | shortCircuit _ _ _ hs | ternary _ _ _ hs =>
      simp only [powerBlock, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;>
        simp [RawStmt.flatMapDeep, only, calling]

/-- Hoisting requests no `.callRet`, so the entry inequality of `DispatchReserve.hoist_callRet_iff` is
not needed for a send. -/
theorem request_callRet {f : String} {as : List RawExpr} {res : Option (Var × PrimTy)} {w : Nat}
    {t c₀ rn sf : Bool} : ¬ Requests C R e (.callRet f as res w t c₀ rn sf) := fun q => by
  generalize eq : Call.callRet f as res w t c₀ rn sf = i at q
  induction q <;> simp_all

/-- An outcome write is bare. -/
theorem write_bare (x : RawExpr) (b : Bool) : Bare (.stmt (.assign x (.bool b))) := by
  rintro f (only : ∀ s, calling s = false → f s = []) _ ⟨⟩
  simp [RawStmt.flatMapDeep, only, calling]

/-- `DispatchReserve.value` and any version of it that charges more, but not at a bare entry. -/
structure Extends (V : Call → ElabScope → Nat) (S : ElabScope → Scheme) : Prop where
  least : ∀ i sc, value S i sc ≤ V i sc
  bare : ∀ i sc, Bare i → V i sc = value S i sc

example (S : ElabScope → Scheme) : Extends (value S) S :=
  ⟨fun _ _ => Nat.le_refl _, fun _ _ _ => rfl⟩

/-! ## Any scheme -/

/-- A hoisted value costs no more than its source. Assumed where it is used;
`et3r-rank-open-discharge` is to supply it at the final `R`. -/
abbrev OutputsKeep (S : ElabScope → Scheme) (R : RawExpr → RawExpr → Prop) (sc : ElabScope) : Prop :=
  ∀ e v, R e v → exprPotential (S sc).w v ≤ exprPotential (S sc).w e

/-- **What the bounds ask of a scheme** in `sc`: the passes raise no statement, hoisting requests
nothing above its expression, and the two other readers of the arm charge as `sc` does. -/
structure Fit [FreshNames] (C : Contract) (R : RawExpr → RawExpr → Prop) (S : ElabScope → Scheme)
    (sc : ElabScope) : Prop where
  passes : ∀ Γ s s', Prepared C sc Γ s s' →
    peak (exprPotential (S sc).w) s' ≤ peak (exprPotential (S sc).w) s
  requests : ∀ e i, Requests C R e i → value S i sc ≤ exprPotential (S sc).w e
  receive : ∀ d, S (receiveReader d sc) = S sc
  branch : S {sc with top := false} = S sc
  bool : ∀ b, exprPotential (S sc).w (.bool b) = 0
  name : ∀ n, exprPotential (S sc).w (.name n) = 0

/-- **The charge of the receive request to the send**: the head `receive` and the amount,
asked only where `receive` passes the guards. The landed `value` of the send need not cover it
(`landed_receive_rises`). -/
abbrev SelfCovered (S : ElabScope → Scheme) (sc : ElabScope) (a : RawExpr) (n : Nat) : Prop :=
  ∀ d, sc.funs.find? (·.1 == "receive") = some ("receive", d) →
    (d.params.isEmpty && d.rets.isEmpty && d.mods.isEmpty) = true →
      (S sc).root (.call "receive" [a]) ≤ n

/-- The passes treat each operand of a send on its own. -/
private theorem prepared_each [FreshNames]
    (prep : Prepared C sc Γ (.send T x r a true) (.send T x' r' a' true)) :
    Prepared C sc Γ (.eval [x]) (.eval [x']) ∧ Prepared C sc Γ (.eval [r]) (.eval [r']) ∧
      Prepared C sc Γ (.eval [a]) (.eval [a']) := by
  obtain ⟨_, _, _, order, fn, bytes, narrow⟩ := prep
  have split {f : RawExpr → Except String RawExpr} {x r a s}
      (run : (RawStmt.send T x r a true).mapExprsM f = .ok s) :
      ∃ x' r' a', s = .send T x' r' a' true ∧ f x = .ok x' ∧ f r = .ok r' ∧ f a = .ok a' := by
    obtain ⟨_, hx, run⟩ := bind_ok run
    obtain ⟨_, hr, run⟩ := bind_ok run
    obtain ⟨_, ha, ⟨⟩⟩ := bind_ok run
    exact ⟨_, _, _, rfl, hx, hr, ha⟩
  obtain ⟨_, _, _, rfl, ox, or, oa⟩ := split order
  obtain ⟨_, _, _, rfl, fx, fr, fa⟩ := split fn
  obtain ⟨_, mid, ⟨⟩⟩ := bind_ok bytes
  obtain ⟨_, _, _, rfl, bx, br, ba⟩ := split mid
  obtain ⟨_, _, _, ⟨⟩, nx, nr, na⟩ := split narrow
  have all {e e₁ e₂ e₃ e'} (h₁ : RawExpr.orderNamed sc.funs e = .ok e₁) (h₂ : fnPure C Γ e₁ = .ok e₂)
      (h₃ : bytesPure C Γ e₂ = .ok e₃) (h₄ : narrowPure C sc.unchecked Γ e₃ = .ok e') :
      Prepared C sc Γ (.eval [e]) (.eval [e']) := by
    refine ⟨.eval [e₁], .eval [e₂], .eval [e₃], ?_⟩
    simp only [bytesStmt, RawStmt.mapExprsM, List.mapM_cons, List.mapM_nil, h₁, h₂, h₃, h₄]
    exact ⟨rfl, rfl, rfl, rfl⟩
  exact ⟨all ox fx bx nx, all or fr br nr, all oa fa ba na⟩

/-- **A statement whose `roots` are empty costs its expressions and its loops**: the one place that
reads `roots` off a value. -/
theorem unrooted_value {s : RawStmt} (none : s.flatMapDeep roots = []) : value S (.stmt s) sc =
    peak (exprPotential (S sc).w) s + (S sc).unit * ElabLoopMeasure.stmtCount s := by
  simp only [value, Scheme.weight, none, most, Nat.max_zero]

/-- **The send as `value` reads it**: its own expressions, without the target in a declaration. -/
theorem send_value (g : Bool) : value S (.stmt (.send T x r a g)) sc =
    most (exprPotential (S sc).w) (RawStmt.send T x r a g).exprs := by
  rw [unrooted_value (by rw [RawStmt.flatMapDeep_eq]; rfl)]
  simp [peak, ElabLoopMeasure.stmtCount]

section Bounds
variable [FreshNames] (fit : Fit C R S sc)
include fit

/-- An outcome write costs its target, in the statement's scope and in a branch. -/
theorem write_value (ext : Extends V S) (x : RawExpr) (b : Bool) :
    V (.stmt (.assign x (.bool b))) sc = exprPotential (S sc).w x ∧
    V (.stmt (.assign x (.bool b))) {sc with top := false} = exprPotential (S sc).w x := by
  have none := write_bare x b roots roots_callsOnly _ rfl
  rw [ext.bare _ _ (write_bare x b), ext.bare _ _ (write_bare x b), unrooted_value none,
    unrooted_value none, fit.branch]
  simp [peak, ElabLoopMeasure.stmtCount, RawStmt.exprs, most, fit.bool]

/-- **The passes raise neither the target, the receiver nor the amount.** -/
theorem prepared_le (prep : Prepared C sc Γ (.send T x r a true) (.send T x' r' a' true)) :
    exprPotential (S sc).w x' ≤ exprPotential (S sc).w x ∧
    exprPotential (S sc).w r' ≤ exprPotential (S sc).w r ∧
    exprPotential (S sc).w a' ≤ exprPotential (S sc).w a := by
  have one {e e'} (run : Prepared C sc Γ (.eval [e]) (.eval [e'])) :
      exprPotential (S sc).w e' ≤ exprPotential (S sc).w e := by
    simpa [peak, RawStmt.exprs, most, LoopCodings.peaks, RawStmt.blocks] using fit.passes Γ _ _ run
  have ⟨hx, hr, ha⟩ := prepared_each prep
  exact ⟨one hx, one hr, one ha⟩

/-- **The receive request**, read at `receiveReader`, costs the head and the hoisted amount as `sc`
reads them. No version of the value changes it. -/
theorem receive_value (ext : Extends V S) (d : FunDecl) (v : RawExpr) :
    V (.callRet "receive" [v] none 256 true false false true) (receiveReader d sc) =
      (S sc).root (.call "receive" [v]) := by
  rw [ext.bare _ _ (by rintro _ _ _ ⟨⟩), value, fit.receive]; rfl

/-- **No request of the arm costs more than `n`**, if `n` is at least the value of the send and at least
the charge of the receive request, and hoisted values cost no more than their sources. -/
theorem request_le (ext : Extends V S) (keep : OutputsKeep S R sc)
    (whole : V (.stmt (.send T x r a true)) sc ≤ n) (self : SelfCovered S sc a n)
    (q : Request C R T x r a sc i sc') : V i sc' ≤ n := by
  have low := Nat.le_trans (ext.least _ _) whole
  rw [send_value] at low
  have ⟨hr, ha, hx⟩ : exprPotential (S sc).w r ≤ n ∧ exprPotential (S sc).w a ≤ n ∧
      (T = none → exprPotential (S sc).w x ≤ n) := by
    cases T <;> simp [RawStmt.exprs, most] at low ⊢ <;> omega
  have target {Γ x' r' a'} (prep : Prepared C sc Γ (.send T x r a true) (.send T x' r' a' true))
      (known : T = none ∨ ∃ n, x' = .name n) : exprPotential (S sc).w x' ≤ n := by
    rcases known with none | ⟨m, rfl⟩
    · exact Nat.le_trans (prepared_le fit prep).1 (hx none)
    · rw [fit.name]; exact Nat.zero_le _
  cases q with
  | operand prep mem q =>
    rw [ext.bare _ _ (request_bare q)]
    have ⟨_, lr, la⟩ := prepared_le fit prep
    refine Nat.le_trans (fit.requests _ _ q) ?_
    rcases mem with rfl | rfl <;> omega
  | receive prep out found plain =>
    rw [receive_value fit ext]
    have := keep _ _ out
    have := (prepared_le fit prep).2.2
    have := self _ found plain
    simp only [Scheme.root, exprPotentials] at this ⊢; omega
  | write b prep known => rw [(write_value fit ext _ b).1]; exact target prep known
  | nested prep known => rw [(write_value fit ext _ false).2]; exact target prep known

end Bounds

/-! ## The raised form -/

variable {K : String → Prop} {u : ElabScope → String → Nat} {r₀ : Nat} {p : Part}

/-- **What the raised form asks of `K` and `u`**; that the reserve bounds `u` is not needed. -/
structure Admits (K : String → Prop) (u : ElabScope → String → Nat) : Prop where
  out : ∀ f, TryPushCodings.Written f → ¬ K f
  free : ∀ sc f, TryPushCodings.Written f → u sc f = 0
  receive : ∀ sc d, u (receiveReader d sc) = u sc
  branch : ∀ sc : ElabScope, u {sc with top := false} = u sc

/-- `receiveReader` keeps the declared names, all that `lead` asks of a scope. -/
theorem lead_admits (out : ∀ f, TryPushCodings.Written f → ¬ K f) : Admits K LeadingCount.lead where
  out := out
  free _ _ w := LeadingCount.lead_other (PassCodings.coding_unwritten w)
  receive sc d := by
    have names (f : String) : (receiveReader d sc).funs.all (·.1 != f) = sc.funs.all (·.1 != f) := by
      simp only [receiveReader, List.all_map]
      congr 1; funext ⟨n, e⟩; simp only [Function.comp]; split <;> rfl
    funext f
    simp only [LeadingCount.lead, LeadingCount.counted, funext fun f =>
      show CallCodings.coding (receiveReader d sc) f = CallCodings.coding sc f by
        simp only [CallCodings.coding, names]]
  branch _ := rfl

theorem sliced_admits (out : ∀ f, TryPushCodings.Written f → ¬ K f) :
    Admits K fun _ => SlicePayment.sliced LoopPayment.hoistWeights.call where
  out := out
  free _ f w := by
    by_cases lit : f = bytesLitName
    · subst lit; decide
    · exact PassPaymentCharges.sliced_free.free f w lit
  receive _ _ := rfl
  branch _ := rfl

/-- **The raised form is fit**, if hoisted values cost no more than their sources. -/
theorem raised_fit [FreshNames] (h : Admits K u) (keep : OutputsKeep (raised K r₀ u p) R sc) :
    Fit C R (raised K r₀ u p) sc := by
  have zero (f) (w : TryPushCodings.Written f) : charge K r₀ (u sc) f = 0 :=
    (if_neg (h.out f w)).trans (h.free sc f w)
  refine ⟨fun Γ s s' prep => ?_, fun e i q => ?_, fun d => ?_, ?_, fun b => ?_, fun n => ?_⟩
  · cases p with
    | payment => exact PassPaymentCharges.prepared_peak ⟨fun f w _ => zero f w⟩ prep
    | leading => exact PassCodings.prepared_peak (TryPushCodings.count_conditions zero) prep
  · have bare := request_bare q
    cases p with
    | payment =>
      have low := StatementLexLift.stays_nat_iff.mp (LoopPaymentCharges.requests_stays
        (u := charge K r₀ (u sc)) (sc := sc) (sc' := sc) (zero _ (.fixed (by decide))) keep q)
      cases i with
      | stmt s =>
        rw [unrooted_value (bare _ roots_callsOnly s rfl)]
        exact Nat.le_trans (Nat.le_of_eq (congrArg _ (Nat.one_mul _))) low
      | hoist => exact low
      | callRet => exact (request_callRet q).elim
    | leading =>
      have low := TryPushCodings.requests_le
        (TryPushCodings.count_conditions (c := charge K r₀ (u sc)) zero) keep q
      cases i with
      | stmt s =>
        rw [unrooted_value (bare _ roots_callsOnly s rfl)]
        exact Nat.le_trans (Nat.le_of_eq (congrArg _ (Nat.zero_mul _))) low
      | hoist => exact low
      | callRet => exact (request_callRet q).elim
  · simp only [raised, h.receive]
  · simp only [raised, h.branch]
  all_goals cases p <;> rfl

/-- **The leading component of the common rank.** -/
noncomputable abbrev leads (K : String → Prop) : ElabScope → Scheme := raised K 1 LeadingCount.lead .leading
/-- **The payment component of the common rank.** -/
noncomputable abbrev pays (K : String → Prop) : ElabScope → Scheme :=
  raised K 3 (fun _ => SlicePayment.sliced LoopPayment.hoistWeights.call) .payment

/-- The order of the triple, read off its parts. -/
private theorem triple_iff {V₁ V₂ q : Call → ElabScope → Nat} {i j : Call} :
    WellFoundedRelation.rel (pair (pair V₁ V₂) q i sc') (pair (pair V₁ V₂) q j sc) ↔
      V₁ i sc' < V₁ j sc ∨ V₁ i sc' = V₁ j sc ∧
        (V₂ i sc' < V₂ j sc ∨ V₂ i sc' = V₂ j sc ∧ q i sc' < q j sc) := by
  rw [StatementLexLift.rel_iff, StatementLexLift.Falls, StatementLexLift.rel_iff, StatementLexLift.Falls]
  change ((V₁ i sc' < V₁ j sc ∨ _ = _ ∧ V₂ i sc' < V₂ j sc) ∨ (_, _) = (_, _) ∧ _) ↔ _
  simp only [Prod.mk.injEq]
  omega

/-- **Behind two components that do not rise**, the triple descends exactly if its last part drops
where both tie. -/
theorem descends_iff {V₁ V₂ q : Call → ElabScope → Nat} {i j : Call}
    (one : V₁ i sc' ≤ V₁ j sc) (two : V₂ i sc' ≤ V₂ j sc) :
    WellFoundedRelation.rel (pair (pair V₁ V₂) q i sc') (pair (pair V₁ V₂) q j sc) ↔
      (V₁ i sc' = V₁ j sc → V₂ i sc' = V₂ j sc → q i sc' < q j sc) := by
  rw [triple_iff]; omega

/-- **The comparisons of the field `sendAllGas` at the common rank**: no request of the arm raises
either component, so before any last component `q` the rank descends exactly if `q` drops where both
tie. `V₁` and `V₂` are the components or versions of them that cover the receive request. -/
theorem final_descends_iff [FreshNames] {V₁ V₂ q : Call → ElabScope → Nat}
    (out : ∀ f, TryPushCodings.Written f → ¬ K f)
    (ext₁ : Extends V₁ (leads K)) (ext₂ : Extends V₂ (pays K))
    (keep₁ : OutputsKeep (leads K) R sc) (keep₂ : OutputsKeep (pays K) R sc)
    (self₁ : SelfCovered (leads K) sc a (V₁ (.stmt (.send T x r a true)) sc))
    (self₂ : SelfCovered (pays K) sc a (V₂ (.stmt (.send T x r a true)) sc))
    (req : Request C R T x r a sc i sc') :
    (V₁ i sc' ≤ V₁ (.stmt (.send T x r a true)) sc ∧ V₂ i sc' ≤ V₂ (.stmt (.send T x r a true)) sc) ∧
    (WellFoundedRelation.rel (pair (pair V₁ V₂) q i sc')
        (pair (pair V₁ V₂) q (.stmt (.send T x r a true)) sc) ↔
      (V₁ i sc' = V₁ (.stmt (.send T x r a true)) sc → V₂ i sc' = V₂ (.stmt (.send T x r a true)) sc →
        q i sc' < q (.stmt (.send T x r a true)) sc)) :=
  have one := request_le (raised_fit (lead_admits out) keep₁) ext₁ keep₁ (Nat.le_refl _) self₁ req
  have two := request_le (raised_fit (sliced_admits out) keep₂) ext₂ keep₂ (Nat.le_refl _) self₂ req
  ⟨⟨one, two⟩, descends_iff one two⟩

/-- The two conditions on `K` hold at the working instance `Callable`. -/
example : DispatchReserve.Callable callValueName ∧
    ∀ f, TryPushCodings.Written f → ¬ DispatchReserve.Callable f :=
  ⟨.inl rfl, DispatchReserve.callable_written⟩

/-! ## From the requests to the field -/

section Field
variable [FreshNames]

/-- **The refusal branch**: after the hoists the arm asks the knot nothing where a declared target is
not a name. -/
theorem refused {k : DecodeKnot C} {B : DecodeSite → Prop} (U : RawTy) (odd : ∀ n, x ≠ .name n)
    (e v : RawExpr) (sc st memo) :
    Below C k B (fun K => (callBodyRec C K).elabStmt1 (.send (some U) x e v true)) sc st memo := by
  refine .transfer (fun K => by rw [StmtConditional.statementFinal_eq]) ?_
  unfold elabStmt1With
  dsimp only
  repeat' first
    | exact .const _ _ _ _
    | exact absurd rfl (odd _)
    | contradiction
    | refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
    | split

/-- **The field `StatementFamilies.sendAllGas` from the requests**, in any decidable well-founded order. -/
theorem always {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))] {m : Call → ElabScope → α}
    (out : WithinV2 C R m) (T : Option RawTy) (x r a : RawExpr)
    (own : ∀ sc i sc', Request C R T x r a sc i sc' →
      WellFoundedRelation.rel (m i sc') (m (.stmt (.send T x r a true)) sc)) :
    Always C m (.send T x r a true) := by
  intro sc st memo
  refine send_route T x r a true sc st memo (fun x' r' a' prep e chosen =>
    low_hoistsV2 out fun i q => own _ _ _ (.operand prep chosen q)) ?_
  intro x' r' a' prep c v ⟨_, _, _, _, _, run⟩ st' memo'
  by_cases known : T = none ∨ ∃ n, x' = .name n
  · refine gas_final T x' c v sc st' memo' ⟨fun d found plain _ _ => ?_, fun b _ _ =>
      Prod.Lex.right _ (own _ _ _ (.write b prep known)), fun _ _ =>
      V2.under_branch rfl rfl rfl (own _ _ _ (.nested prep known))⟩
    change Prod.Lex _ _ ((receiveReader d sc).callRank C false, _) (sc.callRank C false, _)
    rw [show (receiveReader d sc).callRank C false = sc.callRank C false by
      simp [ElabScope.callRank, receiveReader, ElabScope.unframedCount]]
    exact Prod.Lex.right _ (own _ _ _ (.receive prep (out a' sc _ ⟨_, _, _, _, run⟩) found plain))
  · cases T with
    | none => exact absurd (.inl rfl) known
    | some U => exact refused U (fun n eq => known (.inr ⟨n, eq⟩)) c v sc st' memo'

end Field

/-! ## Where the comparisons fail -/

/-- A rise of the first component refutes the descent, whatever the other two do. -/
theorem rise_fails {V₁ V₂ q : Call → ElabScope → Nat} {i j : Call} (rise : V₁ j sc < V₁ i sc') :
    ¬ WellFoundedRelation.rel (pair (pair V₁ V₂) q i sc') (pair (pair V₁ V₂) q j sc) := by
  rw [triple_iff]; omega

section Residual
variable [FreshNames]

/-- The passes keep a send of the literal 0 to the literal 0, at a name and at `#callValue()`. -/
private theorem zero_prepared (C : Contract) (sc : ElabScope) (Γ : ECtx) (T : Option RawTy)
    {x : RawExpr} (hx : x = .name "ok" ∨ x = .call callValueName []) :
    Prepared C sc Γ (.send T x (.num 0) (.num 0) true) (.send T x (.num 0) (.num 0) true) := by
  have width : bytesTy? callValueName = none := by
    unfold bytesTy?
    rw [HoistConditional.prefix_first_ne_export callValueName "bytes" (by decide) (by decide)]; rfl
  have order (e : RawExpr) (plain : e = .num 0 ∨ e = .name "ok" ∨ e = .call callValueName []) :
      e.orderNamed sc.funs = .ok e := by
    obtain ⟨n, fuel⟩ : ∃ n, RawExpr.mapMSlack + e.fuel = n + 1 :=
      ⟨_, (Nat.sub_add_cancel (m := 1) (by unfold RawExpr.mapMSlack; omega)).symm⟩
    unfold RawExpr.orderNamed RawExpr.mapM
    rw [fuel, RawExpr.mapMFuel_succ]
    rcases plain with rfl | rfl | rfl <;>
      simp only [show ModOp.ofName? callValueName = none by decide, ite_self] <;> rfl
  have bytes : bytesPure C Γ (.call callValueName []) = .ok (.call callValueName []) := by
    rw [bytesPure_call C Γ _ _ (by decide)]
    simp (decide := true) only [List.mapM_nil, width, if_false]
    rcases lookupBy callValueName C.funs with _ | d
    · rfl
    · cases h : d.params <;> simp [h, pure, Except.pure, bind, Except.bind]
  refine ⟨.send T x (.num 0) (.num 0) true, .send T x (.num 0) (.num 0) true,
    .send T x (.num 0) (.num 0) true, ?_, ?_, ?_, ?_⟩ <;> rcases hx with rfl | rfl <;>
    simp only [bytesStmt, RawStmt.mapExprsM, order _ (.inl rfl), order _ (.inr (.inl rfl)),
      order _ (.inr (.inr rfl)), (fnPure_other C Γ).1, (fnPure_other C Γ).2.1, fnPure_call_nil,
      (bytesPure_other C Γ).1, (bytesPure_other C Γ).2.1, bytes, (narrowPure_other C sc.unchecked Γ).1,
      (narrowPure_other C sc.unchecked Γ).2.1, narrowPure_call, List.mapM_nil] <;> rfl

/-- **`value` itself fails at the receive request**, at any raised form with a positive reserve: the
send does not pay for the head `receive`. So no order led by this component descends there. The request
is listed, with its guards, at any `R` that relates `0` to itself. -/
theorem landed_receive_rises (pos : 0 < r₀) (refl : R (.num 0) (.num 0)) {d : FunDecl}
    (found : sc.funs.find? (·.1 == "receive") = some ("receive", d))
    (plain : (d.params.isEmpty && d.rets.isEmpty && d.mods.isEmpty) = true) :
    ∃ i, Request C R T (.name "ok") (.num 0) (.num 0) sc i (receiveReader d sc) ∧
      value (raised K r₀ u p) (.stmt (.send T (.name "ok") (.num 0) (.num 0) true)) sc <
        value (raised K r₀ u p) i (receiveReader d sc) ∧
      ∀ V₂ q, ¬ WellFoundedRelation.rel (pair (pair (value (raised K r₀ u p)) V₂) q i (receiveReader d sc))
        (pair (pair (value (raised K r₀ u p)) V₂) q (.stmt (.send T (.name "ok") (.num 0) (.num 0) true)) sc) := by
  refine ⟨_, .receive (zero_prepared C sc [] T (.inl rfl)) refl found plain,
    (fun rise => ⟨rise, fun _ _ => rise_fails rise⟩) ?_⟩
  rw [send_value, value]
  have : r₀ ≤ (raised K r₀ u p (receiveReader d sc)).head "receive" := by
    simp only [raised, DispatchReserve.scheme_call]; omega
  exact Nat.lt_of_le_of_lt (Nat.le_of_eq (by cases T <;> cases p <;> rfl)) (by omega : 0 < _)

/-- **Without the condition on the target the premise `write` of `anyValueSendV2` fails** at `value`,
at any raised form with `#callValue` in `K` and a positive reserve: a declaration does not pay for its
target. Production refuses this target (`refused`). -/
theorem declared_write_rises (pos : 0 < r₀) (mem : K callValueName) (U : RawTy) (b : Bool) (Γ : ECtx) :
    Prepared C sc Γ (.send (some U) (.call callValueName []) (.num 0) (.num 0) true)
      (.send (some U) (.call callValueName []) (.num 0) (.num 0) true) ∧
    value (raised K r₀ u p) (.stmt (.send (some U) (.call callValueName []) (.num 0) (.num 0) true)) sc <
      value (raised K r₀ u p) (.stmt (.assign (.call callValueName []) (.bool b))) sc := by
  refine ⟨zero_prepared C sc Γ _ (.inr rfl), ?_⟩
  rw [send_value]
  have : r₀ ≤ charge K r₀ (u sc) callValueName := by simp only [charge, mem, if_true]; omega
  refine Nat.lt_of_le_of_lt (Nat.le_of_eq (by cases p <;> rfl)) (Nat.lt_of_lt_of_le
    (Nat.lt_of_lt_of_le pos this) (Nat.le_trans ?_ (Nat.le_add_right _ _)))
  exact Nat.le_trans (by cases p <;> exact Nat.le_add_right _ _)
    ((DispatchReserve.weight_le.mp (Nat.le_refl _)).1 (.call callValueName []) (.head _))

end Residual

/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementSend.request_le' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms request_le
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementSend.final_descends_iff' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms final_descends_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementSend.always' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms always
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementSend.landed_receive_rises' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms landed_receive_rises
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementSend.declared_write_rises' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms declared_write_rises

end Solidity.ElabKnotLaws.RankClosed.RaisedStatementSend

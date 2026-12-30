import Solidity.Correctness.Elab.KnotStable.RankClosed.DispatchReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementMemoryInitGeneralOrder
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementSliceBaseGeneralOrder
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementStorageInitGeneralOrder

/-!
# Initialized storage, memory and slice-base declarations at the raised rank

The comparisons for the fields `declStorageInit`, `declMemoryInit` (at types other than `#sliceBase`)
and `sliceBase` of `StatementCasesV2.StatementFamilies`, from named inputs, at the rank whose leading
and payment components are `DispatchReserve.value` at `raised K 1 LeadingCount.lead .leading` and at
`raised K 3 (fun _ => sliced hoistWeights.call) .payment` (`raised_fields`). `K` is any set of names
without those of `TryPushCodings.Written`; `DispatchReserve.Callable` is one and contains `#callValue`.

| field | requests | no component rises | field, for any two components |
|---|---|---|---|
| `declStorageInit`, at one statement | `StorageRequest` | `storage_le` | `declStorageInit` |
| `declMemoryInit`, at one statement | `MemoryRequest` | `memory_le`, from `initializer_le` | `declMemoryInit` |
| `sliceBase` | `SliceBaseRequest` | `sliceBase_le`, from `initializer_le` | `sliceBase` |

The requests are those for which the landed theorems `declStorageInit`, `declMemoryInit` and
`sliceBase` in an arbitrary order ask a comparison; that a run makes each of them is not claimed. The
comparisons hold for any scheme that meets `Admits` and any component that meets `Reads`.
`DispatchReserve.roots` enters them only through `Reads`, proved in the section on `roots` (`reads`):
for a component with other roots, only that structure has to be proved again.

The named inputs are:
* **the entry inequality** `head f ≤ call f` of each component, at the names `f` outside `K` whose
  result is requested (`Entry`); it also covers the dispatch chains (`Pays`);
* **the hoisted values**: `WithinV2` for the rank, and that both charges of an expression bound those
  of the values that hoisting it returns;
* **the last component**, which has to drop where both others tie (`Covered`). None is given here.

No entry inequality is proved here, nor whether it can hold at every statement. The first two fields
are therefore stated one statement at a time; `sliceBase` asks for it at every slice base.
**`Solidity.Goals.elabKernelTotal` is not proved here** and stays open.
-/
namespace Solidity.ElabKnotLaws.RankClosed.RaisedStatementInit
open Semantics ElabV2 ElabV3 ElabAgree DispatchReserve
open ElabAgree.StmtDecreases (Prepared Left)
open ElabAgree.HoistCallTailDecreases (Requests Callee Output Generated)
open LoopCodings (most peak peak_le most_le)
open LoopPayment (hoistWeights)
open SlicePayment (sliced)
open StatementCasesV2 (Always)
open StatementLexLift (pair rel_iff stays_nat_iff)
open StatementMemoryInitGeneralOrder (MemoryCallBounds retainsCall hoistsWhole)
open StatementSliceBaseGeneralOrder (InitializerComparisons initializerHoist)
open StatementStorageInitGeneralOrder (ResultCall)
open AnyHoistV2 (WithinV2)
open CallArm (Operand Capture)

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {S : ElabScope → Scheme}
  {K : String → Prop} {sc : ElabScope} {v : Call → ElabScope → Nat}

/-! ## The requests and the named inputs -/

/-- The requests that `InitializerBounds` and `MemoryCallBounds` list for the prepared initializer `r`
of a memory declaration. -/
inductive InitializerRequest [FreshNames] (C : Contract) (R : RawExpr → RawExpr → Prop)
    (sc : ElabScope) (r : RawExpr) : Call → Prop
  | hoist {a i} : initializerHoist sc r = some a → Requests C R a i → InitializerRequest C R sc r i
  | argument {f args a i} : r = .call f args → retainsCall sc f = true → a ∈ args →
      Requests C R a i → InitializerRequest C R sc r i
  | lateCopy {f args} (T y z) : r = .call f args → retainsCall sc f = true →
      C.evalOrder.binaryLeftToRight = true → (f = "constructor" ∨ sc.funs.any (·.1 == f) = true) →
      InitializerRequest C R sc r (.stmt (.declMemory T y (some (.name z))))
  | called {f as i} : Left R r (.call f as) → (∀ P, MemoryCallBounds C sc f as P → P i) →
      InitializerRequest C R sc r i

/-- The requests of `T memory x = e;`, at the statement's own reader. -/
def MemoryRequest [FreshNames] (C : Contract) (R : RawExpr → RawExpr → Prop) (T : RawTy)
    (x : String) (e : RawExpr) (sc : ElabScope) (i : Call) : Prop :=
  ∃ Γ r, Prepared C sc Γ (.declMemory T x (some e)) (.declMemory T x (some r)) ∧
    InitializerRequest C R sc r i

/-- The requests of a slice base: its first hoist, then those of the memory declaration at the
resolved type. -/
inductive SliceBaseRequest [FreshNames] (C : Contract) (R : RawExpr → RawExpr → Prop) (x : String)
    (e : RawExpr) (sc : ElabScope) : Call → Prop
  | base {i} : Requests C R e i → SliceBaseRequest C R x e sc i
  | declared {Γ : ECtx} {b E r i} (path : MPath C Γ.toNCtx.ctx (.ref (.array E))) : R e b →
      synth C Γ.toNCtx b = .ok (.mpath (.ref (.array E)) path) →
      Prepared C sc Γ (.declMemory (.array (rawTyW (exprShape C Γ b) E "[]")) x (some b))
        (.declMemory (.array (rawTyW (exprShape C Γ b) E "[]")) x (some r)) →
      InitializerRequest C R sc r i → SliceBaseRequest C R x e sc i

/-- The requests of `T storage x = e;` after the preprocessing. -/
inductive StorageRequest [FreshNames] (C : Contract) (R : RawExpr → RawExpr → Prop) (T : RawTy)
    (x : String) (e : RawExpr) (sc : ElabScope) : Call → Prop
  | whole {Γ e' i} : Prepared C sc Γ (.declStorage T x (some e)) (.declStorage T x (some e')) →
      (∀ f args, e' = .call f args → sc.funs.any (·.1 == f) = false) → Requests C R e' i →
      StorageRequest C R T x e sc i
  | argument {Γ f args a i} :
      Prepared C sc Γ (.declStorage T x (some e)) (.declStorage T x (some (.call f args))) →
      sc.funs.any (·.1 == f) = true → a ∈ args → Requests C R a i → StorageRequest C R T x e sc i
  | lateCopy {Γ f args} (U y z) :
      Prepared C sc Γ (.declStorage T x (some e)) (.declStorage T x (some (.call f args))) →
      sc.funs.any (·.1 == f) = true → C.evalOrder.binaryLeftToRight = true →
      StorageRequest C R T x e sc (.stmt (.declMemory U y (some (.name z))))
  | result {Γ e' f args Γ' ref widths} :
      Prepared C sc Γ (.declStorage T x (some e)) (.declStorage T x (some e')) →
      ResultCall R sc e' f args → elabTyW C T = .ok (.ref ref, widths) →
      shapeCheck C Γ' widths (.call f args) = .ok () →
      StorageRequest C R T x e sc (.callRet f args none 256 false false false false)

/-- **The entry inequality** at the names outside `K` whose result is among the requests `P`. -/
def Entry (K : String → Prop) (S : Scheme) (P : Call → Prop) : Prop :=
  ∀ f as, P (.callRet f as none 256 false false false false) → ¬ K f → S.head f ≤ S.w.call f

/-- What the comparisons use of a scheme: every name pays, the names in `K` enter, and neither the
passes nor the hoisted values raise a charge. -/
structure Admits [FreshNames] (C : Contract) (R : RawExpr → RawExpr → Prop) (K : String → Prop)
    (S : Scheme) (sc : ElabScope) : Prop where
  pays : ∀ f, Pays S sc f
  enter : ∀ f, K f → S.head f ≤ S.w.call f
  passes : ∀ Γ s s', Prepared C sc Γ s s' →
    peak (exprPotential S.w) s' ≤ peak (exprPotential S.w) s
  keep : ∀ e a, R e a → exprPotential S.w a ≤ exprPotential S.w e

/-- **What the comparisons read off a component `v`**. They use `DispatchReserve.roots` only through
this structure, proved by `reads`; a component with other roots needs only its own proof. -/
structure Reads [FreshNames] (C : Contract) (R : RawExpr → RawExpr → Prop)
    (v : Call → ElabScope → Nat) (S : Scheme) (sc : ElabScope) : Prop where
  request : ∀ e i, Requests C R e i → v i sc ≤ exprPotential S.w e
  result : ∀ f as, v (.callRet f as none 256 false false false false) sc ≤
    S.head f + exprPotentials S.w as
  storage : ∀ T x e, exprPotential S.w e ≤ v (.stmt (.declStorage T x (some e))) sc
  memory : ∀ T x e, exprPotential S.w e ≤ v (.stmt (.declMemory T x (some e))) sc
  capture : ∀ args s, Capture (Operand args) s → v (.stmt s) sc ≤ exprPotentials S.w args
  destination : ∀ T y n, v (.stmt (.declMemory T y none)) sc ≤ n
  chain : ∀ n tag dst as fail cands, exprPotential S.w tag ≤ n → DispatchNames as →
    (∀ g, Head sc g → S.w.call g ≤ n) → (∀ c ∈ cands, sc.funs.any (·.1 == c.1) = true) →
    (fail = .revert ∨ fail = CallArm.panicRevert) →
    v (.stmt (CallArm.memoryChain tag dst as fail cands)) sc ≤ n

/-! ## The uses of `roots` -/

/-- A statement whose blocks make no call statement costs its expressions and its loops. -/
theorem unrooted_value {s : RawStmt} (none : s.flatMapDeep roots = []) :
    value S (.stmt s) sc =
      peak (exprPotential (S sc).w) s + (S sc).unit * ElabLoopMeasure.stmtCount s := by
  rw [value, Scheme.weight, none, most, Nat.max_zero]

/-- **An initialized declaration costs its initializer.** -/
theorem declaration_value (T : RawTy) (x : String) (e : RawExpr) :
    value S (.stmt (.declMemory T x (some e))) sc = exprPotential (S sc).w e ∧
      value S (.stmt (.declStorage T x (some e))) sc = exprPotential (S sc).w e := by
  constructor <;> rw [unrooted_value (by rw [RawStmt.flatMapDeep_eq]; rfl)] <;>
    simp [peak, RawStmt.exprs, most, ElabLoopMeasure.stmtCount]

/-- The statements that structural hoisting writes make no call statement. -/
theorem generated_roots {e : RawExpr} {s : RawStmt} (h : Generated R e s) :
    s.flatMapDeep roots = [] := by
  cases h with
  | power T r i _ _ hs =>
    simp only [HoistCallTailDecreases.powerBlock, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> simp [RawStmt.flatMapDeep_eq, RawStmt.blocks, roots]
  | shortCircuit x _ _ hs | ternary T x _ hs =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> simp [RawStmt.flatMapDeep_eq, RawStmt.blocks, roots]
  | assign | opAssign => rw [RawStmt.flatMapDeep_eq]; rfl

/-- No statement that hoisting requests by `Requests` makes a call statement. -/
theorem requests_roots {e : RawExpr} {i : Call} (h : Requests C R e i) :
    ∀ s, i = .stmt s → s.flatMapDeep roots = [] := by
  induction h with
  | call | named => intro _ h; cases h
  | operand _ _ ih => exact ih
  | generated g => intro s h; cases h; exact generated_roots g

/-- Hoisting requests no result by `Requests`. -/
theorem requests_callRet {e : RawExpr} (f as res w t c n b) :
    ¬ Requests C R e (.callRet f as res w t c n b) := fun h => by
  generalize eq : Call.callRet f as res w t c n b = i at h
  induction h with
  | operand _ _ ih => exact ih eq
  | _ => cases eq

/-- **`value` has these readings** at a light scheme whose expressions pay for what hoisting them
requests. -/
theorem reads [FreshNames] (L : Light (S sc))
    (request : ∀ e i, Requests C R e i → value S i sc ≤ exprPotential (S sc).w e) :
    Reads C R (value S) (S sc) sc where
  request := request
  result _ _ := Nat.le_refl _
  storage T x e := Nat.le_of_eq (declaration_value T x e).2.symm
  memory T x e := Nat.le_of_eq (declaration_value T x e).1.symm
  capture _ _ h := capture_le L h
  destination T y n := by
    rw [unrooted_value (by rw [RawStmt.flatMapDeep_eq]; rfl)]
    simp [peak, RawStmt.exprs, most, ElabLoopMeasure.stmtCount]
  chain _ _ _ _ _ _ tag names call scope fail := memoryChain_le L tag names call scope fail

/-! ## The comparisons -/
section Comparisons
variable [FreshNames] (A : Admits C R K (S sc) sc)
include A

private theorem enters {f : String} (entry : ¬ K f → (S sc).head f ≤ (S sc).w.call f) :
    (S sc).head f ≤ (S sc).w.call f :=
  open Classical in if h : K f then A.enter f h else entry h

private theorem prepared_args {args as : List RawExpr}
    (h : HoistCallTailDecreases.Prepared R args as) :
    exprPotentials (S sc).w as ≤ exprPotentials (S sc).w args :=
  potentials_le _ _ _ fun b hb => by
    rcases h b hb with hb | ⟨a, ha, ⟨z, rfl⟩ | out⟩
    · exact argument_le _ hb
    · rw [exprPotential, (A.pays "").light.atom]; exact Nat.zero_le _
    · exact Nat.le_trans (A.keep a b out) (argument_le _ ha)

/-- The call that preparation leaves costs no more than the initializer. -/
theorem left_le {r : RawExpr} {f : String} {as : List RawExpr} (h : Left R r (.call f as)) :
    (S sc).w.call f + exprPotentials (S sc).w as ≤ exprPotential (S sc).w r := by
  rcases h with ⟨_, out⟩ | absurd | ⟨g, args, as', rfl, same, prep, _⟩
  · exact A.keep r _ out
  · cases absurd
  · cases same
    have := prepared_args A prep
    simp only [exprPotential]; omega

/-- **Every request of a prepared memory initializer costs no more than the initializer**, given the
entry inequality at names outside `K`. -/
theorem initializer_le (V : Reads C R v (S sc) sc) {r : RawExpr}
    (entry : Entry K (S sc) (InitializerRequest C R sc r)) {i : Call}
    (h : InitializerRequest C R sc r i) : v i sc ≤ exprPotential (S sc).w r := by
  have L := (A.pays "").light
  cases h with
  | @hoist a _ reach q =>
    refine Nat.le_trans (V.request _ _ q) ?_
    unfold initializerHoist at reach
    repeat' split at reach
    all_goals cases reach
    all_goals first | exact Nat.le_refl _ | (simp only [exprPotential]; omega)
  | argument eq _ ha q =>
    subst eq
    exact Nat.le_trans (V.request _ _ q)
      (Nat.le_trans (argument_le _ ha) (Nat.le_add_left _ _))
  | lateCopy T y z =>
    exact Nat.le_trans (V.capture [] _ ⟨.name z, T, y, .inr ⟨z, rfl⟩, .inr (.inl rfl)⟩)
      (Nat.zero_le _)
  | @called f as _ left asked =>
    have low := left_le A left
    have enter := enters A (entry f as (.called left fun _ b => b.result none 256 rfl rfl))
    have operand {c rest e} (callee : Callee sc f as c rest)
        (he : e = c ∨ e ∈ rest ∨ ∃ z, e = .name z) : Operand as e := by
      rcases callee with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;>
        rcases he with rfl | he | he <;> simp_all [Operand]
    refine asked (fun i => v i sc ≤ exprPotential (S sc).w r) ⟨?_, ?_, ?_⟩
    · rintro _ _ rfl rfl
      exact Nat.le_trans (V.result f as) (by omega)
    · intro c rest callee T y e s he hs
      have captured (h : Capture (Operand as) s) := Nat.le_trans (V.capture as s h)
        (Nat.le_trans (Nat.le_add_left _ _) low)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl
      · exact captured ⟨e, T, y, operand callee he, .inl rfl⟩
      · exact captured ⟨e, T, y, operand callee he, .inr (.inl rfl)⟩
      · exact captured ⟨e, T, y, operand callee he, .inr (.inr rfl)⟩
      · exact V.destination T y _
    · intro c rest callee tag dst fail ys cands ht _ _ scope hf
      refine V.chain _ tag dst _ fail cands ?_ (fun e he => ?_) (fun g hg => ?_) scope
        (by simpa using hf)
      · have : exprPotential (S sc).w tag ≤ exprPotentials (S sc).w as := by
          rcases operand callee ht with ht | ⟨z, rfl⟩
          · exact argument_le _ ht
          · rw [exprPotential, L.atom]; exact Nat.zero_le _
        omega
      · obtain ⟨y, _, rfl⟩ := List.mem_map.mp he
        exact ⟨y, rfl⟩
      · have := (A.pays f).call g hg
        omega

private theorem prepared_init {d : RawTy → String → Option RawExpr → RawStmt}
    (init : d = .declMemory ∨ d = .declStorage) {Γ : ECtx} {T : RawTy} {x : String}
    {e r : RawExpr} (prep : Prepared C sc Γ (d T x (some e)) (d T x (some r))) :
    exprPotential (S sc).w r ≤ exprPotential (S sc).w e := by
  rcases init with rfl | rfl <;>
    simpa [peak, RawStmt.exprs, most] using A.passes Γ _ _ prep

/-- **`T memory x = e;`**: no request costs more than the statement. -/
theorem memory_le (V : Reads C R v (S sc) sc) {T : RawTy} {x : String} {e : RawExpr}
    (entry : Entry K (S sc) (MemoryRequest C R T x e sc)) {i : Call} (h : MemoryRequest C R T x e sc i) :
    v i sc ≤ v (.stmt (.declMemory T x (some e))) sc := by
  obtain ⟨Γ, r, prep, q⟩ := h
  exact Nat.le_trans (initializer_le A V (fun f as q => entry f as ⟨Γ, r, prep, q⟩) q)
    (Nat.le_trans (prepared_init A (.inl rfl) prep) (V.memory T x e))

/-- **The slice base**: neither the first hoist nor the declaration at the resolved type requests
more than the statement. -/
theorem sliceBase_le (V : Reads C R v (S sc) sc) {x : String} {e : RawExpr}
    (entry : Entry K (S sc) (SliceBaseRequest C R x e sc)) {i : Call} (h : SliceBaseRequest C R x e sc i) :
    v i sc ≤ v (.stmt (.declMemory (.named "#sliceBase") x (some e))) sc := by
  refine Nat.le_trans ?_ (V.memory _ x e)
  cases h with
  | base q => exact V.request _ _ q
  | @declared Γ b E r _ path out typed prep q =>
    exact Nat.le_trans (initializer_le A V (fun f as q => entry f as (.declared path out typed prep q)) q)
      (Nat.le_trans (prepared_init A (.inl rfl) prep) (A.keep e b out))

/-- **`T storage x = e;`**: no request costs more than the statement. -/
theorem storage_le (V : Reads C R v (S sc) sc) {T : RawTy} {x : String} {e : RawExpr}
    (entry : Entry K (S sc) (StorageRequest C R T x e sc)) {i : Call} (h : StorageRequest C R T x e sc i) :
    v i sc ≤ v (.stmt (.declStorage T x (some e))) sc := by
  refine Nat.le_trans ?_ (V.storage T x e)
  cases h with
  | whole prep _ q => exact Nat.le_trans (V.request _ _ q) (prepared_init A (.inr rfl) prep)
  | argument prep _ ha q =>
    exact Nat.le_trans (V.request _ _ q) (Nat.le_trans
      (Nat.le_trans (argument_le _ ha) (Nat.le_add_left _ _)) (prepared_init A (.inr rfl) prep))
  | lateCopy U y z =>
    exact Nat.le_trans (V.capture [] _ ⟨.name z, U, y, .inr ⟨z, rfl⟩, .inr (.inl rfl)⟩)
      (Nat.zero_le _)
  | @result Γ e' f args Γ' ref widths prep call typed shape =>
    have := enters A (entry f args (.result prep call typed shape))
    have low : (S sc).w.call f + exprPotentials (S sc).w args ≤ exprPotential (S sc).w e' := by
      cases call with
      | ordinary _ out => exact A.keep _ _ out
      | retained _ _ prepared _ =>
        have := prepared_args A prepared
        simp only [exprPotential]; omega
    have := prepared_init A (.inr rfl) prep
    exact Nat.le_trans (V.result f args) (by omega)

end Comparisons

/-- **The premises hold at the raised form** of either part, for any `K` without a name that the
passes write and any `u` that the reserve bounds and that is free on those names, where `R` keeps the
charge. -/
theorem raised_premises [FreshNames] {r : Nat} {u : ElabScope → String → Nat} {p : Part}
    (out : ∀ f, TryPushCodings.Written f → ¬ K f)
    (free : ∀ f, TryPushCodings.Written f → u sc f = 0) (low : ∀ g, u sc g ≤ r)
    (keep : ∀ e a, R e a →
      exprPotential (raised K r u p sc).w a ≤ exprPotential (raised K r u p sc).w e) :
    Admits C R K (raised K r u p sc) sc ∧
      Reads C R (value (raised K r u p)) (raised K r u p sc) sc := by
  have none f (h : TryPushCodings.Written f) : charge K r (u sc) f = 0 :=
    (if_neg (out f h)).trans (free f h)
  refine ⟨⟨raised_pays low, fun f h => (raised_enter f).2.mpr (.inl h), fun _ _ _ prep => ?_, keep⟩,
    reads (scheme_light ..) fun e i h => ?_⟩
  · cases p with
    | payment => exact PassPaymentCharges.prepared_peak ⟨fun f h _ => none f h⟩ prep
    | leading => exact PassCodings.prepared_peak (TryPushCodings.count_conditions none) prep
  · cases i with
    | callRet => exact absurd h (requests_callRet _ _ _ _ _ _ _ _)
    | hoist | stmt =>
      try rw [unrooted_value (requests_roots h _ rfl)]
      cases p with
      | payment =>
        have low := stays_nat_iff.mp (LoopPaymentCharges.requests_stays (sc := sc) (sc' := sc)
          (none _ (.fixed (by decide))) keep h)
        first
          | exact low
          | simpa [raised, scheme, SlicePayment.paymentAt, SlicePayment.stmtCost] using low
      | leading =>
        have low := TryPushCodings.requests_le (TryPushCodings.count_conditions none) keep h
        first | exact low | simpa [raised, scheme, TryPushCodings.asked] using low

/-! ## The fields of `StatementFamilies` -/
section Fields
variable [FreshNames] {vL vP q : Call → ElabScope → Nat} {SL SP : ElabScope → Scheme}
  {KL KP : String → Prop}

/-- **What a statement `s` with the requests `P` still needs** in every scope: the entry inequality of
both components, and that the last component drops where both tie. -/
def Covered (KL KP : String → Prop) (SL SP : ElabScope → Scheme) (vL vP q : Call → ElabScope → Nat)
    (P : ElabScope → Call → Prop) (s : RawStmt) : Prop :=
  ∀ sc, Entry KL (SL sc) (P sc) ∧ Entry KP (SP sc) (P sc) ∧ ∀ i, P sc i →
    vL i sc = vL (.stmt s) sc → vP i sc = vP (.stmt s) sc → q i sc < q (.stmt s) sc

omit [FreshNames] in
/-- Two components that do not rise and a last one that drops where both tie. -/
private theorem descends {P : ElabScope → Call → Prop} {s : RawStmt}
    (covered : Covered KL KP SL SP vL vP q P s) {i : Call} (h : P sc i)
    (first : Entry KL (SL sc) (P sc) → vL i sc ≤ vL (.stmt s) sc)
    (second : Entry KP (SP sc) (P sc) → vP i sc ≤ vP (.stmt s) sc) :
    WellFoundedRelation.rel (pair (pair vL vP) q i sc) (pair (pair vL vP) q (.stmt s) sc) := by
  obtain ⟨entryL, entryP, last⟩ := covered sc
  refine rel_iff.mpr ?_
  rcases Nat.lt_or_eq_of_le (first entryL) with first | first
  · exact .first (rel_iff.mpr (.first first))
  rcases Nat.lt_or_eq_of_le (second entryP) with second | second
  · exact .first (rel_iff.mpr (.inr ⟨first, second⟩))
  · exact .inr ⟨Prod.ext first second, last i h first second⟩

private theorem initializer_comparisons {α : Type} [WellFoundedRelation α]
    {p : Call → ElabScope → α} {s : RawStmt} {r : RawExpr}
    (h : ∀ i, InitializerRequest C R sc r i → WellFoundedRelation.rel (p i sc) (p (.stmt s) sc)) :
    InitializerComparisons C R p s sc r where
  hoist _ reach i q := h i (.hoist reach q)
  argument _ _ eq known _ ha i q := h i (.argument eq known ha q)
  lateCopy _ _ eq known order declared T y z := h _ (.lateCopy T y z eq known order declared)
  result f args left :=
    { result := fun _ _ reached => h _ (.called left fun _ b => by
        rcases reached with same | ⟨_, same⟩ <;> cases same
        exact b.result none 256 rfl rfl)
      capture := fun _ _ callee _ _ _ _ he hs _ =>
        h _ (.called left fun _ b => b.capture _ _ callee _ _ _ _ he hs)
      tree := fun _ _ callee _ _ _ _ _ ht len count scope fail _ =>
        h _ (.called left fun _ b => b.tree _ _ callee _ _ _ _ _ ht len count scope fail) }

variable (L : ∀ sc, Admits C R KL (SL sc) sc ∧ Reads C R vL (SL sc) sc)
  (P : ∀ sc, Admits C R KP (SP sc) sc ∧ Reads C R vP (SP sc) sc)
  (out : WithinV2 C R (pair (pair vL vP) q))
include L P out

/-- **The field `declStorageInit` at one statement**, for any two components with these premises. -/
theorem declStorageInit (T : RawTy) (x : String) (e : RawExpr) (covered : Covered KL KP SL SP vL vP q
      (StorageRequest C R T x e) (.declStorage T x (some e))) :
    Always C (pair (pair vL vP) q) (.declStorage T x (some e)) := fun sc st memo => by
  have low i (h : StorageRequest C R T x e sc i) := descends covered h
    (fun entry => storage_le (L sc).1 (L sc).2 entry h)
    (fun entry => storage_le (P sc).1 (P sc).2 entry h)
  exact StatementStorageInitGeneralOrder.declStorageInit out T x e sc st memo
    (fun _ prep no i q => low i (.whole prep no q))
    (fun _ _ prep known _ ha i q => low i (.argument prep known ha q))
    (fun _ _ prep known order U y z => low _ (.lateCopy U y z prep known order))
    (fun _ prep _ _ call _ _ _ typed shape => low _ (.result prep call typed shape))

/-- **The field `declMemoryInit` at one statement**, of any type but `#sliceBase`. -/
theorem declMemoryInit (T : RawTy) (x : String) (e : RawExpr) (guard : T ≠ .named "#sliceBase")
    (covered : Covered KL KP SL SP vL vP q (MemoryRequest C R T x e) (.declMemory T x (some e))) :
    Always C (pair (pair vL vP) q) (.declMemory T x (some e)) := fun sc st memo => by
  have low Γ r prep i (q : InitializerRequest C R sc r i) :=
    have h : MemoryRequest C R T x e sc i := ⟨Γ, r, prep, q⟩
    descends covered h (fun entry => memory_le (L sc).1 (L sc).2 entry h)
      (fun entry => memory_le (P sc).1 (P sc).2 entry h)
  refine StatementMemoryInitGeneralOrder.declMemoryInit out T x e guard sc st memo
    (fun Γ r prep => ⟨fun _ _ eq i q => low Γ r prep i (.hoist (by rw [eq]; rfl) q),
      fun whole i q => low Γ r prep i (.hoist (a := r) ?_ q),
      fun _ _ eq known _ ha i q => low Γ r prep i (.argument eq known ha q),
      fun _ _ eq known order declared T y z =>
        low Γ r prep _ (.lateCopy T y z eq known order declared)⟩)
    (fun Γ r prep f as left =>
      { result := fun _ _ empty wide =>
          low Γ r prep _ (.called left fun _ b => b.result _ _ empty wide)
        capture := fun _ _ callee _ _ _ _ he hs =>
          low Γ r prep _ (.called left fun _ b => b.capture _ _ callee _ _ _ _ he hs)
        tree := fun _ _ callee _ _ _ _ _ ht len count scope fail => low Γ r prep _
          (.called left fun _ b => b.tree _ _ callee _ _ _ _ _ ht len count scope fail) })
  cases r <;> first | rfl | exact whole.elim | exact if_neg (Bool.eq_false_iff.mp whole)

/-- **The field `sliceBase`**, for any two components with these premises. -/
theorem sliceBase (covered : ∀ x e, Covered KL KP SL SP vL vP q (SliceBaseRequest C R x e)
      (.declMemory (.named "#sliceBase") x (some e))) :
    ∀ x e, Always C (pair (pair vL vP) q) (.declMemory (.named "#sliceBase") x (some e)) := by
  have low x e sc i (h : SliceBaseRequest C R x e sc i) := descends (covered x e) h
    (fun entry => sliceBase_le (L sc).1 (L sc).2 entry h)
    (fun entry => sliceBase_le (P sc).1 (P sc).2 entry h)
  exact StatementSliceBaseGeneralOrder.sliceBase out
    ⟨fun x e sc i q => low x e sc i (.base q), fun x e sc Γ b related E path typed r prep =>
      initializer_comparisons fun i h => low x e sc i (.declared path related typed prep h)⟩

end Fields

/-! ## At the raised count and payment -/

/-- The leading component: `LeadingCount.lead`, raised to one. -/
noncomputable abbrev leadingAt (K : String → Prop) : ElabScope → Scheme :=
  raised K 1 LeadingCount.lead .leading
/-- The payment component: `sliced hoistWeights.call`, raised to three. -/
noncomputable abbrev paymentAt (K : String → Prop) : ElabScope → Scheme :=
  raised K 3 (fun _ => sliced hoistWeights.call) .payment
/-- The raised rank before a last component `q`. -/
noncomputable abbrev rank (K : String → Prop) (q : Call → ElabScope → Nat) :=
  pair (pair (value (leadingAt K)) (value (paymentAt K))) q

/-- **The three fields at `rank K q`**, the first two at one statement each. -/
theorem raised_fields [FreshNames] (outside : ∀ f, TryPushCodings.Written f → ¬ K f)
    {q : Call → ElabScope → Nat} (within : WithinV2 C R (rank K q))
    (count : ∀ sc e a, R e a →
      exprPotential (leadingAt K sc).w a ≤ exprPotential (leadingAt K sc).w e)
    (pay : ∀ sc e a, R e a →
      exprPotential (paymentAt K sc).w a ≤ exprPotential (paymentAt K sc).w e) :
    let covered := Covered K K (leadingAt K) (paymentAt K) (value (leadingAt K))
      (value (paymentAt K)) q
    (∀ T x e, covered (StorageRequest C R T x e) (.declStorage T x (some e)) →
      Always C (rank K q) (.declStorage T x (some e))) ∧
    (∀ T x e, T ≠ .named "#sliceBase" →
      covered (MemoryRequest C R T x e) (.declMemory T x (some e)) →
      Always C (rank K q) (.declMemory T x (some e))) ∧
    ((∀ x e, covered (SliceBaseRequest C R x e) (.declMemory (.named "#sliceBase") x (some e))) →
      ∀ x e, Always C (rank K q) (.declMemory (.named "#sliceBase") x (some e))) :=
  have paid f (h : TryPushCodings.Written f) : sliced hoistWeights.call f = 0 := by
    by_cases lit : f = bytesLitName
    · subst lit; decide
    · exact PassPaymentCharges.sliced_free.free f h lit
  have L sc := raised_premises (C := C) outside
    (fun f h => LeadingCount.lead_other (PassCodings.coding_unwritten h))
    (fun f => (charges_low f).1) (count sc)
  have P sc := raised_premises (C := C) (sc := sc) outside paid
    (fun f => (charges_low (sc := sc) f).2) (pay sc)
  ⟨declStorageInit L P within, declMemoryInit L P within, sliceBase L P within⟩

/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementInit.raised_fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms raised_fields

end Solidity.ElabKnotLaws.RankClosed.RaisedStatementInit

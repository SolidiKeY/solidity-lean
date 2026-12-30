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

The requests are those for which `StatementStorageInitGeneralOrder.declStorageInit`,
`StatementMemoryInitGeneralOrder.declMemoryInit` and `StatementSliceBaseGeneralOrder.sliceBase` ask
a comparison; that a run makes each of them is not claimed. The comparisons hold for any scheme that
meets `Admits` and any component that meets `Reads`. `raised_admits` and `raised_reads` give both for
`raised K r u p`, where `r` bounds `u`, `u` is free on the names of `TryPushCodings.Written` and the
values that hoisting returns charge no more than their source.
`DispatchReserve.roots` enters the comparisons only through `Reads`, proved in the section on `roots`
(`reads`): for a component with other roots, only that structure has to be proved again.

## Named inputs

* **The entry inequality** `head f ≤ call f` of each component, at the names `f` outside `K` of the
  calls that preparation leaves: `StorageEntry`, `MemoryEntry`, `SliceBaseEntry`. It also covers the
  dispatch chains, since each candidate costs at most the head of `f` (`Pays`).
* **The hoisted values**: `WithinV2` for the rank, and that both charges of an expression bound those
  of the values that hoisting it returns.
* **The last component** drops where both others tie. No last component is given here.

## Where the entry inequality fails

* **The first two fields do not follow for all statements.** The entry input of the count fails for
  `T memory x = keccak256();` (`memory_entry_fails`), and for `T storage x = keccak256();` where the
  scope declares the name and the shape is accepted (`storage_entry_fails`). So these two are stated
  one statement at a time. For `sliceBase`, no failure of its input and no proof of it is given.
* For that memory declaration the result request does not descend (`result_rises`). Nor does a chain
  with a declared candidate in `K`, where the contract has a function and the scope does not declare
  `keccak256` (`tree_rises`). The general theorem asks about both, so its premises fail there. Neither
  is a request of an exhibited run, so the field itself is not refuted.
* If the initializer is the call itself, its result request is covered exactly if the entry inequality
  holds (`result_iff`).
* Outside `K` the two entry inequalities at the raised rank never hold together (`enter_both_iff`). So
  to assume both at a call is to assume that its name is in `K`.

**`Solidity.Goals.elabKernelTotal` is not proved here** and stays open.
-/
namespace Solidity.ElabKnotLaws.RankClosed.RaisedStatementInit
open Semantics ElabV2 ElabV3 ElabAgree
open ElabAgree.StmtDecreases (Prepared Left settled)
open ElabAgree.HoistCallTailDecreases (Requests Callee Output Generated)
open LoopCodings (most peak peak_le most_le)
open LoopPayment (hoistWeights)
open SlicePayment (sliced)
open DispatchReserve
open StatementCasesV2 (Always)
open StatementLexLift (pair rel_iff stays_nat_iff)
open StatementMemoryInitGeneralOrder (InitializerBounds MemoryCallBounds retainsCall hoistsWhole)
open StatementSliceBaseGeneralOrder (SliceBaseComparisons InitializerComparisons initializerHoist)
open StatementStorageInitGeneralOrder (ResultCall)
open AnyHoistV2 (WithinV2)
open CallArm (Operand Capture)

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {S : ElabScope → Scheme}
  {K : String → Prop} {sc : ElabScope} {v : Call → ElabScope → Nat}

/-! ## The requests -/

/-- The requests that `InitializerBounds` and `MemoryCallBounds` list for the prepared initializer `r`
of a memory declaration. -/
inductive InitializerRequest [FreshNames] (C : Contract) (R : RawExpr → RawExpr → Prop)
    (sc : ElabScope) (r : RawExpr) : Call → Prop
  | size {U n i} : r = .newArr U n → Requests C R n i → InitializerRequest C R sc r i
  | whole {i} : hoistsWhole sc r → Requests C R r i → InitializerRequest C R sc r i
  | argument {f args a i} : r = .call f args → retainsCall sc f = true → a ∈ args →
      Requests C R a i → InitializerRequest C R sc r i
  | lateCopy {f args} (T y z) : r = .call f args → retainsCall sc f = true →
      C.evalOrder.binaryLeftToRight = true → (f = "constructor" ∨ sc.funs.any (·.1 == f) = true) →
      InitializerRequest C R sc r (.stmt (.declMemory T y (some (.name z))))
  | result {f as} : Left R r (.call f as) →
      InitializerRequest C R sc r (.callRet f as none 256 false false false false)
  | capture {f as h rest T y e s} : Left R r (.call f as) → Callee sc f as h rest →
      (e = h ∨ e ∈ rest ∨ ∃ z, e = .name z) →
      s ∈ [.decl T y (some e), .declMemory T y (some e), .declStorage T y (some e),
        .declMemory T y none] → InitializerRequest C R sc r (.stmt s)
  | tree {f as h rest tag dst fail} {ys : List String} {cands} : Left R r (.call f as) →
      Callee sc f as h rest → (tag = h ∨ tag ∈ rest ∨ ∃ t, tag = .name t) →
      ys.length = rest.length → cands.length ≤ C.funs.length →
      (∀ c ∈ cands, sc.funs.any (·.1 == c.1) = true) → fail ∈ [.revert, CallArm.panicRevert] →
      InitializerRequest C R sc r (.stmt (CallArm.memoryChain tag dst (ys.map .name) fail cands))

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

/-! ## The named inputs: entries at names outside `K` -/

/-- **The entry inequality for the call that `r` leaves**, at names outside `K`. -/
def InitializerEntry (K : String → Prop) (R : RawExpr → RawExpr → Prop) (S : Scheme)
    (r : RawExpr) : Prop :=
  ∀ f as, Left R r (.call f as) → ¬ K f → S.head f ≤ S.w.call f

/-- The entry inequality at the calls that `T memory x = e;` leaves. -/
def MemoryEntry [FreshNames] (C : Contract) (R : RawExpr → RawExpr → Prop) (K : String → Prop)
    (S : Scheme) (T : RawTy) (x : String) (e : RawExpr) (sc : ElabScope) : Prop :=
  ∀ Γ r, Prepared C sc Γ (.declMemory T x (some e)) (.declMemory T x (some r)) →
    InitializerEntry K R S r

/-- The entry inequality at the calls that the declaration of a slice base leaves, after the base
is hoisted, typed as a dynamic array and prepared at the resolved type. -/
def SliceBaseEntry [FreshNames] (C : Contract) (R : RawExpr → RawExpr → Prop) (K : String → Prop)
    (S : Scheme) (x : String) (e : RawExpr) (sc : ElabScope) : Prop :=
  ∀ (Γ : ECtx) b E (path : MPath C Γ.toNCtx.ctx (.ref (.array E))) r, R e b →
    synth C Γ.toNCtx b = .ok (.mpath (.ref (.array E)) path) →
    Prepared C sc Γ (.declMemory (.array (rawTyW (exprShape C Γ b) E "[]")) x (some b))
      (.declMemory (.array (rawTyW (exprShape C Γ b) E "[]")) x (some r)) →
    InitializerEntry K R S r

/-- The entry inequality at the calls that `T storage x = e;` leaves, with the guards that
production checks before it requests their results. -/
def StorageEntry [FreshNames] (C : Contract) (R : RawExpr → RawExpr → Prop) (K : String → Prop)
    (S : Scheme) (T : RawTy) (x : String) (e : RawExpr) (sc : ElabScope) : Prop :=
  ∀ Γ e' f args Γ' ref widths,
    Prepared C sc Γ (.declStorage T x (some e)) (.declStorage T x (some e')) →
    ResultCall R sc e' f args → elabTyW C T = .ok (.ref ref, widths) →
    shapeCheck C Γ' widths (.call f args) = .ok () → ¬ K f → S.head f ≤ S.w.call f

/-! ## The premises on a scheme and on a component -/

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
section Roots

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
    rcases hs with rfl | rfl <;>
      simp [RawStmt.flatMapDeep_eq, RawStmt.blocks, roots]
  | shortCircuit x _ _ hs | ternary T x _ hs =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl <;>
      simp [RawStmt.flatMapDeep_eq, RawStmt.blocks, roots]
  | assign | opAssign => rw [RawStmt.flatMapDeep_eq]; rfl

/-- No statement that hoisting requests by `Requests` makes a call statement. -/
theorem requests_roots {e : RawExpr} {i : Call} (h : Requests C R e i) :
    ∀ s, i = .stmt s → s.flatMapDeep roots = [] := by
  induction h with
  | call | named => intro _ h; cases h
  | operand _ _ ih => exact ih
  | generated g => intro s h; cases h; exact generated_roots g

/-- The charge of a hoist or a statement without the heads; `Requests` holds no `.callRet`. -/
def bare (S : Scheme) : Call → Nat
  | .hoist e => exprPotential S.w e
  | .callRet .. => 0
  | .stmt s => peak (exprPotential S.w) s + S.unit * ElabLoopMeasure.stmtCount s

/-- **`value` has these readings** at a light scheme whose expressions pay, without the heads, for
what hoisting them requests. -/
theorem reads [FreshNames] (L : Light (S sc))
    (paid : ∀ e i, Requests C R e i → bare (S sc) i ≤ exprPotential (S sc).w e) :
    Reads C R (value S) (S sc) sc where
  request e i h := by
    have low := paid e i h
    cases i with
    | hoist => exact low
    | stmt s => rw [unrooted_value (requests_roots h s rfl)]; exact low
    | callRet =>
      have none : ∀ {e i}, Requests C R e i → ∀ f as res w t c n b,
          i ≠ .callRet f as res w t c n b := by
        intro e i h
        induction h with
        | operand _ _ ih => exact ih
        | _ => intros; nofun
      exact absurd rfl (none h _ _ _ _ _ _ _ _)
  result _ _ := Nat.le_refl _
  storage T x e := Nat.le_of_eq (declaration_value T x e).2.symm
  memory T x e := Nat.le_of_eq (declaration_value T x e).1.symm
  capture _ _ h := capture_le L h
  destination T y n := by
    rw [unrooted_value (by rw [RawStmt.flatMapDeep_eq]; rfl)]
    simp [peak, RawStmt.exprs, most, ElabLoopMeasure.stmtCount]
  chain _ _ _ _ _ _ tag names call scope fail := memoryChain_le L tag names call scope fail

end Roots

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
    (entry : InitializerEntry K R (S sc) r) {i : Call} (h : InitializerRequest C R sc r i) :
    v i sc ≤ exprPotential (S sc).w r := by
  have L := (A.pays "").light
  have arg {f args a} (ha : a ∈ args) : exprPotential (S sc).w a ≤
      exprPotential (S sc).w (.call f args) :=
    Nat.le_trans (argument_le _ ha) (Nat.le_add_left _ _)
  cases h with
  | size eq q =>
    subst eq
    exact Nat.le_trans (V.request _ _ q) (by simp only [exprPotential]; omega)
  | whole _ q => exact V.request _ _ q
  | argument eq _ ha q => subst eq; exact Nat.le_trans (V.request _ _ q) (arg ha)
  | lateCopy T y z =>
    refine Nat.le_trans (V.capture [] _ ⟨.name z, T, y, .inr ⟨z, rfl⟩, .inr (.inl rfl)⟩) ?_
    exact Nat.zero_le _
  | @result f as left =>
    have := enters A (entry f as left)
    have := left_le A left
    exact Nat.le_trans (V.result f as) (by omega)
  | @capture f as c rest T y e s left callee he hs =>
    have low := left_le A left
    have operand : Operand as e := by
      rcases callee with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> rcases he with rfl | he | he
      · exact .inl (.head _)
      · exact .inl (.tail _ he)
      · exact .inr he
      · exact .inr ⟨_, rfl⟩
      · exact .inl he
      · exact .inr he
    have captured (h : Capture (Operand as) s) := Nat.le_trans (V.capture as s h)
      (Nat.le_trans (Nat.le_add_left _ _) low)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact captured ⟨e, T, y, operand, .inl rfl⟩
    · exact captured ⟨e, T, y, operand, .inr (.inl rfl)⟩
    · exact captured ⟨e, T, y, operand, .inr (.inr rfl)⟩
    · exact V.destination T y _
  | @tree f as c rest tag dst fail ys cands left callee ht _ _ scope hf =>
    have low := left_le A left
    have enter := enters A (entry f as left)
    refine V.chain _ tag dst _ fail cands ?_ ?_ ?_ scope (by simpa using hf)
    · have : exprPotential (S sc).w tag ≤ exprPotentials (S sc).w as := by
        have name (z : String) : exprPotential (S sc).w (.name z) = 0 := by
          rw [exprPotential, L.atom]
        rcases callee with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> rcases ht with rfl | ht | ⟨z, rfl⟩
        · exact argument_le _ (.head _)
        · exact argument_le _ (.tail _ ht)
        · rw [name]; exact Nat.zero_le _
        · rw [name]; exact Nat.zero_le _
        · exact argument_le _ ht
        · rw [name]; exact Nat.zero_le _
      omega
    · intro e he
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp he
      exact ⟨y, rfl⟩
    · intro g hg
      have := (A.pays f).call g hg
      omega

private theorem prepared_init {d : RawTy → String → Option RawExpr → RawStmt}
    (init : d = .declMemory ∨ d = .declStorage) {Γ : ECtx} {T : RawTy} {x : String}
    {e r : RawExpr} (prep : Prepared C sc Γ (d T x (some e)) (d T x (some r))) :
    exprPotential (S sc).w r ≤ exprPotential (S sc).w e := by
  rcases init with rfl | rfl <;>
    simpa [peak, RawStmt.exprs, most] using A.passes Γ _ _ prep

/-- **`T memory x = e;`**: no request costs more than the statement. -/
theorem memory_le (V : Reads C R v (S sc) sc) {T : RawTy} {x : String} {e : RawExpr}
    (entry : MemoryEntry C R K (S sc) T x e sc) {i : Call} (h : MemoryRequest C R T x e sc i) :
    v i sc ≤ v (.stmt (.declMemory T x (some e))) sc := by
  obtain ⟨Γ, r, prep, q⟩ := h
  exact Nat.le_trans (initializer_le A V (entry Γ r prep) q)
    (Nat.le_trans (prepared_init A (.inl rfl) prep) (V.memory T x e))

/-- **The slice base**: neither the first hoist nor the declaration at the resolved type requests
more than the statement. -/
theorem sliceBase_le (V : Reads C R v (S sc) sc) {x : String} {e : RawExpr}
    (entry : SliceBaseEntry C R K (S sc) x e sc) {i : Call} (h : SliceBaseRequest C R x e sc i) :
    v i sc ≤ v (.stmt (.declMemory (.named "#sliceBase") x (some e))) sc := by
  refine Nat.le_trans ?_ (V.memory _ x e)
  cases h with
  | base q => exact V.request _ _ q
  | @declared Γ b E r _ path out typed prep q =>
    exact Nat.le_trans (initializer_le A V (entry Γ b E path r out typed prep) q)
      (Nat.le_trans (prepared_init A (.inl rfl) prep) (A.keep e b out))

/-- **`T storage x = e;`**: no request costs more than the statement. -/
theorem storage_le (V : Reads C R v (S sc) sc) {T : RawTy} {x : String} {e : RawExpr}
    (entry : StorageEntry C R K (S sc) T x e sc) {i : Call} (h : StorageRequest C R T x e sc i) :
    v i sc ≤ v (.stmt (.declStorage T x (some e))) sc := by
  refine Nat.le_trans ?_ (V.storage T x e)
  cases h with
  | whole prep _ q => exact Nat.le_trans (V.request _ _ q) (prepared_init A (.inr rfl) prep)
  | argument prep _ ha q =>
    exact Nat.le_trans (V.request _ _ q) (Nat.le_trans
      (Nat.le_trans (argument_le _ ha) (Nat.le_add_left _ _)) (prepared_init A (.inr rfl) prep))
  | lateCopy U y z =>
    refine Nat.le_trans (V.capture [] _ ⟨.name z, U, y, .inr ⟨z, rfl⟩, .inr (.inl rfl)⟩) ?_
    exact Nat.zero_le _
  | @result Γ e' f args Γ' ref widths prep call typed shape =>
    have := enters A (entry Γ e' f args Γ' ref widths prep call typed shape)
    have low : (S sc).w.call f + exprPotentials (S sc).w args ≤ exprPotential (S sc).w e' := by
      cases call with
      | ordinary _ out => exact A.keep _ _ out
      | retained _ _ prepared _ =>
        have := prepared_args A prepared
        simp only [exprPotential]; omega
    have := prepared_init A (.inr rfl) prep
    exact Nat.le_trans (V.result f args) (by omega)

end Comparisons

/-! ## The raised form -/
section Raised
variable [FreshNames] {r : Nat} {u : ElabScope → String → Nat} {p : Part}

omit [FreshNames] in
private theorem charge_free (out : ∀ f, TryPushCodings.Written f → ¬ K f)
    (free : ∀ f, TryPushCodings.Written f → u sc f = 0) (f : String)
    (h : TryPushCodings.Written f) : charge K r (u sc) f = 0 :=
  (if_neg (out f h)).trans (free f h)

/-- **The premises hold at the raised form** of either part, for any `K` without a name that the
passes write and any `u` that the reserve bounds and that is free on those names, where `R` keeps the charge. -/
theorem raised_admits (out : ∀ f, TryPushCodings.Written f → ¬ K f)
    (free : ∀ f, TryPushCodings.Written f → u sc f = 0) (low : ∀ g, u sc g ≤ r)
    (keep : ∀ e a, R e a → exprPotential (raised K r u p sc).w a ≤ exprPotential (raised K r u p sc).w e) :
    Admits C R K (raised K r u p sc) sc where
  pays := raised_pays low
  enter f h := (raised_enter f).2.mpr (.inl h)
  passes _ _ _ prep := by
    have none := charge_free (r := r) out free
    cases p with
    | payment => exact PassPaymentCharges.prepared_peak ⟨fun f h _ => none f h⟩ prep
    | leading => exact PassCodings.prepared_peak (TryPushCodings.count_conditions none) prep
  keep := keep

/-- **`value` has the readings at the raised form**, under these premises but the bound on `u`. -/
theorem raised_reads (out : ∀ f, TryPushCodings.Written f → ¬ K f)
    (free : ∀ f, TryPushCodings.Written f → u sc f = 0)
    (keep : ∀ e a, R e a → exprPotential (raised K r u p sc).w a ≤ exprPotential (raised K r u p sc).w e) :
    Reads C R (value (raised K r u p)) (raised K r u p sc) sc := by
  have none := charge_free (r := r) out free
  refine reads (scheme_light ..) fun e i h => ?_
  cases p with
  | payment =>
    have low := stays_nat_iff.mp (LoopPaymentCharges.requests_stays (sc := sc) (sc' := sc)
      (none _ (.fixed (by decide))) keep h)
    cases i with
    | stmt s => simpa [bare, raised, scheme, SlicePayment.paymentAt, SlicePayment.stmtCost] using low
    | hoist => exact low
    | callRet => exact Nat.zero_le _
  | leading =>
    have low := TryPushCodings.requests_le (TryPushCodings.count_conditions none) keep h
    cases i with
    | stmt s => simpa [bare, raised, scheme, TryPushCodings.asked] using low
    | hoist => exact low
    | callRet => exact Nat.zero_le _

end Raised

/-! ## The fields of `StatementFamilies` -/
section Fields
variable [FreshNames] {vL vP q : Call → ElabScope → Nat} {SL SP : ElabScope → Scheme}
  {KL KP : String → Prop}

omit [FreshNames] in
/-- Two components that do not rise and a last one that drops where both tie. -/
private theorem descends {i j : Call} (first : vL i sc ≤ vL j sc) (second : vP i sc ≤ vP j sc)
    (last : vL i sc = vL j sc → vP i sc = vP j sc → q i sc < q j sc) :
    WellFoundedRelation.rel (pair (pair vL vP) q i sc) (pair (pair vL vP) q j sc) := by
  refine rel_iff.mpr ?_
  rcases Nat.lt_or_eq_of_le first with first | first
  · exact .first (rel_iff.mpr (.first first))
  rcases Nat.lt_or_eq_of_le second with second | second
  · exact .first (rel_iff.mpr (.inr ⟨first, second⟩))
  · exact .inr ⟨Prod.ext first second, last first second⟩

/-- `InitializerBounds` and `MemoryCallBounds` ask for `InitializerRequest` only. -/
private theorem initializer_bounds {r : RawExpr} {P : Call → Prop}
    (h : ∀ i, InitializerRequest C R sc r i → P i) : InitializerBounds C R sc r P where
  size _ _ eq i q := h i (.size eq q)
  whole w i q := h i (.whole w q)
  argument _ _ eq known _ ha i q := h i (.argument eq known ha q)
  lateCopy _ _ eq known order declared T y z := h _ (.lateCopy T y z eq known order declared)

private theorem called_bounds {r : RawExpr} {P : Call → Prop}
    (h : ∀ i, InitializerRequest C R sc r i → P i) {f : String} {as : List RawExpr}
    (left : Left R r (.call f as)) : MemoryCallBounds C sc f as P where
  result res w := fun empty wide => by subst empty wide; exact h _ (.result left)
  capture _ _ callee _ _ _ _ he hs := h _ (.capture left callee he hs)
  tree _ _ callee _ _ _ _ _ ht len count scope fail :=
    h _ (.tree left callee ht len count scope fail)

private theorem initializer_comparisons {α : Type} [WellFoundedRelation α]
    {p : Call → ElabScope → α} {s : RawStmt} {r : RawExpr}
    (h : ∀ i, InitializerRequest C R sc r i → WellFoundedRelation.rel (p i sc) (p (.stmt s) sc)) :
    InitializerComparisons C R p s sc r where
  hoist a reach i q := by
    unfold initializerHoist at reach
    split at reach
    · cases reach; exact h i (.size rfl q)
    · rename_i f args
      split at reach
      · cases reach
      · rename_i skip
        cases reach
        exact h i (.whole (Bool.eq_false_iff.mpr skip) q)
    · rename_i array call
      cases reach
      refine h i (.whole ?_ q)
      unfold hoistsWhole
      split
      · exact absurd rfl (array _ _)
      · exact absurd rfl (call _ _)
      · trivial
  argument _ _ eq known _ ha i q := h i (.argument eq known ha q)
  lateCopy _ _ eq known order declared T y z := h _ (.lateCopy T y z eq known order declared)
  result f args left :=
    { result := fun res w reached => h _ (by
        rcases reached with same | ⟨_, same⟩
        · cases same; exact .result left
        · cases same)
      capture := fun _ _ callee _ _ _ _ he hs _ => h _ (.capture left callee he hs)
      tree := fun _ _ callee _ _ _ _ _ ht len count scope fail _ =>
        h _ (.tree left callee ht len count scope fail) }

variable (AL : ∀ sc, Admits C R KL (SL sc) sc) (VL : ∀ sc, Reads C R vL (SL sc) sc)
  (AP : ∀ sc, Admits C R KP (SP sc) sc) (VP : ∀ sc, Reads C R vP (SP sc) sc)
  (out : WithinV2 C R (pair (pair vL vP) q))
include AL VL AP VP out

/-- **The field `declStorageInit` at one statement**, for any two components with these premises,
before a last component that drops where both tie. -/
theorem declStorageInit (T : RawTy) (x : String) (e : RawExpr)
    (entryL : ∀ sc, StorageEntry C R KL (SL sc) T x e sc)
    (entryP : ∀ sc, StorageEntry C R KP (SP sc) T x e sc)
    (last : ∀ sc i, StorageRequest C R T x e sc i →
      vL i sc = vL (.stmt (.declStorage T x (some e))) sc →
      vP i sc = vP (.stmt (.declStorage T x (some e))) sc →
        q i sc < q (.stmt (.declStorage T x (some e))) sc) :
    Always C (pair (pair vL vP) q) (.declStorage T x (some e)) := fun sc st memo => by
  have low i (h : StorageRequest C R T x e sc i) := descends
    (storage_le (AL sc) (VL sc) (entryL sc) h) (storage_le (AP sc) (VP sc) (entryP sc) h)
    (last _ _ h)
  exact StatementStorageInitGeneralOrder.declStorageInit out T x e sc st memo
    (fun _ prep no i q => low i (.whole prep no q))
    (fun _ _ prep known _ ha i q => low i (.argument prep known ha q))
    (fun _ _ prep known order U y z => low _ (.lateCopy U y z prep known order))
    (fun _ prep _ _ call _ _ _ typed shape => low _ (.result prep call typed shape))

/-- **The field `declMemoryInit` at one statement**, of any type but `#sliceBase`. -/
theorem declMemoryInit (T : RawTy) (x : String) (e : RawExpr) (guard : T ≠ .named "#sliceBase")
    (entryL : ∀ sc, MemoryEntry C R KL (SL sc) T x e sc)
    (entryP : ∀ sc, MemoryEntry C R KP (SP sc) T x e sc)
    (last : ∀ sc i, MemoryRequest C R T x e sc i →
      vL i sc = vL (.stmt (.declMemory T x (some e))) sc →
      vP i sc = vP (.stmt (.declMemory T x (some e))) sc →
        q i sc < q (.stmt (.declMemory T x (some e))) sc) :
    Always C (pair (pair vL vP) q) (.declMemory T x (some e)) := fun sc st memo => by
  have low i (h : MemoryRequest C R T x e sc i) := descends
    (memory_le (AL sc) (VL sc) (entryL sc) h)
    (memory_le (AP sc) (VP sc) (entryP sc) h) (last _ _ h)
  exact StatementMemoryInitGeneralOrder.declMemoryInit out T x e guard sc st memo
    (fun Γ r prep => initializer_bounds fun i h => low i ⟨Γ, r, prep, h⟩)
    (fun Γ r prep _ _ left => called_bounds (fun i h => low i ⟨Γ, r, prep, h⟩) left)

/-- **The field `sliceBase`** in the same order. -/
theorem sliceBase
    (entryL : ∀ x e sc, SliceBaseEntry C R KL (SL sc) x e sc)
    (entryP : ∀ x e sc, SliceBaseEntry C R KP (SP sc) x e sc)
    (last : ∀ x e sc i, SliceBaseRequest C R x e sc i →
      vL i sc = vL (.stmt (.declMemory (.named "#sliceBase") x (some e))) sc →
      vP i sc = vP (.stmt (.declMemory (.named "#sliceBase") x (some e))) sc →
        q i sc < q (.stmt (.declMemory (.named "#sliceBase") x (some e))) sc) :
    ∀ x e, Always C (pair (pair vL vP) q) (.declMemory (.named "#sliceBase") x (some e)) := by
  have low x e sc i (h : SliceBaseRequest C R x e sc i) := descends
    (sliceBase_le (AL sc) (VL sc) (entryL _ _ _) h) (sliceBase_le (AP sc) (VP sc) (entryP _ _ _) h)
    (last _ _ _ _ h)
  exact StatementSliceBaseGeneralOrder.sliceBase out
    ⟨fun x e sc i q => low x e sc i (.base q), fun x e sc Γ b related E path typed r prep =>
      initializer_comparisons fun i h => low x e sc i (.declared path related typed prep h)⟩

end Fields

/-! ## At the raised count and payment -/
section Final

/-- The leading component: `LeadingCount.lead`, raised to one. -/
noncomputable abbrev leadingAt (K : String → Prop) : ElabScope → Scheme :=
  raised K 1 LeadingCount.lead .leading
/-- The payment component: `sliced hoistWeights.call`, raised to three. -/
noncomputable abbrev paymentAt (K : String → Prop) : ElabScope → Scheme :=
  raised K 3 (fun _ => sliced hoistWeights.call) .payment
/-- The raised rank before a last component `q`. -/
noncomputable abbrev rank (K : String → Prop) (q : Call → ElabScope → Nat) :=
  pair (pair (value (leadingAt K)) (value (paymentAt K))) q

variable [FreshNames] (outside : ∀ f, TryPushCodings.Written f → ¬ K f)
include outside

/-- **The leading component meets all premises** where hoisted values keep its count. -/
theorem leading_premises (keep : ∀ sc e a, R e a →
      exprPotential (leadingAt K sc).w a ≤ exprPotential (leadingAt K sc).w e) (sc : ElabScope) :
    Admits C R K (leadingAt K sc) sc ∧ Reads C R (value (leadingAt K)) (leadingAt K sc) sc :=
  have free f (h : TryPushCodings.Written f) : LeadingCount.lead sc f = 0 :=
    LeadingCount.lead_other (PassCodings.coding_unwritten h)
  ⟨raised_admits outside free (fun f => (charges_low f).1) (keep sc),
    raised_reads outside free (keep sc)⟩

/-- **The payment component meets all premises** where hoisted values keep the payment. -/
theorem payment_premises (keep : ∀ sc e a, R e a →
      exprPotential (paymentAt K sc).w a ≤ exprPotential (paymentAt K sc).w e) (sc : ElabScope) :
    Admits C R K (paymentAt K sc) sc ∧ Reads C R (value (paymentAt K)) (paymentAt K sc) sc :=
  have free f (h : TryPushCodings.Written f) : sliced hoistWeights.call f = 0 := by
    by_cases lit : f = bytesLitName
    · subst lit; decide
    · exact PassPaymentCharges.sliced_free.free f h lit
  ⟨raised_admits outside free (fun f => (charges_low (sc := sc) f).2) (keep sc),
    raised_reads outside free (keep sc)⟩

/-- **The three fields at `rank K q`**, the first two at one statement each, from the entry inequality
of both components at the calls that it reaches and from the drop of `q` where both tie. -/
theorem raised_fields {q : Call → ElabScope → Nat} (within : WithinV2 C R (rank K q))
    (count : ∀ sc e a, R e a →
      exprPotential (leadingAt K sc).w a ≤ exprPotential (leadingAt K sc).w e)
    (pay : ∀ sc e a, R e a →
      exprPotential (paymentAt K sc).w a ≤ exprPotential (paymentAt K sc).w e) :
    (∀ T x e, (∀ sc, StorageEntry C R K (leadingAt K sc) T x e sc) →
      (∀ sc, StorageEntry C R K (paymentAt K sc) T x e sc) →
      (∀ sc i, StorageRequest C R T x e sc i →
        value (leadingAt K) i sc = value (leadingAt K) (.stmt (.declStorage T x (some e))) sc →
        value (paymentAt K) i sc = value (paymentAt K) (.stmt (.declStorage T x (some e))) sc →
          q i sc < q (.stmt (.declStorage T x (some e))) sc) →
      Always C (rank K q) (.declStorage T x (some e))) ∧
    (∀ T x e, T ≠ .named "#sliceBase" →
      (∀ sc, MemoryEntry C R K (leadingAt K sc) T x e sc) →
      (∀ sc, MemoryEntry C R K (paymentAt K sc) T x e sc) →
      (∀ sc i, MemoryRequest C R T x e sc i →
        value (leadingAt K) i sc = value (leadingAt K) (.stmt (.declMemory T x (some e))) sc →
        value (paymentAt K) i sc = value (paymentAt K) (.stmt (.declMemory T x (some e))) sc →
          q i sc < q (.stmt (.declMemory T x (some e))) sc) →
      Always C (rank K q) (.declMemory T x (some e))) ∧
    ((∀ x e sc, SliceBaseEntry C R K (leadingAt K sc) x e sc) →
      (∀ x e sc, SliceBaseEntry C R K (paymentAt K sc) x e sc) →
      (∀ x e sc i, SliceBaseRequest C R x e sc i →
        value (leadingAt K) i sc =
          value (leadingAt K) (.stmt (.declMemory (.named "#sliceBase") x (some e))) sc →
        value (paymentAt K) i sc =
          value (paymentAt K) (.stmt (.declMemory (.named "#sliceBase") x (some e))) sc →
          q i sc < q (.stmt (.declMemory (.named "#sliceBase") x (some e))) sc) →
      ∀ x e, Always C (rank K q) (.declMemory (.named "#sliceBase") x (some e))) :=
  have L := leading_premises outside count
  have P := payment_premises outside pay
  ⟨declStorageInit (fun sc => (L sc).1) (fun sc => (L sc).2) (fun sc => (P sc).1)
      (fun sc => (P sc).2) within,
    declMemoryInit (fun sc => (L sc).1) (fun sc => (L sc).2) (fun sc => (P sc).1)
      (fun sc => (P sc).2) within,
    sliceBase (fun sc => (L sc).1) (fun sc => (L sc).2) (fun sc => (P sc).1)
      (fun sc => (P sc).2) within⟩

end Final

/-- `DispatchReserve.Callable` is such a `K`, and it contains `#callValue`: no entry is asked there. -/
example : (∀ f, TryPushCodings.Written f → ¬ Callable f) ∧ Callable callValueName :=
  ⟨callable_written, .inl rfl⟩

/-! ## Without the entry inequality -/
section Residual

/-- **The result of a call is covered exactly by the entry inequality**, where the initializer of
either declaration is the call itself. -/
theorem result_iff {T : RawTy} {x f : String} {as : List RawExpr} :
    (value S (.callRet f as none 256 false false false false) sc ≤
        value S (.stmt (.declMemory T x (some (.call f as)))) sc ↔
      (S sc).head f ≤ (S sc).w.call f) ∧
    (value S (.callRet f as none 256 false false false false) sc ≤
        value S (.stmt (.declStorage T x (some (.call f as)))) sc ↔
      (S sc).head f ≤ (S sc).w.call f) := by
  rw [(declaration_value T x _).1, (declaration_value T x _).2]
  simp only [value, exprPotential]
  omega

/-- **At a name outside `K` the two components never both enter**: what the count charges, the
payment does not charge three. So both entry inequalities at a reached site say that its name is
in `K`. -/
theorem enter_both_iff {f : String} :
    ((leadingAt K sc).head f ≤ (leadingAt K sc).w.call f ∧
      (paymentAt K sc).head f ≤ (paymentAt K sc).w.call f) ↔ K f := by
  rw [(raised_enter f).2, (raised_enter f).2]
  refine ⟨fun ⟨count, pay⟩ => ?_, fun h => ⟨.inl h, .inl h⟩⟩
  rcases count with h | count
  · exact h
  rcases pay with h | pay
  · exact h
  have slice : f = "#slice" ∨ f = "#sliceCopy" := by
    simp only [sliced, hoistWeights] at pay
    repeat' split at pay
    all_goals first | omega | simp_all
  have : LeadingCount.lead sc f = 0 :=
    LeadingCount.lead_other (by rcases slice with rfl | rfl <;> decide)
  omega

/-- `keccak256()`: a built-in name that a local of function type may shadow. The passes write it,
so it is outside `K`. -/
abbrev shadowed : RawExpr := .call "keccak256" []

variable [FreshNames]

/-- The passes keep `T memory x = keccak256();` and `T storage x = keccak256();`. -/
theorem shadowed_prepared (C : Contract) (sc : ElabScope) (Γ : ECtx) (T : RawTy) (x : String)
    {d : RawTy → String → Option RawExpr → RawStmt} (init : d = .declMemory ∨ d = .declStorage) :
    Prepared C sc Γ (d T x (some shadowed)) (d T x (some shadowed)) := by
  have order : shadowed.orderNamed sc.funs = .ok shadowed := by
    obtain ⟨n, fuel⟩ : ∃ n, RawExpr.mapMSlack + shadowed.fuel = n + 1 :=
      ⟨_, (Nat.sub_add_cancel (m := 1) (by unfold RawExpr.mapMSlack; omega)).symm⟩
    unfold RawExpr.orderNamed RawExpr.mapM
    rw [fuel, RawExpr.mapMFuel_succ]
    simp only [show ModOp.ofName? "keccak256" = none by decide, ite_self]; rfl
  have width : bytesTy? "keccak256" = none := by
    unfold bytesTy?
    rw [HoistConditional.prefix_first_ne_export "keccak256" "bytes" (by decide) (by decide)]; rfl
  have mark : "keccak256".startsWith "#bytesPrefix" = false :=
    HoistConditional.prefix_first_ne_export "keccak256" "#bytesPrefix" (by decide) (by decide)
  have bytes : bytesPure C Γ shadowed = .ok shadowed := by
    rw [bytesPure_call C Γ _ _ (by decide)]
    simp only [List.mapM_nil, mark, width,
      show ("keccak256" == "string.concat") = false by decide,
      show ("keccak256" == "bytes.concat") = false by decide, Bool.false_and, Bool.false_eq_true,
      show ("keccak256" == "erc7201") = false by decide, if_false,
      show dynBytesTy "keccak256" = false by decide, show encodeBuiltin "keccak256" = false by decide]
    cases lookupBy "keccak256" C.funs with
    | none => rfl
    | some d => cases h : d.params <;> simp [h, pure, Except.pure, bind, Except.bind]
  refine ⟨d T x (some shadowed), d T x (some shadowed), d T x (some shadowed), ?_, ?_, ?_, ?_⟩ <;>
    rcases init with rfl | rfl <;>
    simp only [bytesStmt, RawStmt.mapExprsM, Option.mapM, order, fnPure_call_nil, bytes,
      narrowPure_call, List.mapM_nil] <;> rfl

omit [FreshNames] in
private theorem not_lower {vL vP q : Call → ElabScope → Nat} {i j : Call}
    (rise : vL j sc < vL i sc) :
    ¬ WellFoundedRelation.rel (pair (pair vL vP) q i sc) (pair (pair vL vP) q j sc) := fun low => by
  rcases rel_iff.mp low with h | ⟨h, _⟩
  · exact (rel_iff.mp h).elim (Nat.lt_asymm rise) fun h => Nat.ne_of_gt rise h.1
  · exact Nat.ne_of_gt rise (congrArg Prod.fst h)

omit [FreshNames] in
private theorem shadowed_free (outside : ∀ f, TryPushCodings.Written f → ¬ K f) (T : RawTy)
    (x : String) : ¬ K "keccak256" ∧ LeadingCount.lead sc "keccak256" = 0 ∧
      value (leadingAt K) (.stmt (.declMemory T x (some shadowed))) sc = 0 := by
  have out := outside _ (.fixed (f := "keccak256") (by decide))
  have free : LeadingCount.lead sc "keccak256" = 0 := LeadingCount.lead_other (by decide)
  refine ⟨out, free, ?_⟩
  rw [(declaration_value T x _).1, exprPotential]
  simp only [raised, scheme_call]
  rw [charge, if_neg out, free]
  rfl

omit [FreshNames] in
/-- `Left` keeps a call without arguments at any output relation and in any scope. -/
private theorem left_shadowed : Left R shadowed shadowed :=
  .inr (.inr ⟨_, [], [], rfl, rfl, nofun, Nat.le_refl _⟩)

/-- **The entry input fails for `T memory x = keccak256();`**, at the count alone and in every
contract and scope. So `raised_fields` does not give the field `declMemoryInit` at this statement, for
any `K` without a name that the passes write. -/
theorem memory_entry_fails (outside : ∀ f, TryPushCodings.Written f → ¬ K f) (C : Contract)
    (sc : ElabScope) (T : RawTy) (x : String) :
    ¬ MemoryEntry C R K (leadingAt K sc) T x shadowed sc := fun entry => by
  have free := shadowed_free (sc := sc) outside T x
  rcases (raised_enter _).2.mp
    (entry [] _ (shadowed_prepared C sc [] T x (.inl rfl)) _ _ left_shadowed free.1) with h | h
  · exact free.1 h
  · omega

/-- **It fails for `T storage x = keccak256();` too**, in a scope that declares the name and where the
declaration passes the check of its shape. -/
theorem storage_entry_fails (outside : ∀ f, TryPushCodings.Written f → ¬ K f)
    (known : sc.funs.any (·.1 == "keccak256") = true) {T : RawTy} {Γ : ECtx} {ref widths}
    (typed : elabTyW C T = .ok (.ref ref, widths)) (shape : shapeCheck C Γ widths shadowed = .ok ())
    (x : String) : ¬ StorageEntry C R K (leadingAt K sc) T x shadowed sc := fun entry => by
  have free := shadowed_free (sc := sc) outside T x
  rcases (raised_enter _).2.mp (entry [] _ _ _ Γ ref widths
    (shadowed_prepared C sc [] T x (.inr rfl)) (.retained known .nil nofun (Nat.le_refl _))
    typed shape free.1) with h | h
  · exact free.1 h
  · omega

/-- The premises of `storage_entry_fails` on the type and the shape hold for `int[]` in the empty
contract. -/
example : ∃ (ref : RefTy) (widths : List (String × Nat)),
    elabTyW ({ vars := [] } : Contract) (.array (.named "int")) = .ok (.ref ref, widths) ∧
      shapeCheck ({ vars := [] } : Contract) [] widths shadowed = .ok () := by
  have differs (p : String) (h : 0 < p.endPos.byteIdx) (ne : "int".get 0 ≠ p.get 0) :=
    HoistConditional.prefix_first_ne_export "int" p h ne
  have narrow : narrowTy? "int" = none := by
    unfold narrowTy?
    rw [differs "uint" (by decide) (by decide)]
    cases "int".startsWith "int" <;> rfl
  have bytes : bytesTy? "int" = none := by
    unfold bytesTy?
    rw [differs "bytes" (by decide) (by decide)]; rfl
  refine ⟨.array (.prim .int), [], ?_, ?_⟩
  · simp only [elabTyW, valueRows?, differs "function(" (by decide) (by decide), narrow, bytes]
    rfl
  · simp [shapeCheck, exprShape]; rfl

/-- **Without the entry inequality the result request of `T memory x = keccak256();` does not
descend**, in every contract and scope and whatever the last component is.
`StatementMemoryInitGeneralOrder.declMemoryInit` asks for a comparison on that request, so its
premises fail here; no run that makes the request is claimed. -/
theorem result_rises (outside : ∀ f, TryPushCodings.Written f → ¬ K f)
    (C : Contract) (sc : ElabScope) (T : RawTy) (x : String)
    (q : Call → ElabScope → Nat) :
    MemoryRequest C R T x shadowed sc (.callRet "keccak256" [] none 256 false false false false) ∧
      ¬ WellFoundedRelation.rel
        (rank K q (.callRet "keccak256" [] none 256 false false false false) sc)
        (rank K q (.stmt (.declMemory T x (some shadowed))) sc) := by
  refine ⟨⟨[], _, shadowed_prepared C sc [] T x (.inl rfl), .result (left_shadowed)⟩, not_lower ?_⟩
  rw [(shadowed_free (sc := sc) outside T x).2.2]
  simp only [value, raised, scheme_call]
  omega

/-- **Nor does the test chain of its dispatch**, where the scope declares a candidate `g` in `K` and
not `keccak256`, and the contract has a function: the call of `g` pays the reserve and the statement,
which holds its call only as an expression, does not. -/
theorem tree_rises (outside : ∀ f, TryPushCodings.Written f → ¬ K f)
    (C : Contract) (room : 0 < C.funs.length) (sc : ElabScope)
    {g : String} (called : K g) (scope : sc.funs.any (·.1 == g) = true)
    (free : sc.funs.all (·.1 != "keccak256") = true) (T : RawTy) (x dst : String)
    (q : Call → ElabScope → Nat) :
    let chain := CallArm.memoryChain (.name "keccak256") dst [] .revert [(g, 0)]
    MemoryRequest C R T x shadowed sc (.stmt chain) ∧
      ¬ WellFoundedRelation.rel (rank K q (.stmt chain) sc)
        (rank K q (.stmt (.declMemory T x (some shadowed))) sc) := by
  refine ⟨⟨[], _, shadowed_prepared C sc [] T x (.inl rfl),
    .tree (ys := []) (left_shadowed) (.inr ⟨free, rfl, rfl⟩) (.inl rfl) rfl room
      (by simpa using scope) (by simp)⟩, not_lower ?_⟩
  rw [(shadowed_free (sc := sc) outside T x).2.2]
  refine Nat.lt_of_lt_of_le ?_ (nested_le (S := leadingAt K) (sc := sc) (sc' := sc)
    (t := .assign (.name dst) (.call g [])) (b := [.assign (.name dst) (.call g [])])
    (.head _) (.head _) rfl)
  refine Nat.lt_of_lt_of_le ?_ (statement_call (S := leadingAt K) (f := g) (as := [])
    (.tail _ (.head _)))
  have := (raised_enter (K := K) (r := 1) (u := LeadingCount.lead) (p := .leading) (sc := sc) g).2.mpr
    (.inl called)
  simp only [raised, scheme_call] at this ⊢
  omega

end Residual

/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementInit.declStorageInit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms declStorageInit
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementInit.declMemoryInit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms declMemoryInit
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementInit.sliceBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sliceBase
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementInit.raised_fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms raised_fields
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementInit.memory_entry_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms memory_entry_fails
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementInit.storage_entry_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms storage_entry_fails
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementInit.result_rises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms result_rises
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementInit.tree_rises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms tree_rises

end Solidity.ElabKnotLaws.RankClosed.RaisedStatementInit

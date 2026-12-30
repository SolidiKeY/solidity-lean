import Solidity.Correctness.Elab.KnotStable.RankClosed.DispatchReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.LoopPaymentV2
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementMemoryInitGeneralOrder
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementOwnReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementSliceBaseGeneralOrder
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementStorageInitGeneralOrder

/-!
# Initialized storage, memory and slice-base declarations at the reserved components

The fields `declStorageInit`, `declMemoryInit` and `sliceBase` of `StatementCasesV2.StatementFamilies` follow
from comparisons between the statement and what its arm requests. Here `DispatchReserve.value`, at `leading`
and at `payment`, does not rise there, for the initializer that the passes leave.

* `storage_reserved`: the four inputs of `declStorageInit`, collected in `StorageBounds`
  (`declStorageInit_of_bounds` is that theorem from them).
* `memory_reserved`: the inputs of `declMemoryInit`, `MemoryCallBounds` only under `Covered`.
* `sliceBase_reserved`: the inputs of `sliceBase`. Its arm hoists the initializer before any pass, then
  elaborates in place `T memory x = v` at the hoisted `v`. So these are the requests of that hoist and the
  memory inputs at `v`, `Covered` as before (`sliceBase_of_bounds` is that theorem from them).

The initializer is arbitrary. The statements that opening a slice writes are requests of the hoist of its
call, not of these arms.

**Residual.** `MemoryCallBounds` has a chain of tests that calls the candidates of a dispatch. `Covered`
asks that the call is one of `#callValue`, or that no declared function costs more as a call than the
statement. `covered_plain` gives it unless the scope declares `#callValue`, `#slice` or `#sliceCopy`. Outside
it the memory input can fail: `called_fails` refutes it, for every last component in `Nat`, at
`T memory x = f()` with one of them declared. No Solidity source does so, but the raw scopes of the family
may. Whether the input of the slice base can fail is not decided here. Storage has no residual.

**Strict drops**, below a bound that `prepared_le` and `left_le` give at the statement: `power_drops`, for
the operands of `**` in the payment, by the unit of a loop; `argument_drops`, for the argument of a charged
call; `result_drops`, for the `.callRet` of a charged name but `#callValue`. The arms take a call apart only
at a declared name, so in the scopes of `covered_plain` the last two help only if a hoist outputs a charged
call. There, and at a call hoisted whole, both components can tie; the last one has to drop, left to
`et3r-rank-closed-stmt`.

**Hypotheses.** `LeadingKeeps` and `PaymentKeeps` of `StatementOwnReserve`, with the reserve at `#callValue`,
depend on the final `R`, which `et3r-rank-open-discharge` chooses. The general forms hold for both parts of
`DispatchReserve.held` at any `r` and any charge `u` that may read the scope, under `Keeps` and `Unwritten`;
`memoryCall_le` also needs `Covered` and that `r` bounds `u`.

`Solidity.Goals.elabKernelTotal` is not proved here and stays open.
-/
namespace Solidity.ElabKnotLaws.RankClosed.StatementInitReserve
open Semantics ElabV2 ElabV3 ElabAgree StmtDecreases DispatchReserve
open CallArm (panicRevert)
open HoistCallTailDecreases (Requests)
open LoopCodings (most peak peak_le)
open LoopPayment (hoistWeights)
open SlicePayment (withCalls sliced)
open StatementLexLift (pair stays_nat_iff)
open StatementMemoryInitGeneralOrder (InitializerBounds MemoryCallBounds retainsCall)
open StatementOwnReserve (LeadingKeeps PaymentKeeps)
open StatementStorageInitGeneralOrder (ResultCall)
open TryPushCodings (Written)

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {r n : Nat} {u : ElabScope → String → Nat}
  {p : Part} {sc : ElabScope} {T : RawTy} {x : String} {e e' v : RawExpr} {i : Call}

/-! ## The charges and the output relation -/

/-- The charge of an expression at the reserved form of `u`. -/
noncomputable abbrev cost (r : Nat) (u : ElabScope → String → Nat) (p : Part) (sc : ElabScope) :
    RawExpr → Nat := exprPotential (held r u p sc).w

/-- The passes write no charged call. -/
def Unwritten (u : ElabScope → String → Nat) : Prop := ∀ sc f, Written f → u sc f = 0

/-- **Outputs keep the charge.** -/
def Keeps (r : Nat) (u : ElabScope → String → Nat) (p : Part) (R : RawExpr → RawExpr → Prop) : Prop :=
  ∀ sc e v, R e v → cost r u p sc v ≤ cost r u p sc e

theorem leading_unwritten : Unwritten LeadingCount.lead := fun _ _ h =>
  LeadingCount.lead_other (PassCodings.coding_unwritten h)

theorem payment_unwritten : Unwritten fun _ => sliced hoistWeights.call := fun _ f h => by
  by_cases lit : f = bytesLitName
  · exact lit ▸ LoopPaymentCharges.charges_sliced.literal
  · exact PassPaymentCharges.sliced_free.free f h lit

private theorem reserved_unwritten (free : Unwritten u) (sc : ElabScope) (f : String) (h : Written f) :
    charge (· = callValueName) r (u sc) f = 0 :=
  (if_neg fun eq => callable_written f h (.inl eq)).trans (free sc f h)

/-- A call costs at least its head. -/
private theorem head_le (f : String) : (held r u p sc).head f ≤ (held r u p sc).w.call f := by
  by_cases h : f = callValueName
  · subst h; exact Nat.le_of_eq held_enter.symm
  · simp only [held, scheme_call, if_neg h, Nat.zero_le]

private theorem light : Light (held r u p sc) := scheme_light ..

/-! ## Expressions and what they request -/

/-- **What the passes leave** costs no more than the statement. -/
theorem prepared_le [FreshNames] (free : Unwritten u) {Γ : ECtx} {s s' : RawStmt}
    (prep : Prepared C sc Γ s s') (he : e ∈ s'.exprs) :
    cost r u p sc e ≤ value (held r u p) (.stmt s) sc := by
  have low : peak (cost r u p sc) s' ≤ peak (cost r u p sc) s := by
    cases p
    · exact PassPaymentCharges.prepared_peak ⟨fun f h _ => reserved_unwritten free sc f h⟩ prep
    · exact PassCodings.prepared_peak
        (TryPushCodings.count_conditions fun f h => reserved_unwritten free sc f h) prep
  exact Nat.le_trans ((peak_le.mp low).1 e he) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_add_right _ _))

/-- **What hoisting an expression requests costs no more than the expression.** -/
theorem request_le (free : Unwritten u) (keep : Keeps r u p R) (h : Requests C R e i) :
    value (held r u p) i sc ≤ cost r u p sc e := by
  let c := fun sc => charge (· = callValueName) r (u sc)
  have same : value (held r u p) i sc = base c p i sc := by
    rcases StatementOwnReserve.requests_roots h with ⟨_, rfl⟩ | ⟨_, rfl, none⟩ <;> cases p <;>
      first | rfl | simp [c, value, Scheme.weight, none, most, held, scheme]
  rw [same]
  cases p
  · rw [show base c .payment i sc = SlicePayment.paymentAt (c sc) i sc from Eq.trans
      (by cases i <;> rfl) (congrFun (congrFun (value_payment (c sc)) i) sc)]
    exact stays_nat_iff.mp (LoopPaymentCharges.requests_stays (sc := sc) (sc' := sc)
      (reserved_unwritten free sc _ (.fixed (by decide))) (keep sc) h)
  · rw [base, value_count]
    exact TryPushCodings.requests_le
      (TryPushCodings.count_conditions fun f w => reserved_unwritten free sc f w) (keep sc) h

/-- A declaration costs its initializer. -/
theorem init_value (e : Option RawExpr) :
    value (held r u p) (.stmt (.declMemory T x e)) sc = most (cost r u p sc) e.toList ∧
    value (held r u p) (.stmt (.declStorage T x e)) sc = most (cost r u p sc) e.toList := by
  constructor <;> rw [value, Scheme.weight, RawStmt.flatMapDeep_eq] <;>
    simp [RawStmt.exprs, RawStmt.blocks, roots, peak, most, ElabLoopMeasure.stmtCount]

/-- The copy of a name costs nothing. -/
private theorem copy_value (T : RawTy) (y z : String) :
    value (held r u p) (.stmt (.declMemory T y (some (.name z)))) sc = 0 := by
  rw [(init_value _).1]; cases p <;> rfl

/-- Prepared arguments cost no more than the arguments. -/
private theorem prepared_args (keep : Keeps r u p R) {args as : List RawExpr}
    (prep : HoistCallTailDecreases.Prepared R args as) :
    exprPotentials (held r u p sc).w as ≤ exprPotentials (held r u p sc).w args :=
  potentials_le _ _ _ fun b hb => by
    rcases prep b hb with hb | ⟨a, ha, ⟨z, rfl⟩ | out⟩
    · exact argument_le _ hb
    · rw [exprPotential, light.atom]; exact Nat.zero_le _
    · exact Nat.le_trans (keep sc _ _ out) (argument_le _ ha)

/-- The call that is left costs no more than the initializer. -/
theorem left_le {as : List RawExpr} {f : String} (keep : Keeps r u p R)
    (low : cost r u p sc e ≤ n) (left : Left R e (.call f as)) :
    (held r u p sc).w.call f + exprPotentials (held r u p sc).w as ≤ n := by
  rcases left with ⟨_, out⟩ | settled | ⟨g, args, as', rfl, eq, prep, _⟩
  · exact Nat.le_trans (keep sc _ _ out) low
  · cases settled
  · cases eq
    exact Nat.le_trans (Nat.add_le_add_left (prepared_args keep prep) _) low

/-! ## Initialized memory declarations -/

/-- **The requests of a prepared initializer**, below any bound `n` on its charge. -/
theorem initializer_le (free : Unwritten u) (keep : Keeps r u p R) (low : cost r u p sc e ≤ n) :
    InitializerBounds C R sc e fun i => value (held r u p) i sc ≤ n where
  size U a h i req := by
    subst h; exact Nat.le_trans (request_le free keep req) (Nat.le_trans (Nat.le_add_left _ _) low)
  whole _ i req := Nat.le_trans (request_le free keep req) low
  argument f args h _ a ha i req := by
    subst h
    exact Nat.le_trans (request_le free keep req)
      (Nat.le_trans (argument_le _ ha) (Nat.le_trans (Nat.le_add_left _ _) low))
  lateCopy _ _ _ _ _ _ T y z := by rw [copy_value]; exact Nat.zero_le _

/-- **What a memory dispatch may call**: `f` is `#callValue`, or no declared function costs more than `n`. -/
def Covered (r : Nat) (u : ElabScope → String → Nat) (p : Part) (sc : ElabScope) (f : String)
    (n : Nat) : Prop :=
  f = callValueName ∨ ∀ g, sc.funs.any (·.1 == g) = true → (held r u p sc).w.call g ≤ n

/-- **The requests of the call that is left**, below any bound `n` on the initializer's charge. -/
theorem memoryCall_le [FreshNames] (free : Unwritten u) (keep : Keeps r u p R)
    (reserve : ∀ g, u sc g ≤ r) (low : cost r u p sc e ≤ n) {f : String} {as : List RawExpr}
    (left : Left R e (.call f as)) (covered : Covered r u p sc f n) :
    MemoryCallBounds C sc f as fun i => value (held r u p) i sc ≤ n := by
  have paid := left_le keep low left
  have args : exprPotentials (held r u p sc).w as ≤ n := Nat.le_trans (Nat.le_add_left _ _) paid
  have operand {h : RawExpr} {rest : List RawExpr}
      (callee : HoistCallTailDecreases.Callee sc f as h rest) {e : RawExpr}
      (he : e = h ∨ e ∈ rest ∨ ∃ z, e = .name z) : CallArm.Operand as e := by
    rcases callee with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> rcases he with rfl | he | he <;>
      simp_all [CallArm.Operand]
  constructor
  case result => exact fun res w _ _ => Nat.le_trans (Nat.add_le_add_right (head_le f) _) paid
  case capture =>
    intro h rest callee U y a s ha hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with hs | hs | hs | rfl <;> first
      | exact Nat.le_trans (Nat.le_of_eq (init_value none).1) (Nat.zero_le _)
      | exact Nat.le_trans (capture_le (S := held r u p) light
        ⟨a, U, y, operand callee ha, by simp [hs]⟩) args
  case tree =>
    intro h rest callee tag dst fail ys cands ht _ _ declared hf
    have tagged : exprPotential (held r u p sc).w tag ≤ n := by
      rcases operand callee ht with ht | ⟨z, rfl⟩
      · exact Nat.le_trans (argument_le _ ht) args
      · rw [exprPotential, light.atom]; exact Nat.zero_le _
    have names : DispatchNames (ys.map RawExpr.name) := fun e he =>
      let ⟨y, _, eq⟩ := List.mem_map.mp he; ⟨y, eq.symm⟩
    have stops : fail = .revert ∨ fail = panicRevert := by
      simpa only [List.mem_cons, List.not_mem_nil, or_false] using hf
    rcases covered with rfl | covered
    · exact memoryChain_le light tagged names (fun g hg => Nat.le_trans
        ((held_pays (p := p) fun g _ => reserve g).call g hg)
        (Nat.le_trans (Nat.le_of_eq held_enter.symm) (Nat.le_trans (Nat.le_add_right _ _) paid)))
        declared stops
    · have lit : (held r u p sc).w.call bytesLitName = 0 := by
        simp only [held, scheme_call]; exact reserved_unwritten free sc _ (.fixed (by decide))
      refine chain_le light (body := fun g => .assign (.name dst) (.call g (ys.map .name)))
        tagged cands (fun c hc => ⟨rfl, weight_le.mpr ⟨?_, Nat.zero_le _, nofun⟩⟩)
        (fail_le light (lit ▸ Nat.zero_le _) stops)
      have := covered c.1 (declared c hc)
      have := potentials_le (held r u p sc).w (ys.map .name) 0 fun e he => by
        obtain ⟨_, rfl⟩ := names e he; exact Nat.le_of_eq light.atom
      simp only [RawStmt.exprs, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, exprPotential, light.atom]
      omega

/-- The inputs of `declMemoryInit` at a prepared initializer `e`, below `n`, the second under `Covered`. -/
def MemoryInputs [FreshNames] (C : Contract) (R : RawExpr → RawExpr → Prop) (sc : ElabScope)
    (e : RawExpr) (r : Nat) (u : ElabScope → String → Nat) (p : Part) (n : Nat) : Prop :=
  InitializerBounds C R sc e (fun i => value (held r u p) i sc ≤ n) ∧
  ∀ f as, Left R e (.call f as) → Covered r u p sc f n →
    MemoryCallBounds C sc f as fun i => value (held r u p) i sc ≤ n

private theorem memory_le [FreshNames] (free : Unwritten u) (keep : Keeps r u p R)
    (reserve : ∀ g, u sc g ≤ r) (low : cost r u p sc e ≤ n) : MemoryInputs C R sc e r u p n :=
  ⟨initializer_le free keep low, fun _ _ => memoryCall_le free keep reserve low⟩

/-! ## Initialized storage declarations, and the family theorems -/

/-- The four inputs of `declStorageInit` at a prepared initializer `e`, with fewer guards on the last two. -/
structure StorageBounds (C : Contract) (R : RawExpr → RawExpr → Prop) (sc : ElabScope) (e : RawExpr)
    (P : Call → Prop) : Prop where
  whole : (∀ f args, e = .call f args → sc.funs.any (·.1 == f) = false) →
    ∀ i, Requests C R e i → P i
  argument : ∀ f args, e = .call f args → sc.funs.any (·.1 == f) = true →
    ∀ a ∈ args, ∀ i, Requests C R a i → P i
  lateCopy : ∀ U y z, P (.stmt (.declMemory U y (some (.name z))))
  result : ∀ f args, ResultCall R sc e f args → P (.callRet f args none 256 false false false false)

/-- **The requests of a prepared storage initializer**, below any bound `n` on its charge. -/
theorem storage_le (free : Unwritten u) (keep : Keeps r u p R) (low : cost r u p sc e ≤ n) :
    StorageBounds C R sc e fun i => value (held r u p) i sc ≤ n where
  whole _ i req := Nat.le_trans (request_le free keep req) low
  argument f args h _ a ha i req := by
    subst h
    exact Nat.le_trans (request_le free keep req)
      (Nat.le_trans (argument_le _ ha) (Nat.le_trans (Nat.le_add_left _ _) low))
  lateCopy U y z := by rw [copy_value]; exact Nat.zero_le _
  result f args call := by
    refine Nat.le_trans (Nat.add_le_add_right (head_le f) _) (Nat.le_trans ?_ low)
    cases call with
    | ordinary _ out => exact keep sc _ _ out
    | retained _ _ prep _ => exact Nat.add_le_add_left (prepared_args keep prep) _

section Families
variable [FreshNames] {α : Type} [WellFoundedRelation α] {q : Call → ElabScope → α}
  [DecidableRel (WellFoundedRelation.rel (α := α))] (out : AnyHoistV2.WithinV2 C R q)
include out

/-- The family theorem from these inputs. -/
theorem declStorageInit_of_bounds (T : RawTy) (x : String) (e : RawExpr) (sc st memo)
    (bounds : ∀ e', Prepared C sc st.1 (.declStorage T x (some e)) (.declStorage T x (some e')) →
      StorageBounds C R sc e' fun i =>
        WellFoundedRelation.rel (q i sc) (q (.stmt (.declStorage T x (some e))) sc)) :
    StmtArmConditional.StmtSelectedDecreasesAt C q (.declStorage T x (some e)) sc st memo :=
  StatementStorageInitGeneralOrder.declStorageInit out T x e sc st memo
    (fun e' prep => (bounds e' prep).whole)
    (fun f args prep => (bounds _ prep).argument f args rfl)
    (fun _ _ prep _ _ => (bounds _ prep).lateCopy)
    (fun e' prep f args call _ _ _ _ _ => (bounds e' prep).result f args call)

/-- The family theorem from the bounds that `sliceBase_reserved` states with `≤`. -/
theorem sliceBase_of_bounds (bounds : ∀ x e sc,
      let P i := WellFoundedRelation.rel (q i sc)
        (q (.stmt (.declMemory (.named "#sliceBase") x (some e))) sc)
      (∀ i, Requests C R e i → P i) ∧ ∀ v, R e v → ∀ T Γ e',
        Prepared C sc Γ (.declMemory T x (some v)) (.declMemory T x (some e')) →
        InitializerBounds C R sc e' P ∧
          ∀ f as, Left R e' (.call f as) → MemoryCallBounds C sc f as P) (x : String) (e : RawExpr) :
    StatementCasesV2.Always C q (.declMemory (.named "#sliceBase") x (some e)) := by
  refine StatementSliceBaseGeneralOrder.sliceBase out ⟨fun x e sc => (bounds x e sc).1,
    fun x e sc Γ v hv _ _ _ r prep => ?_⟩ x e
  obtain ⟨init, call⟩ := (bounds x e sc).2 v hv _ Γ r prep
  refine ⟨fun a ha i req => ?_, init.argument, init.lateCopy, fun f as left => ?_⟩
  · unfold StatementSliceBaseGeneralOrder.initializerHoist at ha
    split at ha <;> (try split at ha) <;> cases ha
    · exact init.size _ _ rfl i req
    · exact init.whole (Bool.eq_false_iff.mpr ‹_›) i req
    · exact init.whole (by unfold StatementMemoryInitGeneralOrder.hoistsWhole; split <;> simp_all) i req
  · obtain ⟨result, capture, tree⟩ := call f as left
    exact ⟨fun _ _ h => by rcases h with h | ⟨_, h⟩ <;> cases h; exact result none 256 rfl rfl,
      fun h rest c U y a s ha hs _ => capture h rest c U y a s ha hs,
      fun h rest c tag dst fail ys cands ht n k d hf _ => tree h rest c tag dst fail ys cands ht n k d hf⟩

end Families

/-! ## Strict drops -/

/-- **An argument drops by the charge of its call.** -/
theorem argument_drops (free : Unwritten u) (keep : Keeps r u p R) {f : String} {args : List RawExpr}
    (low : cost r u p sc (.call f args) ≤ n) (paid : 0 < (held r u p sc).w.call f) {a : RawExpr}
    (ha : a ∈ args) (h : Requests C R a i) : value (held r u p) i sc < n := by
  have := Nat.le_trans (request_le free keep h) (argument_le (held r u p sc).w ha)
  simp only [cost, exprPotential] at low; omega

/-- **The call that is left drops where its head is free**: at every charged name but `#callValue`. -/
theorem result_drops {f : String} {as : List RawExpr}
    (low : (held r u p sc).w.call f + exprPotentials (held r u p sc).w as ≤ n)
    (other : f ≠ callValueName) (paid : 0 < u sc f) {res w t c rn sf} :
    value (held r u p) (.callRet f as res w t c rn sf) sc < n := by
  have := (charge_le (K := (· = callValueName)) (r := r) (u sc) f).1
  simp only [value, held, scheme_call, if_neg other] at low ⊢; omega

/-- **The payment drops from a power to what its operands request**, by the unit of its loop. -/
theorem power_drops (free : Unwritten u) (keep : Keeps r u .payment R) {a b c : RawExpr}
    (hc : c = a ∨ c = b) (h : Requests C R c i) :
    value (held r u .payment) i sc < cost r u .payment sc (.binop .pow a b) := by
  have low := request_le (sc := sc) free keep h
  simp only [cost, exprPotential, show (held r u .payment sc).w.binary .pow = 1 from rfl] at low ⊢
  rcases hc with rfl | rfl <;> omega

/-- No declared function has a name that a component charges when declared. -/
def Plain (sc : ElabScope) : Prop :=
  ∀ g ∈ [callValueName, "#slice", "#sliceCopy"], sc.funs.any (·.1 == g) = false

theorem covered_plain (plain : Plain sc) (f : String) (n : Nat) :
    Covered 1 LeadingCount.lead .leading sc f n ∧
    Covered 3 (fun _ => sliced hoistWeights.call) .payment sc f n := by
  have ne {g} (h : sc.funs.any (·.1 == g) = true) (s) (hs : s ∈ [callValueName, "#slice", "#sliceCopy"]) :
      g ≠ s := fun eq => by rw [eq, plain s hs] at h; cases h
  constructor <;> refine .inr fun g hg => ?_ <;> simp only [held, scheme_call, charge]
  · rw [if_neg (ne hg _ (by simp)), LeadingCount.lead_declared hg]; exact Nat.zero_le _
  · rw [if_neg (ne hg _ (by simp)), show sliced hoistWeights.call g = _ from LoopPaymentV2.charges_eq g,
      if_neg (not_or.mpr ⟨ne hg _ (by simp), ne hg _ (by simp)⟩)]; exact Nat.zero_le _

section Reserved
variable [FreshNames] {Γ : ECtx} (count : LeadingKeeps (· = callValueName) R)
  (pay : PaymentKeeps (· = callValueName) R)
include count pay

/-- **Initialized storage declarations**: neither component rises at an input of `declStorageInit`. -/
theorem storage_reserved
    (prep : Prepared C sc Γ (.declStorage T x (some e)) (.declStorage T x (some e'))) :
    let P S i := value S i sc ≤ value S (.stmt (.declStorage T x (some e))) sc
    StorageBounds C R sc e' (P leading) ∧ StorageBounds C R sc e' (P payment) :=
  ⟨storage_le leading_unwritten count (prepared_le leading_unwritten prep (.head _)),
    storage_le payment_unwritten (fun _ => pay) (prepared_le payment_unwritten prep (.head _))⟩

/-- **Initialized memory declarations**: neither component rises at the inputs of `declMemoryInit`,
those of the call that is left under `Covered`. The type is arbitrary. -/
theorem memory_reserved
    (prep : Prepared C sc Γ (.declMemory T x (some e)) (.declMemory T x (some e'))) :
    MemoryInputs C R sc e' 1 LeadingCount.lead .leading
      (value leading (.stmt (.declMemory T x (some e))) sc) ∧
    MemoryInputs C R sc e' 3 (fun _ => sliced hoistWeights.call) .payment
      (value payment (.stmt (.declMemory T x (some e))) sc) :=
  ⟨memory_le leading_unwritten count (fun g => (charges_low g).1)
      (prepared_le leading_unwritten prep (.head _)),
    memory_le payment_unwritten (fun _ => pay) (fun g => (charges_low (sc := sc) g).2)
      (prepared_le payment_unwritten prep (.head _))⟩

/-- **The slice base**: neither component rises at a request of its hoist, nor at the memory inputs at the
hoisted base `v` (`Covered` as there), whatever type `T` the arm reads off it. -/
theorem sliceBase_reserved :
    let base := RawStmt.declMemory (.named "#sliceBase") x (some e)
    (∀ i, Requests C R e i → value leading i sc ≤ value leading (.stmt base) sc ∧
      value payment i sc ≤ value payment (.stmt base) sc) ∧
    ∀ v, R e v → ∀ T Γ e', Prepared C sc Γ (.declMemory T x (some v)) (.declMemory T x (some e')) →
      MemoryInputs C R sc e' 1 LeadingCount.lead .leading (value leading (.stmt base) sc) ∧
      MemoryInputs C R sc e' 3 (fun _ => sliced hoistWeights.call) .payment
        (value payment (.stmt base) sc) := by
  have own (r u p) : cost r u p sc e ≤
      value (held r u p) (.stmt (.declMemory (.named "#sliceBase") x (some e))) sc := by
    rw [(init_value _).1]; exact Nat.le_max_left _ _
  refine ⟨fun i req => ⟨Nat.le_trans (request_le leading_unwritten count req) (own ..),
    Nat.le_trans (request_le payment_unwritten (fun _ => pay) req) (own ..)⟩, fun v out T Γ e' prep => ?_⟩
  have low {r u p} (free : Unwritten u) (keep : Keeps r u p R) : cost r u p sc e' ≤
      value (held r u p) (.stmt (.declMemory (.named "#sliceBase") x (some e))) sc := by
    refine Nat.le_trans (prepared_le free prep (.head _)) (Nat.le_trans ?_ (own ..))
    rw [(init_value _).1]
    exact Nat.max_le.mpr ⟨keep sc _ _ out, Nat.zero_le _⟩
  exact ⟨memory_le leading_unwritten count (fun g => (charges_low g).1) (low leading_unwritten count),
    memory_le payment_unwritten (fun _ => pay) (fun g => (charges_low (sc := sc) g).2)
      (low payment_unwritten (fun _ => pay))⟩

omit pay in
/-- In a member chain and in a slice, the call inside is requested and does not cost more. -/
example (f : String) (as : List RawExpr) (m m' : String) (b i j : RawExpr) :
    let P e a := value leading (.hoist a) sc ≤ cost 1 LeadingCount.lead .leading sc e
    P (.field (.field (.call f as) m) m') (.call f as) ∧
      P (.call "#slice" [b, i, j]) (.call "#slice" [b, i, j]) :=
  ⟨request_le (C := C) leading_unwritten count (.operand (.head _) (.operand (.head _) (.call f as))),
    request_le (C := C) leading_unwritten count (.call _ _)⟩

end Reserved

/-- No last component helps here. -/
private theorem not_below {a b q : Call → ElabScope → Nat} {i j : Call} (zero : a j sc = 0)
    (rise : b j sc < b i sc) :
    ¬ WellFoundedRelation.rel (pair (pair a b) q i sc) (pair (pair a b) q j sc) := by
  intro h
  rcases StatementLexLift.rel_iff.mp h with h | ⟨h, _⟩
  · exact (StatementLexLift.rel_iff.mp h).elim (fun h => Nat.not_lt_zero _ (zero ▸ h))
      fun h => Nat.lt_asymm rise h.2
  · exact Nat.ne_of_lt rise (congrArg Prod.snd h).symm

/-- **The memory call input can fail outside `Covered`**: here at one contract for each `g`. This refutes an
input of `declMemoryInit`, not that theorem. -/
theorem called_fails [FreshNames] {g : String} (hg : g ∈ [callValueName, "#slice", "#sliceCopy"])
    (T : RawTy) (x : String) (Γ : ECtx) (q : Call → ElabScope → Nat) (R : RawExpr → RawExpr → Prop) :
    let C : Contract := { vars := [], funs := [(g, { params := [], body := [] })] }
    let sc : ElabScope := { funs := C.funs }
    let s := RawStmt.declMemory T x (some (.call "f" []))
    let rank := pair (pair (value leading) (value payment)) q
    Prepared C sc Γ s s ∧ Left R (.call "f" []) (.call "f" []) ∧
      ¬ MemoryCallBounds C sc "f" [] fun i => WellFoundedRelation.rel (rank i sc) (rank (.stmt s) sc) := by
  intro C sc s rank
  have free : g ≠ "f" := by rintro rfl; revert hg; decide
  have run {F : RawExpr → Except String RawExpr} (h : F (.call "f" []) = .ok (.call "f" [])) :
      s.mapExprsM F = .ok s := by simp only [s, RawStmt.mapExprsM, Option.mapM, h]; rfl
  have bytes : bytesPure C Γ (.call "f" []) = .ok (.call "f" []) := by
    have first {p : String} (hp : 0 < p.endPos.byteIdx) (ne : "f".get 0 ≠ p.get 0) :=
      HoistConditional.prefix_first_ne_export "f" p hp ne
    have none : bytesTy? "f" = none := by
      unfold bytesTy?; rw [first (by decide) (by decide)]; rfl
    rw [bytesPure_call _ _ _ _ (by decide), first (p := "#bytesPrefix") (by decide) (by decide), none]
    simp only [List.mapM_nil, show ("f" == "string.concat") = false by decide,
      show ("f" == "bytes.concat") = false by decide, show ("f" == "erc7201") = false by decide,
      show dynBytesTy "f" = false by decide, show encodeBuiltin "f" = false by decide,
      Bool.false_and, Bool.false_eq_true, if_false]
    cases lookupBy "f" C.funs with
    | none => rfl
    | some d => cases h : d.params <;> simp [h, pure, Except.pure, bind, Except.bind]
  have order : (RawExpr.call "f" []).orderNamed sc.funs = .ok (.call "f" []) := by
    obtain ⟨n, fuel⟩ : ∃ n, RawExpr.mapMSlack + (RawExpr.call "f" []).fuel = n + 1 :=
      ⟨_, (Nat.sub_add_cancel (m := 1) (by unfold RawExpr.mapMSlack; omega)).symm⟩
    unfold RawExpr.orderNamed RawExpr.mapM
    simp only [fuel, RawExpr.mapMFuel_succ, show ModOp.ofName? "f" = none by decide, ite_self]; rfl
  refine ⟨⟨s, s, s, run order, run (fnPure_call_nil ..), ?_, run (by rw [narrowPure_call]; rfl)⟩,
    .inr (.inr ⟨"f", [], [], rfl, rfl, nofun, Nat.le_refl _⟩), fun b => ?_⟩
  · unfold bytesStmt; rw [run bytes]; rfl
  have low := b.tree (.name "f") [] (.inr ⟨by simp [sc, C, free], rfl, rfl⟩) (.name "f") "m" .revert
    [] [(g, 1)] (.inl rfl) rfl (Nat.le_refl _) (by simp [sc, C]) (.head _)
  have source {r u p} (h : u sc "f" = 0) : value (held r u p) (.stmt s) sc = 0 := by
    have call : (held r u p sc).w.call "f" = 0 := by
      rw [held, (scheme_call _).1]; exact (if_neg (by decide)).trans h
    rw [(init_value _).1]
    simp only [most, Option.toList, exprPotential, exprPotentials, call]; cases p <;> rfl
  have count : value leading (.stmt s) sc = 0 := source (LeadingCount.lead_other (by decide))
  have pay : value payment (.stmt s) sc = 0 := source (by decide)
  have chain : 3 ≤ value payment (.stmt (CallArm.memoryChain (.name "f") "m" ([].map .name) .revert
      [(g, 1)])) sc := by
    refine Nat.le_trans (Nat.le_trans ?_ (Nat.le_add_right ..)) (Nat.le_trans
      (statement_call (S := payment) (sc := sc) (f := g) (as := [])
      (s := .assign (.name "m") (.call g [])) (by simp [RawStmt.exprs]))
      (nested_le (b := [.assign (.name "m") (.call g [])]) (.head _) (.head _) rfl))
    simp only [held, scheme_call, List.mem_cons, List.not_mem_nil, or_false] at hg ⊢
    rcases hg with rfl | rfl | rfl
    · simp only [charge, if_true]; omega
    all_goals exact Nat.le_trans (by decide) (charge_le _ _).1
  exact not_below count (pay ▸ Nat.lt_of_lt_of_le (by decide) chain) low

/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementInitReserve.storage_reserved' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms storage_reserved
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementInitReserve.memory_reserved' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms memory_reserved
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementInitReserve.sliceBase_reserved' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sliceBase_reserved
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementInitReserve.called_fails' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms called_fails
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementInitReserve.declStorageInit_of_bounds' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms declStorageInit_of_bounds
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementInitReserve.sliceBase_of_bounds' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sliceBase_of_bounds
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementInitReserve.argument_drops' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms argument_drops
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementInitReserve.result_drops' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms result_drops
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementInitReserve.power_drops' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms power_drops
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementInitReserve.covered_plain' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms covered_plain

end Solidity.ElabKnotLaws.RankClosed.StatementInitReserve

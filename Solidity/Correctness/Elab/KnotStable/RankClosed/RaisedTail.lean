import Solidity.Correctness.Elab.KnotStable.RankClosed.DispatchReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.OutputsPaymentCharges
import Solidity.Correctness.Elab.KnotStable.RankClosed.RefinedPotential
import Solidity.Correctness.Elab.KnotStable.RankClosed.TailAlignedRoute

/-!
# The call tail at the raised common rank

`rank K u C` is `pair (pair leading payment) (FreshCallValue.refined C)`, where `leading` and
`payment` are `DispatchReserve.value` at `raised K 1 u .leading` and at
`raised K 3 (fun _ => sliced hoistWeights.call) .payment`. `K` and `u` are parameters (`Admissible`):
`K` holds `#callValue` and no name in `TryPushCodings.Written`, and `u` is at most one and zero on
those names. `callable_admissible` is the instance `Callable`, `LeadingCount.lead`.

For outputs `R` that raise neither charge nor the weight (`Outputs`), each comparison below holds at
the rank, under the guards of its constructor of `TailLexLift.TailRequest`:

* `conversion`, `argument`, `lateCopy`, `valueResult`, `base`;
* `structCapture`, `structWrite`, `push`, `redirect`, `dispatchCapture`, `dispatchTree`;
* `declaredResult`, with `Aligned` as a further guard.

At each the first two components do not rise and `refined C` drops. `valueResult`, `declaredResult`
and `dispatchTree` also assume `Entry K u sc f`: at both schemes the head of `f` costs no more than
its call. `entry_mem` proves it for `f` in `K`; for other names `entry_iff` says when it holds.
`alignedTailBounds` puts the twelve together as `TailAlignedRoute.AlignedTailBounds`, from `Entry`
at the calls that ask for it.

**`Entry` is needed, and fails at some requests at `Callable`.** A result request on the source
arguments lowers the rank only under `Entry` (`entry_of_result`). So these fail, at requests of
`TailRequest`:

* `declaredResult_fails`: at `sha256()` where the contract declares a function `sha256`;
* `valueResult_fails` and `dispatchTree_fails`: at a function value named `#foo`, which no source
  can write.

What is left for `et3r-rank-closed-raised-entry` is `Entry` at the names outside `K`, which cannot be
proved at `Callable` for a declared name of a built-in on bytes.

`outputs` gives an `R` with `Outputs` at every measured knot, if hoisting does not raise
`LoopPayment.hoistLoops` there; that premise is not proved here. `Solidity.Goals.elabKernelTotal`
is not proved.
-/
namespace Solidity.ElabKnotLaws.RankClosed.RaisedTail
open Semantics ElabV2 ElabV3 ElabV3.StructLiterals ElabAgree HoistCallTailDecreases CallArm
open ElabAgree.CallDispatchConditional ElabAgree.HoistConditional
open DispatchReserve
open ElabLoopMeasure (stmtCount)
open LoopCodings (most peak peak_le)
open LoopPayment (hoistWeights)
open LoopPaymentCharges (OutputsKeep)
open OutputCodings (count callWeights)
open RankPotential (Within)
open RefinedPotential (refined_tailBoundsV2)
open FreshCallValue (refined)
open SlicePayment (cost paymentAt sliced)
open TailCodings (Aligned Declared)
open TailLexLift (TailRequest pair pays_iff requests_mono prepared_mono)
open TryPushCodings (Written)

/-! ## The rank -/

variable {K : String → Prop} {u : ElabScope → String → Nat} {C : Contract}
  {R : RawExpr → RawExpr → Prop} {sc : ElabScope} {f : String} {args : List RawExpr} {i : Call}

/-- The leading scheme: the charge `u` with a reserve of one. -/
noncomputable abbrev leadingScheme (K : String → Prop) (u : ElabScope → String → Nat) :
    ElabScope → Scheme := raised K 1 u .leading

/-- The payment scheme: `sliced hoistWeights.call` with a reserve of three. -/
noncomputable abbrev paymentScheme (K : String → Prop) : ElabScope → Scheme :=
  raised K 3 (fun _ => sliced hoistWeights.call) .payment

/-- **The raised common rank.** -/
noncomputable abbrev rank (K : String → Prop) (u : ElabScope → String → Nat) (C : Contract) :
    Call → ElabScope → (Nat × Nat) × Nat :=
  pair (pair (value (leadingScheme K u)) (value (paymentScheme K))) (refined C)

/-- What is asked of `K` and `u`. -/
structure Admissible (K : String → Prop) (u : ElabScope → String → Nat) : Prop where
  callValue : K callValueName
  unwritten : ∀ f, Written f → ¬ K f
  free : ∀ sc f, Written f → u sc f = 0
  low : ∀ sc f, u sc f ≤ 1

/-- **The working instance.** -/
theorem callable_admissible : Admissible Callable LeadingCount.lead where
  callValue := .inl rfl
  unwritten := callable_written
  free _ _ h := LeadingCount.lead_other (PassCodings.coding_unwritten h)
  low _ f := (charges_low f).1

/-- What is asked of the outputs: they raise neither charge, nor the weight. -/
structure Outputs (K : String → Prop) (u : ElabScope → String → Nat) (C : Contract)
    (R : RawExpr → RawExpr → Prop) : Prop where
  leading : ∀ e a, R e a → ∀ sc, count (charge K 1 (u sc)) a ≤ count (charge K 1 (u sc)) e
  payment : OutputsKeep (charge K 3 (sliced hoistWeights.call)) R
  within : ∀ e a, R e a → Within C e a

/-- **Entering the call of `f`**: at both schemes its head costs no more than its call. -/
def Entry (K : String → Prop) (u : ElabScope → String → Nat) (sc : ElabScope) (f : String) : Prop :=
  (leadingScheme K u sc).head f ≤ (leadingScheme K u sc).w.call f ∧
    (paymentScheme K sc).head f ≤ (paymentScheme K sc).w.call f

/-- **`Entry` holds exactly** for names in `K` and those whose charges reach both reserves. -/
theorem entry_iff : Entry K u sc f ↔ K f ∨ 1 ≤ u sc f ∧ 3 ≤ sliced hoistWeights.call f := by
  rw [Entry, (raised_enter f).2, (raised_enter f).2]
  by_cases h : K f <;> simp [h]

/-- **`Entry` for the names in `K`.** -/
theorem entry_mem (h : K f) : Entry K u sc f := entry_iff.mpr (.inl h)

/-! ## Requests make no call of a statement -/

/-- A hoist, or a statement that makes no call of its own. -/
private def Plain : Call → Prop
  | .hoist _ => True
  | .callRet .. => False
  | .stmt s => s.flatMapDeep roots = []

private theorem requests_plain {a : RawExpr} (r : Requests C R a i) : Plain i := by
  induction r with
  | call | named => trivial
  | operand _ _ ih => exact ih
  | generated g =>
    cases g with
    | power T r i _ _ hs | shortCircuit x _ _ hs | ternary T x _ hs =>
      simp only [powerBlock, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;>
        simp [Plain, RawStmt.flatMapDeep_eq, RawStmt.blocks, roots]
    | assign | opAssign => simp [Plain, RawStmt.flatMapDeep_eq, RawStmt.blocks, roots]

/-- There the charge of heads is not read. -/
private theorem plain_free {c h : ElabScope → String → Nat} {p : Part} (plain : Plain i) :
    value (fun sc => scheme (c sc) (h sc) p) i sc =
      value (fun sc => scheme (c sc) (fun _ => 0) p) i sc := by
  cases i with
  | hoist => cases p <;> rfl
  | callRet => exact plain.elim
  | stmt s =>
    simp only [value, Scheme.weight, show s.flatMapDeep roots = [] from plain, most]
    cases p <;> rfl

/-- What a value call reads is an operand of the call. -/
private theorem callee_operand {h e : RawExpr} {rest : List RawExpr}
    (v : ValueCall C sc f args h rest) (he : e = h ∨ e ∈ rest ∨ ∃ z, e = .name z) :
    Operand args e := by
  rcases v.callee with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> rcases he with rfl | he | he <;>
    simp_all [Operand]

/-! ## One component -/

/-- What the comparisons use of a component, at the scope of the call. -/
private structure Fits [FreshNames] (C : Contract) (R : RawExpr → RawExpr → Prop)
    (S : ElabScope → Scheme) (sc : ElabScope) : Prop where
  pays : ∀ f, Pays (S sc) sc f
  asks : ∀ {a i}, Requests C R a i → value S i sc ≤ exprPotential (S sc).w a
  keeps : ∀ e a, R e a → exprPotential (S sc).w a ≤ exprPotential (S sc).w e
  callValue : ∀ g, (S sc).w.call g ≤ (S sc).w.call callValueName

private theorem leading_fits [FreshNames] (A : Admissible K u) (O : Outputs K u C R)
    (sc : ElabScope) : Fits C R (leadingScheme K u) sc where
  pays := raised_pays (A.low sc)
  asks r := by
    have free (f) (h : Written f) : charge K 1 (u sc) f = 0 :=
      (if_neg (A.unwritten f h)).trans (A.free sc f h)
    have := TryPushCodings.requests_le (TryPushCodings.count_conditions free)
      (fun e a h => O.leading e a h sc) r
    refine Nat.le_trans (Nat.le_of_eq ?_) this
    exact (plain_free (requests_plain r)).trans (value_count (fun sc => charge K 1 (u sc)) _ sc)
  keeps e a h := O.leading e a h sc
  callValue g := raised_declared A.callValue (A.low sc g)

private theorem payment_fits [FreshNames] (A : Admissible K u) (O : Outputs K u C R)
    (sc : ElabScope) : Fits C R (paymentScheme K) sc where
  pays := raised_pays fun f => (charges_low (sc := sc) f).2
  asks r := by
    have literal : charge K 3 (sliced hoistWeights.call) bytesLitName = 0 :=
      (if_neg (A.unwritten _ (.fixed (by decide)))).trans (by decide)
    have := StatementLexLift.stays_nat_iff.mp
      (LoopPaymentCharges.requests_stays (sc := sc) (sc' := sc) literal O.payment r)
    refine Nat.le_trans (Nat.le_of_eq ?_) this
    exact (plain_free (requests_plain r)).trans (congrFun (congrFun (value_payment _) _) sc)
  keeps := O.payment
  callValue g := raised_declared A.callValue (charges_low (sc := sc) g).2

/-! ## The comparisons of one component -/

section Component
variable [FreshNames] {S : ElabScope → Scheme} (F : Fits C R S sc)
include F

private theorem operand_le {e : RawExpr} (h : Operand args e) :
    exprPotential (S sc).w e ≤ value S (.hoist (.call f args)) sc := by
  refine Nat.le_trans ?_ (Nat.le_add_left _ _)
  rcases h with h | ⟨z, rfl⟩
  · exact argument_le _ h
  · rw [exprPotential, (F.pays "").light.atom]; exact Nat.zero_le _

/-- A statement without a loop, a call of its own or a block costs its expressions. -/
private theorem leaf_le {s : RawStmt} {n : Nat} (loops : stmtCount s = 0) (none : roots s = [])
    (blocks : s.blocks = []) (all : ∀ e ∈ s.exprs, exprPotential (S sc).w e ≤ n) :
    value S (.stmt s) sc ≤ n := by
  rw [statement_le_iff, RawStmt.flatMapDeep_eq, none, blocks, loops, Nat.mul_zero, Nat.add_zero,
    peak_le, blocks]
  exact ⟨⟨all, nofun⟩, Nat.zero_le _⟩

private theorem asks_le {a : RawExpr} (ha : a ∈ args) (r : Requests C R a i) :
    value S i sc ≤ value S (.hoist (.call f args)) sc :=
  Nat.le_trans (F.asks r) (operand_le F (.inl ha))

private theorem base_le {b : RawExpr} : exprPotential (S sc).w b ≤
    value S (.hoist (.call callValueName [.field b "push"])) sc :=
  Nat.le_trans (Nat.le_add_left _ _) (operand_le F (.inl (.head _)))

private theorem result_le {args' res w targets ctor rn sf} (enter : (S sc).head f ≤ (S sc).w.call f)
    (prepared : Prepared R args args') :
    value S (.callRet f args' res w targets ctor rn sf) sc ≤ value S (.hoist (.call f args)) sc := by
  refine Nat.add_le_add enter (potentials_le _ _ _ fun b hb => ?_)
  rcases prepared b hb with hb | ⟨a, ha, ⟨x, rfl⟩ | h⟩
  · exact argument_le _ hb
  · rw [exprPotential, (F.pays "").light.atom]; exact Nat.zero_le _
  · exact Nat.le_trans (F.keeps _ _ h) (argument_le _ ha)

private theorem capture_low {s : RawStmt} (h : Capture (Operand args) s) :
    value S (.stmt s) sc ≤ value S (.hoist (.call f args)) sc :=
  Nat.le_trans (capture_le (F.pays "").light h) (Nat.le_add_left _ _)

private theorem write_le {values : List RawExpr} {x : String} {s : RawStmt}
    (hv : ∀ a ∈ values, Operand args a) (hs : s ∈ writes C f values x) :
    value S (.stmt s) sc ≤ value S (.hoist (.call f args)) sc := by
  simp only [writes, List.mem_cons, List.mem_map] at hs
  rcases hs with rfl | ⟨⟨m, a⟩, hm, rfl⟩
  · exact leaf_le F rfl rfl rfl nofun
  have := operand_le (f := f) F (hv a (List.of_mem_zip hm).2)
  refine leaf_le F rfl rfl rfl (List.forall_mem_cons.mpr ⟨?_, List.forall_mem_singleton.mpr this⟩)
  simp [exprPotential, (F.pays "").light.atom]

private theorem tree_le {tag : RawExpr} {dst : String} {as : List RawExpr}
    {cands : List (String × Nat)} (enter : (S sc).head f ≤ (S sc).w.call f)
    (ht : Operand args tag) (names : DispatchNames as) (known : ∀ c ∈ cands, Declared sc c.1)
    {fail : RawStmt} (hf : fail = .revert ∨ fail = panicRevert) :
    value S (.stmt (memoryChain tag dst as fail cands)) sc ≤ value S (.hoist (.call f args)) sc :=
  memoryChain_le (F.pays f).light (operand_le F ht) names (fun g hg => Nat.le_trans
    ((F.pays f).call g hg) (Nat.le_trans enter (Nat.le_add_right _ _))) known hf

end Component

/-! ## The comparisons at the rank -/

section Rank
variable [FreshNames] (A : Admissible K u) (O : Outputs K u C R)
include A O

/-- Two components that do not rise and a last one that drops. -/
private theorem lowers
    (stays : ∀ {S}, Fits C R S sc → (Entry K u sc f → (S sc).head f ≤ (S sc).w.call f) →
      value S i sc ≤ value S (.hoist (.call f args)) sc)
    (drop : Lowers (refined C) sc f args i) : Lowers (rank K u C) sc f args i := by
  apply pays_iff.mp
  rcases Nat.lt_or_eq_of_le (stays (leading_fits A O sc) And.left) with a | a
  · exact .inl (pays_iff.mp (.inl a))
  rcases Nat.lt_or_eq_of_le (stays (payment_fits A O sc) And.right) with b | b
  · exact .inl (pays_iff.mp (.inr ⟨a, b⟩))
  · exact .inr ⟨Prod.ext a b, drop⟩

/-! ### Preparation -/

/-- The requests of the operand of a selected conversion. -/
theorem conversion {a : RawExpr} (enters : Enters sc f [a])
    (selected : (Conversion.select C sc f [a]).isSome = true) (r : Requests C R a i) :
    Lowers (rank K u C) sc f [a] i :=
  lowers A O (fun F _ => asks_le F (.head _) r)
    ((refined_tailBoundsV2 C).conversion _ _ _ _ enters selected (requests_mono O.within r))

/-- The requests of an argument of a call by name. -/
theorem argument {a : RawExpr} (d : Dispatched C sc f args) (ordinary : f ≠ callValueName)
    (ha : a ∈ args) (r : Requests C R a i) : Lowers (rank K u C) sc f args i :=
  lowers A O (fun F _ => asks_le F ha r)
    ((refined_tailBoundsV2 C).argument _ _ _ _ _ d ordinary ha (requests_mono O.within r))

/-- The late copy of a captured argument. -/
theorem lateCopy (T : RawTy) (y x : String) (d : Dispatched C sc f args)
    (ordinary : f ≠ callValueName) (order : C.evalOrder.binaryLeftToRight = true)
    (known : f = "constructor" ∨ sc.funs.any (·.1 == f) = true) :
    Lowers (rank K u C) sc f args (.stmt (.declMemory T y (some (.name x)))) :=
  lowers A O (fun F _ => capture_low F ⟨_, T, y, .inr ⟨x, rfl⟩, .inr (.inl rfl)⟩)
    ((refined_tailBoundsV2 C).lateCopy _ _ _ T y x d ordinary order known)

/-- **The result of a function value**, which enters the `.callRet` of `f`. -/
theorem valueResult {h : RawExpr} {rest : List RawExpr} (x : Var × PrimTy) (w : Nat)
    (v : ValueCall C sc f args h rest) (enter : Entry K u sc f) :
    Lowers (rank K u C) sc f args (.callRet f args (some x) w false false true false) :=
  lowers A O (fun F head => result_le F (head enter) fun _ hb => .inl hb)
    ((refined_tailBoundsV2 C).valueResult _ _ _ _ _ x w v)

/-- The requests of the base of `b.push()`. -/
theorem base {b : RawExpr} (d : Dispatched C sc callValueName [.field b "push"])
    (r : Requests C R b i) : Lowers (rank K u C) sc callValueName [.field b "push"] i :=
  lowers A O (fun F _ => Nat.le_trans (F.asks r) (base_le F))
    ((refined_tailBoundsV2 C).base _ _ _ d (requests_mono O.within r))

/-! ### Struct literals, push and dispatch -/

/-- The capture of a member, in source order. -/
theorem structCapture {m : (Name × Ty) × RawExpr} {n : Name} (y : String)
    (literal : Literal C sc f args) (order : C.evalOrder.binaryLeftToRight = true)
    (name : C.structName? f = some n) (member : m ∈ (C.structFields f).zip args) :
    Lowers (rank K u C) sc f args (.stmt (capture n m y)) :=
  lowers A O (fun F _ => capture_low F (by
      unfold StructLiterals.capture
      split <;> exact ⟨_, _, y, .inl (List.of_mem_zip member).2, by simp⟩))
    ((refined_tailBoundsV2 C).structCapture _ _ _ _ _ y literal order name member)

/-- The allocation and the member writes, in both evaluation orders. -/
theorem structWrite {values : List RawExpr} {x : String} {s : RawStmt}
    (literal : Literal C sc f args)
    (order : C.evalOrder.binaryLeftToRight = false ∧ values = args ∨
      C.evalOrder.binaryLeftToRight = true ∧ ∃ ys : List String, values = ys.map .name)
    (member : s ∈ writes C f values x) : Lowers (rank K u C) sc f args (.stmt s) :=
  lowers A O (fun F _ => write_le F (fun a ha => order.elim (fun h => .inl (h.2 ▸ ha))
      fun ⟨_, ys, e⟩ => by
        obtain ⟨y, _, rfl⟩ := List.mem_map.mp (e ▸ ha); exact .inr ⟨y, rfl⟩) member)
    ((refined_tailBoundsV2 C).structWrite _ _ _ _ _ _ literal order member)

/-- The storage alias at the hoisted base of `b.push()`. -/
theorem push {b b' : RawExpr} (T : RawTy) (x : String)
    (d : Dispatched C sc callValueName [.field b "push"]) (output : R b b') :
    Lowers (rank K u C) sc callValueName [.field b "push"] (.stmt (.declStoragePush T x b')) :=
  lowers A O (fun F _ => leaf_le F rfl rfl rfl (List.forall_mem_singleton.mpr
      (Nat.le_trans (F.keeps _ _ output) (base_le F))))
    ((refined_tailBoundsV2 C).push _ _ _ T x d (O.within _ _ output))

/-- The redirect of `#callValue(g, …)` to a declared `g`. It asks no `Entry`. -/
theorem redirect {g : String} {rest : List RawExpr}
    (d : Dispatched C sc callValueName (.name g :: rest)) (known : Declared sc g) :
    Lowers (rank K u C) sc callValueName (.name g :: rest) (.hoist (.call g rest)) :=
  lowers A O (fun F _ => declared_hoist (F.callValue g))
    ((refined_tailBoundsV2 C).redirect _ _ _ d known)

/-- The captures and the destination of a memory dispatch. -/
theorem dispatchCapture {h e : RawExpr} {rest : List RawExpr} {T : RawTy} {y : String}
    {s : RawStmt} (v : ValueCall C sc f args h rest) (he : e = h ∨ e ∈ rest ∨ ∃ z, e = .name z)
    (hs : s ∈ [.decl T y (some e), .declMemory T y (some e), .declStorage T y (some e),
      .declMemory T y none]) : Lowers (rank K u C) sc f args (.stmt s) :=
  lowers A O (fun F _ => by
      have held := callee_operand v he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl
      iterate 3 exact capture_low F ⟨e, T, y, held, by simp⟩
      exact leaf_le F rfl rfl rfl nofun)
    ((refined_tailBoundsV2 C).dispatchCapture _ _ _ _ _ v _ _ _ _ he hs)

/-- **The tests of a memory dispatch**, with either failure statement. The candidates are paid by
the call of `f`, so this asks the same `Entry` as the result. -/
theorem dispatchTree {h tag : RawExpr} {rest : List RawExpr} (dst : String) {ys : List String}
    {cands : List (String × Nat)} (v : ValueCall C sc f args h rest)
    (ht : tag = h ∨ tag ∈ rest ∨ ∃ t, tag = .name t) (length : ys.length = rest.length)
    (size : cands.length ≤ C.funs.length) (known : ∀ c ∈ cands, Declared sc c.1)
    (enter : Entry K u sc f) :
    Lowers (rank K u C) sc f args (.stmt (memoryChain tag dst (ys.map .name)
      (if sc.selfFrame || sc.retainFailureData then panicRevert else .revert) cands)) :=
  lowers A O (fun F head => tree_le F (head enter) (callee_operand v ht)
      (fun a ha => have ⟨y, _, e⟩ := List.mem_map.mp ha; ⟨y, e.symm⟩) known (by split <;> simp))
    ((refined_tailBoundsV2 C).dispatchTree _ _ _ _ _ v _ dst _ _ ht length size known)

/-! ### The declared result -/

/-- **The result of a declared call on its prepared arguments**, which enters the `.callRet` of
`f`. The guards are those of `TailDeclaredReached.Bounds.declaredResult`; the proof does not use
`Aligned`. -/
theorem declaredResult {args' : List RawExpr} (res : Option (Var × PrimTy)) (w : Nat)
    (resNew : Bool) (d : Dispatched C sc f args) (ordinary : f ≠ callValueName)
    (declared : Declared sc f) (_ : Aligned R args args') (prepared : Prepared R args args')
    (length : args'.length ≤ args.length)
    (shape : res.isSome = true ∧ resNew = true ∨ res = none ∧ w = 256 ∧ resNew = false)
    (enter : Entry K u sc f) :
    Lowers (rank K u C) sc f args (.callRet f args' res w false false resNew false) :=
  lowers A O (fun F head => result_le F (head enter) prepared)
    ((refined_tailBoundsV2 C).declaredResult _ _ _ _ _ _ _ d ordinary declared
      (prepared_mono O.within prepared) length shape)

/-! ### Together -/

/-- **`TailAlignedRoute.AlignedTailBounds` at the rank**, if `Entry` holds at the calls of a
function value and at the declared calls. -/
theorem alignedTailBounds
    (value : ∀ sc f args h rest, ValueCall C sc f args h rest → Entry K u sc f)
    (declared : ∀ sc f args, Dispatched C sc f args → f ≠ callValueName → Declared sc f →
      Entry K u sc f) : TailAlignedRoute.AlignedTailBounds C R (rank K u C) := by
  intro sc f args i r placed
  cases r with
  | conversion e s r => exact conversion A O e s r
  | argument d n m r => exact argument A O d n m r
  | lateCopy T y x d n o k => exact lateCopy A O T y x d n o k
  | declaredResult d n k a l s =>
    exact declaredResult A O _ _ _ d n k placed a l s (declared _ _ _ d n k)
  | valueResult x w v => exact valueResult A O x w v (value _ _ _ _ _ v)
  | structCapture y l o n m => exact structCapture A O y l o n m
  | structWrite l o m => exact structWrite A O l o m
  | base d r => exact base A O d r
  | push T x d r => exact push A O T x d r
  | redirect d k => exact redirect A O d k
  | dispatchCapture v e m => exact dispatchCapture A O v e m
  | dispatchTree dst v t n c k => exact dispatchTree A O dst v t n c k (value _ _ _ _ _ v)

end Rank

/-! ## The premises on the outputs -/

/-- **`Outputs` at every measured knot**, if hoisting does not raise `hoistLoops` there (`out`, not
proved here). -/
theorem outputs [FreshNames] {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))] (μ : Call → ElabScope → α) (C : Contract)
    (A : Admissible K u) (out : HoistBuiltinDecreases.OutputsWithin
      (fun e a => LoopPayment.hoistLoops a ≤ LoopPayment.hoistLoops e) (knotWith μ C)) :
    ∃ R, HoistBuiltinDecreases.OutputsWithin R (knotWith μ C) ∧ Outputs K u C R := by
  have written {f} (h : OutputCodings.Silent f) : Written f :=
    h.elim (fun h => .primitive (.inr (.inl h))) fun h => h.elim
      (fun h => .fixed (h ▸ by decide)) fun h => .primitive (.inl h)
  have silent (r c f) (h : OutputCodings.Silent f) : charge K r c f = c f :=
    if_neg (A.unwritten f (written h))
  have a := SliceCodings.outputsWithin_count μ C (w := fun sc => charge K 1 (u sc))
    fun sc f h => (silent 1 _ f h).trans (A.free sc f (written h))
  have b := OutputsPaymentCharges.outputsWithin_cost (u := charge K 3 (sliced hoistWeights.call))
    (fun f h => (silent 3 _ f h).trans (OutputsPaymentCharges.sliced_silent f h))
    (fun f => Nat.le_trans (OutputsPaymentCharges.sliced_landed f) (charge_le _ f).1) out
  exact ⟨fun e a => ((∀ sc, count (charge K 1 (u sc)) a ≤ count (charge K 1 (u sc)) e) ∧
      Within C e a) ∧ cost (charge K 3 (sliced hoistWeights.call)) a ≤
        cost (charge K 3 (sliced hoistWeights.call)) e,
    fun e sc v run => ⟨a e sc v run, b e sc v run⟩,
    ⟨fun _ _ h => h.1.1, fun _ _ h => h.2, fun _ _ h => h.1.2⟩⟩

/-! ## `Entry` is needed -/

/-- **A result request on the source arguments lowers the rank only under `Entry`.** -/
theorem entry_of_result {res : Option (Var × PrimTy)} {w : Nat} {t c₀ rn sf : Bool}
    (low : Lowers (rank K u C) sc f args (.callRet f args res w t c₀ rn sf)) : Entry K u sc f := by
  have a := (raised_enter (K := K) (r := 1) (u := u) (p := .leading) (sc := sc) f).1
  have b := (raised_enter (K := K) (r := 3) (u := fun _ => sliced hoistWeights.call)
    (p := .payment) (sc := sc) f).1
  have not_lt {S : ElabScope → Scheme} (h : (S sc).w.call f ≤ (S sc).head f) :
      value S (.hoist (.call f args)) sc ≤ value S (.callRet f args res w t c₀ rn sf) sc :=
    Nat.add_le_add_right h _
  rcases pays_iff.mpr low with low | ⟨tie, _⟩
  · rcases pays_iff.mpr low with low | ⟨_, low⟩
    · exact absurd low (Nat.not_lt.mpr (not_lt a))
    · exact absurd low (Nat.not_lt.mpr (not_lt b))
  · exact ⟨hoist_callRet_iff.mp (Nat.le_of_eq (congrArg Prod.fst tie)),
      hoist_callRet_iff.mp (Nat.le_of_eq (congrArg Prod.snd tie))⟩

/-- A call `f()` of one of the two names below is a function call. -/
private theorem plain_call (hf : f = "sha256" ∨ f = "#foo") {funs : List (Name × FunDecl)}
    (later : (sc.funs.all (·.1 != f) && Conversion.earlierBuiltin f) = false) :
    Dispatched { vars := [], funs := funs } sc f [] := by
  have cast : castTy? f = none := by
    have first {p : String} (hp : 0 < p.endPos.byteIdx) (hne : f.get 0 ≠ p.get 0) :=
      prefix_first_ne_export f p hp hne
    rcases hf with rfl | rfl <;> unfold castTy? narrowTy? <;>
      rw [first (by decide) (by decide), first (by decide) (by decide)] <;> rfl
  have fields : (({ vars := [], funs := funs } : Contract).structFields f) = [] := rfl
  have shape : Conversion.dedicated f [] = false ∧ (RawExpr.call f []).bytesLit? = none ∧
      (f == "address") = false := by rcases hf with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
  exact ⟨⟨shape.1, shape.2.1, later⟩,
    by simp [Conversion.select, shape, later, cast, lookupBy], by simp [fields]⟩

/-- Neither name is `Callable`, and neither meets the other case of `entry_iff`. -/
private theorem no_entry (hf : f = "sha256" ∨ f = "#foo") : ¬ Entry Callable u sc f := by
  have out : f ≠ callValueName ∧ (f.get 0 = '#' ∨ byteBuiltin f = true) ∧
      sliced hoistWeights.call f = 0 := by rcases hf with rfl | rfl <;> decide
  rintro enter
  rcases entry_iff.mp enter with (eq | ⟨hash, plain, _⟩) | ⟨_, h⟩
  · exact out.1 eq
  · simp_all
  · omega

/-- **`declaredResult` fails at `Callable`** for a contract that declares a function `sha256`: the
result request of `sha256()`, under every guard of `declaredResult`. -/
theorem declaredResult_fails : ∃ (C : Contract) (sc : ElabScope),
    TailRequest C R sc "sha256" [] (.callRet "sha256" [] none 256 false false false false) ∧
    Aligned R [] [] ∧ ¬ Entry Callable u sc "sha256" ∧
    ¬ Lowers (rank Callable u C) sc "sha256" []
      (.callRet "sha256" [] none 256 false false false false) :=
  ⟨{ vars := [], funs := (LeadingCount.declares "sha256").funs }, LeadingCount.declares "sha256",
    .declaredResult (plain_call (.inl rfl) rfl) (by decide) rfl nofun (Nat.le_refl _)
      (.inr ⟨rfl, rfl, rfl⟩),
    .nil, no_entry (.inl rfl), fun low => no_entry (.inl rfl) (entry_of_result low)⟩

/-- **`valueResult` fails at `Callable`** for a function value with an internal name, `#foo`. -/
theorem valueResult_fails (x : Var × PrimTy) (w : Nat) : ∃ (C : Contract) (sc : ElabScope),
    TailRequest C R sc "#foo" [] (.callRet "#foo" [] (some x) w false false true false) ∧
    ¬ Entry Callable u sc "#foo" ∧
    ¬ Lowers (rank Callable u C) sc "#foo" []
      (.callRet "#foo" [] (some x) w false false true false) :=
  ⟨{ vars := [] }, { funs := [] },
    .valueResult x w ⟨plain_call (.inr rfl) rfl, .inr ⟨rfl, rfl, rfl⟩, fun _ _ => rfl⟩,
    no_entry (.inr rfl), fun low => no_entry (.inr rfl) (entry_of_result low)⟩

/-- An ordinary identifier is `Callable`. -/
private theorem run_callable : Callable "run" := by
  refine .inr ⟨by decide, by decide, fun h => ?_⟩
  have first {p : String} (hp : 0 < p.endPos.byteIdx) (hne : "run".get 0 ≠ p.get 0) :=
    prefix_first_ne_export "run" p hp hne
  have narrow : narrowTy? "run" = none := by
    unfold narrowTy?; rw [first (by decide) (by decide), first (by decide) (by decide)]; rfl
  have cast : castTy? "run" = none := by unfold castTy?; rw [narrow]; rfl
  have bytes : bytesTy? "run" = none := by unfold bytesTy?; rw [first (by decide) (by decide)]; rfl
  generalize eq : "run" = g at h
  cases h with
  | type p n =>
    have := congrArg String.data eq
    unfold tyName at this; split at this <;> cases p <;> simp [PrimTy.toStr, toString] at this
  | primitive h => subst eq; simp [cast, bytes] at h
  | fixed h => subst eq; exact absurd h (by decide)
  | bytePrefix n => have := congrArg String.data eq; simp at this
  | mark n => have := congrArg String.data eq; simp [abiBytesMark, toString] at this

/-- **`dispatchTree` fails at `Callable`** there too, with one candidate `run` in scope, at each
charge that is free on both names, such as `LeadingCount.lead`. -/
theorem dispatchTree_fails : ∃ (C : Contract) (sc : ElabScope) (s : RawStmt),
    s = memoryChain (.name "#foo") "x" [] .revert [("run", 1)] ∧
    TailRequest C R sc "#foo" [] (.stmt s) ∧ ¬ Entry Callable LeadingCount.lead sc "#foo" ∧
    ¬ Lowers (rank Callable LeadingCount.lead C) sc "#foo" [] (.stmt s) := by
  refine ⟨{ vars := [], funs := (LeadingCount.declares "run").funs }, LeadingCount.declares "run",
    _, rfl, .dispatchTree "x" (ys := []) (rest := []) (h := .name "#foo") ⟨plain_call (.inr rfl) rfl,
      .inr ⟨rfl, rfl, rfl⟩, fun g h => by cases h; rfl⟩ (.inl rfl) rfl (Nat.le_refl _) (by decide),
    no_entry (.inr rfl), fun low => ?_⟩
  have parent : value (leadingScheme Callable LeadingCount.lead) (.hoist (.call "#foo" []))
      (LeadingCount.declares "run") = 0 := by
    have out : ¬ Callable "#foo" := by
      rintro (h | ⟨h, _⟩)
      · exact absurd h (by decide)
      · exact h rfl
    show charge Callable 1 _ "#foo" + 0 = 0
    rw [charge, if_neg out]; decide
  have child : 1 ≤ value (leadingScheme Callable LeadingCount.lead)
      (.stmt (memoryChain (.name "#foo") "x" [] .revert [("run", 1)]))
      (LeadingCount.declares "run") := by
    refine Nat.le_trans ?_ (nested_le (s := memoryChain (.name "#foo") "x" [] .revert [("run", 1)])
      (t := .assign (.name "x") (.call "run" [])) (.head _) (.head _) rfl)
    refine Nat.le_trans ?_ (statement_call (f := "run") (as := []) (.tail _ (.head _)))
    show 1 ≤ charge Callable 1 _ "run" + 0
    rw [charge, if_pos run_callable]; omega
  rcases pays_iff.mpr low with low | ⟨tie, _⟩
  · rcases pays_iff.mpr low with low | ⟨tie, _⟩
    · exact absurd (Nat.lt_of_le_of_lt child low) (by omega)
    · omega
  · have := congrArg Prod.fst tie
    simp only at this; omega

/-- info: -/
#guard_msgs (whitespace := lax) in #print axioms alignedTailBounds
/-- info: -/
#guard_msgs (whitespace := lax) in #print axioms outputs
/-- info: -/
#guard_msgs (whitespace := lax) in #print axioms entry_of_result
/-- info: -/
#guard_msgs (whitespace := lax) in #print axioms declaredResult_fails
/-- info: -/
#guard_msgs (whitespace := lax) in #print axioms valueResult_fails
/-- info: -/
#guard_msgs (whitespace := lax) in #print axioms dispatchTree_fails

end Solidity.ElabKnotLaws.RankClosed.RaisedTail

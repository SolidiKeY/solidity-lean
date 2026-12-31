import Solidity.Correctness.Elab.KnotStable.RankClosed.DecodeDeclaredSlice
import Solidity.Correctness.Elab.KnotStable.RankClosed.RaisedEntry
import Solidity.Correctness.Elab.KnotStable.RankClosed.ReceiverPush
import Solidity.Correctness.Elab.KnotStable.RankClosed.SliceGeneratedReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementCasesV2
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementMemoryInitGeneralOrder
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementSliceBaseGeneralOrder
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementStorageInitGeneralOrder

/-!
# Storage, memory and slice-base initializers, where a call and its head cost the same

The fields `declStorageInit`, `declMemoryInit` and `sliceBase` of `StatementCasesV2.StatementFamilies` at
`rank`: two components at `even`, for charges that meet `Charges`, before `refined C`. Assumed: `WithinV2`
at this rank, and that hoisted values raise neither charge nor the weight. The first two fields are for one
statement, scope and state. `final_charges` has `Charges` at `RaisedEntry.entry`, with `leadV2` for its
leading charge, if hoisted values do not cost more there. Still asked of each statement:
* `ExemptPay`: a declared function costs no more than a callee that is undeclared and in `Written` or is
  `#sliceV`. `quiet_pays` has it in some scopes; `exempt_rises` has a listed request that rises without it.
* `TieLe`: where both components tie, the prepared initializer weighs no more than the hoist of the
  source costs. `kept_tie` has it for an unchanged one that is no literal of bytes and no `address(…)`;
  passes that raise the weight are left open. `literal_rises` has a listed request that does not drop.

"Listed" is by the landed theorems; no run that makes these requests is shown.
**`Solidity.Goals.elabKernelTotal` is not proved here** and stays open.
-/
namespace Solidity.ElabKnotLaws.RankClosed.EntryStatementInit
open Semantics ElabV2 ElabV3 ElabAgree DispatchReserve
open RankPotential hiding roots charge
open FreshCallValue (refined)
open DecodeLexLift (Undeclared)
open ElabAgree.StmtDecreases (Prepared Left)
open ElabAgree.StmtArmConditional (StmtSelectedDecreasesAt)
open ElabAgree.HoistCallTailDecreases (Requests Generated Callee)
open TryPushCodings (Written)
open RaisedEntry (Raised)
open LoopCodings (most peak)
open StatementLexLift (rel_iff)
open StatementMemoryInitGeneralOrder (InitializerBounds MemoryCallBounds)
open CallArm (Operand)

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {c : ElabScope → String → Nat} {p : Part}
  {sc : ElabScope} {e r : RawExpr} {f : String} {as : List RawExpr} {i : Call}
  {d : RawTy → String → Option RawExpr → RawStmt}

/-! ## The scheme and its conditions -/

/-- **The scheme**: `c`, for a call and for a head alike. -/
abbrev even (c : ElabScope → String → Nat) (p : Part) (sc : ElabScope) : Scheme :=
  scheme (c sc) (c sc) p

/-- The undeclared names that are not asked to pay. -/
def Exempt (sc : ElabScope) (f : String) : Prop :=
  Undeclared sc f ∧ (Written f ∨ f = sliceViewName)

/-- **What the comparisons use of the charges `c`** at a scope: the names that the passes write are
free, `#callValue` and the undeclared names but the `Exempt` ones cost at least what each declared
function does, and a hoisted value costs no more than its source. -/
structure Charges (R : RawExpr → RawExpr → Prop) (c : String → Nat) (p : Part) (sc : ElabScope) :
    Prop where
  free : ∀ f, Written f → c f = 0
  pays : ∀ f, f = callValueName ∨ Undeclared sc f → ¬ Exempt sc f →
    ∀ g, sc.funs.any (·.1 == g) = true → c g ≤ c f
  keep : ∀ e a, R e a → exprPotential (scheme c c p).w a ≤ exprPotential (scheme c c p).w e

/-- Declared functions cost no more than the `Exempt` callees that `r` leaves, at both `u` and `v`. -/
def ExemptPay (R : RawExpr → RawExpr → Prop) (u v : String → Nat) (sc : ElabScope) (r : RawExpr) :
    Prop := ∀ f as, Left R r (.call f as) → Exempt sc f → ∀ g, sc.funs.any (·.1 == g) = true →
  u g ≤ u f ∧ v g ≤ v f

/-! ## One component -/
section Component
private theorem declared_value (init : d = .declMemory ∨ d = .declStorage) (T : RawTy) (x : String)
    (e : RawExpr) : value (even c p) (.stmt (d T x (some e))) sc = exprPotential (even c p sc).w e := by
  rcases init with rfl | rfl <;> rw [value, Scheme.weight, RawStmt.flatMapDeep_eq] <;>
    simp [peak, RawStmt.exprs, RawStmt.blocks, roots, most, ElabLoopMeasure.stmtCount]

private theorem generated_roots {s : RawStmt} (h : Generated R e s) : s.flatMapDeep roots = [] := by
  cases h with
  | assign | opAssign => rw [RawStmt.flatMapDeep_eq]; rfl
  | _ =>
    rename_i hs
    simp only [HoistCallTailDecreases.powerBlock, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> simp [RawStmt.flatMapDeep_eq, RawStmt.blocks, roots]

/-- What a dispatch captures or tests is an argument of the call, or a name. -/
private theorem callee_operand {h a : RawExpr} {rest : List RawExpr} (callee : Callee sc f as h rest)
    (ha : a = h ∨ a ∈ rest ∨ ∃ z, a = .name z) : Operand as a := by
  rcases callee with ⟨_, rfl⟩ | ⟨_, rfl, rfl⟩
  · exact ha.elim (fun e => .inl (e ▸ .head _)) (Or.imp_left (.tail _))
  · exact ha.elim (fun e => .inr ⟨_, e⟩) id

private theorem operand_weight {a : RawExpr} (h : Operand as a) : weight C a ≤ weights C as + 1 := by
  rcases h with h | ⟨z, rfl⟩
  · exact Nat.le_succ_of_le (weight_le_weights h)
  · simp only [weight]; omega

/-- A request is a hoist, or a statement without a call statement. -/
private theorem request_shape (h : Requests C R e i) :
    (∃ a, i = .hoist a) ∨ ∃ s, i = .stmt s ∧ s.flatMapDeep roots = [] := by
  induction h with
  | call | named => exact .inl ⟨_, rfl⟩
  | operand _ _ ih => exact ih
  | generated g => exact .inr ⟨_, rfl, generated_roots g⟩

variable (A : Charges R (c sc) p sc)
include A

/-- **What hoisting `e` requests costs no more than `e`.** -/
theorem request_le (h : Requests C R e i) :
    value (even c p) i sc ≤ exprPotential (even c p sc).w e := by
  cases p with
  | payment =>
    have low := StatementLexLift.stays_nat_iff.mp (LoopPaymentCharges.requests_stays (sc := sc) (sc' := sc)
      (A.free _ (.fixed (by decide))) A.keep h)
    rcases request_shape h with ⟨a, rfl⟩ | ⟨s, rfl, none⟩
    · exact low
    · exact Nat.le_trans (Nat.le_of_eq (SliceGeneratedReserve.payment_eq none)) low
  | leading =>
    have low := TryPushCodings.requests_le (TryPushCodings.count_conditions A.free) A.keep h
    rcases request_shape h with ⟨a, rfl⟩ | ⟨s, rfl, none⟩
    · exact low
    · exact Nat.le_trans (Nat.le_of_eq (SliceGeneratedReserve.leading_eq none)) low

/-- The call that a prepared initializer leaves costs no more than the initializer. -/
private theorem left_le (h : R r (.call f as) ∨ Left R r (.call f as)) :
    exprPotential (even c p sc).w (.call f as) ≤ exprPotential (even c p sc).w r := by
  rcases h with out | ⟨_, out⟩ | absurd | ⟨g, args, as', rfl, same, prep, _⟩
  iterate 2 exact A.keep r _ out
  · cases absurd
  · cases same
    refine Nat.add_le_add_left (potentials_le _ _ _ fun b hb => ?_) _
    rcases prep b hb with hb | ⟨a, ha, ⟨z, rfl⟩ | out⟩
    · exact argument_le _ hb
    · rw [exprPotential, (scheme_light ..).atom]; exact Nat.zero_le _
    · exact Nat.le_trans (A.keep a b out) (argument_le _ ha)

/-- The passes do not raise what an initializer costs. -/
private theorem passes_le [FreshNames] (init : d = .declMemory ∨ d = .declStorage) {Γ : ECtx} {T : RawTy}
    {x : String} (prep : Prepared C sc Γ (d T x (some e)) (d T x (some r))) :
    exprPotential (even c p sc).w r ≤ exprPotential (even c p sc).w e := by
  cases p with
  | payment =>
    have low := PassPaymentCharges.prepared_peak ⟨fun f h _ => A.free f h⟩ prep
    rcases init with rfl | rfl <;> simpa [peak, RawStmt.exprs, most] using low
  | leading =>
    have low := PassCodings.prepared_peak (TryPushCodings.count_conditions A.free) prep
    rcases init with rfl | rfl <;> simpa [peak, RawStmt.exprs, most] using low

/-- **The chain of tests of a dispatch** costs no more than the call `f(as)`, if the declared
functions cost no more than `f`. -/
private theorem tree_le (pays : ∀ g, sc.funs.any (·.1 == g) = true → c sc g ≤ c sc f)
    {tag : RawExpr} {dst : String} {fail : RawStmt} {ys : List String} {cands : List (String × Nat)}
    (ht : Operand as tag) (scope : ∀ k ∈ cands, sc.funs.any (·.1 == k.1) = true)
    (hf : fail = .revert ∨ fail = CallArm.panicRevert) :
    value (even c p) (.stmt (CallArm.memoryChain tag dst (ys.map .name) fail cands)) sc ≤
      exprPotential (even c p sc).w (.call f as) := by
  have L : Light (even c p sc) := scheme_light ..
  have free (z : String) : exprPotential (even c p sc).w (.name z) = 0 := L.atom
  have tagged : exprPotential (even c p sc).w tag ≤ exprPotentials (even c p sc).w as := by
    rcases ht with ht | ⟨z, rfl⟩
    · exact argument_le _ ht
    · rw [free]; exact Nat.zero_le _
  have none : exprPotentials (even c p sc).w (ys.map .name) = 0 :=
    Nat.le_zero.mp <| potentials_le _ _ _ fun a ha => by
      obtain ⟨z, _, rfl⟩ := List.mem_map.mp ha; exact Nat.le_of_eq (free z)
  refine chain_le (S := even c p) (sc := sc) L
    (body := fun g => .assign (.name dst) (.call g (ys.map .name)))
    (Nat.le_trans tagged (Nat.le_add_left _ _)) cands
    (fun k hk => ⟨rfl, weight_le.mpr ⟨?_, Nat.zero_le _, nofun⟩⟩) (fail_le L ?_ hf)
  · have := pays _ (scope k hk)
    simp only [RawStmt.exprs, List.forall_mem_cons, exprPotential, L.atom, none, scheme_call]
    exact ⟨Nat.zero_le _, by omega, nofun⟩
  · rw [(scheme_call _).1, A.free _ (.fixed (by decide))]; exact Nat.zero_le _

end Component

/-- The rank: two components at `even`, then `refined C`. -/
abbrev rank (C : Contract) (cL cP : ElabScope → String → Nat) : Call → ElabScope → (Nat × Nat) × Nat :=
  StatementLexLift.pair (StatementLexLift.pair (value (even cL .leading)) (value (even cP .payment)))
    (refined C)

section Together
variable {cL cP : ElabScope → String → Nat}

/-- The request `i` costs no more than the expression `r`, in both components and in weight. -/
structure Low (C : Contract) (cL cP : ElabScope → String → Nat) (sc : ElabScope) (r : RawExpr)
    (i : Call) : Prop where
  leading : value (even cL .leading) i sc ≤ exprPotential (even cL .leading sc).w r
  payment : value (even cP .payment) i sc ≤ exprPotential (even cP .payment sc).w r
  cost : potential C i sc ≤ weight C r

private theorem argument_low {a : RawExpr} (h : a ∈ as) (l : Low C cL cP sc a i) :
    Low C cL cP sc (.call f as) i :=
  ⟨Nat.le_trans l.1 (Nat.le_trans (argument_le _ h) (Nat.le_add_left _ _)),
    Nat.le_trans l.2 (Nat.le_trans (argument_le _ h) (Nat.le_add_left _ _)),
    Nat.le_trans l.3 (argument_weight f h)⟩

/-- A declaration, for `s` of any of the three kinds, that captures an argument of a call or a name. -/
private theorem capture_low {T : RawTy} {y : String} {a : RawExpr} {s : RawStmt} (ha : Operand as a)
    (hs : s = .decl T y (some a) ∨ s = .declMemory T y (some a) ∨ s = .declStorage T y (some a)) :
    Low C cL cP sc (.call f as) (.stmt s) := by
  have free {c p} := Nat.le_trans (capture_le (S := even c p) (sc := sc) (scheme_light ..)
    ⟨a, T, y, ha, hs⟩) (Nat.le_add_left _ ((even c p sc).w.call f))
  refine ⟨free, free, ?_⟩
  have := unit_le_reserve (C := C) f as.length; have := sixteen_le_unit (C := C)
  have := hoistCost_le (C := C) a; have := operand_weight (C := C) ha
  rw [call_weight]
  rcases hs with rfl | rfl | rfl <;>
    · show 1 + max (max (hoistCost C a) 0) 0 ≤ _; omega

private theorem result_low {w : Nat} {t k rn sf : Bool} {res : Option (Var × PrimTy)} :
    Low C cL cP sc (.call f as) (.callRet f as res w t k rn sf) :=
  ⟨by simp only [value, exprPotential, scheme_call, Nat.le_refl],
    by simp only [value, exprPotential, scheme_call, Nat.le_refl],
    Nat.le_of_lt (ReceiverPush.callCost_lt_weight f as)⟩

/-- **Where `r` costs what `e` does in both components, `n` is at most what the hoist of `e` costs.**
The passes and the first hoist of a slice base lead from `e` to `r`; `n` is the weight of `r`. -/
def TieLe (C : Contract) (cL cP : ElabScope → String → Nat) (sc : ElabScope) (e r : RawExpr) (n : Nat) :=
  exprPotential (even cL .leading sc).w r = exprPotential (even cL .leading sc).w e →
    exprPotential (even cP .payment sc).w r = exprPotential (even cP .payment sc).w e → n ≤ hoistCost C e

/-- **A request that is `Low` at `r` is below the declaration of `e`**: a component drops, or both tie
and `refined C` drops strictly. -/
theorem low_drops (init : d = .declMemory ∨ d = .declStorage) (T : RawTy) (x : String)
    (first : exprPotential (even cL .leading sc).w r ≤ exprPotential (even cL .leading sc).w e)
    (second : exprPotential (even cP .payment sc).w r ≤ exprPotential (even cP .payment sc).w e)
    (last : TieLe C cL cP sc e r (potential C i sc))
    (leading : value (even cL .leading) i sc ≤ exprPotential (even cL .leading sc).w r)
    (payment : value (even cP .payment) i sc ≤ exprPotential (even cP .payment sc).w r) :
    WellFoundedRelation.rel (rank C cL cP i sc) (rank C cL cP (.stmt (d T x (some e))) sc) := by
  have hL := declared_value (c := cL) (p := .leading) (sc := sc) init T x e
  have hP := declared_value (c := cP) (p := .payment) (sc := sc) init T x e
  refine rel_iff.mpr ?_
  rcases Nat.lt_or_eq_of_le (Nat.le_trans leading first) with drop | tieL
  · exact .first (rel_iff.mpr (.first (hL ▸ drop)))
  rcases Nat.lt_or_eq_of_le (Nat.le_trans payment second) with drop | tieP
  · exact .first (rel_iff.mpr (.inr ⟨hL ▸ tieL, hP ▸ drop⟩))
  have := last (by omega) (by omega)
  refine .inr ⟨Prod.ext (tieL.trans hL.symm) (tieP.trans hP.symm), ?_⟩
  rcases init with rfl | rfl <;> refine RefinedPotential.transfer_stmt rfl (Nat.lt_of_le_of_lt this ?_)
  all_goals show _ < 1 + max (max (hoistCost C e) 0) 0; omega

variable (AL : ∀ sc, Charges R (cL sc) .leading sc)
  (AP : ∀ sc, Charges R (cP sc) .payment sc) (keep : ∀ e a, R e a → Within C e a)
include AL AP keep

private theorem request_low (h : Requests C R r i) : Low C cL cP sc r i :=
  ⟨request_le (AL sc) h, request_le (AP sc) h, Nat.le_trans
    (ReceiverPush.request_cost (TailLexLift.requests_mono keep h)).1 (hoistCost_le r)⟩

private theorem left_low (h : R r (.call f as) ∨ Left R r (.call f as))
    (l : Low C cL cP sc (.call f as) i) : Low C cL cP sc r i := by
  refine ⟨Nat.le_trans l.1 (left_le (AL sc) h), Nat.le_trans l.2 (left_le (AP sc) h),
    Nat.le_trans l.3 ?_⟩
  rcases h with out | ⟨_, out⟩ | absurd | ⟨g, args, as', rfl, same, prep, len⟩
  iterate 2 exact keep _ _ out
  · cases absurd
  · cases same
    have := ReceiverPush.prepared_weights (C := C) (TailLexLift.prepared_mono keep prep)
    have : callReserve C f as.length ≤ callReserve C f args.length := by
      unfold callReserve; split <;> omega
    rw [call_weight, call_weight]; omega

/-- **The array size, the whole hoist, the arguments and the late copy** are `Low`. -/
theorem initializer_low {P : Call → Prop} (h : ∀ i, Low C cL cP sc r i → P i) :
    InitializerBounds C R sc r P where
  size U n eq i q := by
    have ⟨a, b, k⟩ := request_low (sc := sc) AL AP keep q
    subst eq; refine h i ⟨?_, ?_, ?_⟩ <;> simp only [exprPotential, weight] <;> omega
  whole _ i q := h i (request_low AL AP keep q)
  argument _ _ eq _ _ ha i q := h i (eq ▸ argument_low ha (request_low AL AP keep q))
  lateCopy _ _ eq _ _ _ _ _ z := h _ (eq ▸ capture_low (.inr ⟨z, rfl⟩) (.inr (.inl rfl)))

/-- **The result call and every statement of its dispatch** are `Low`: the call and its alias, the
captures, and the chain of tests on the declared candidates. -/
theorem called_low [FreshNames] {P : Call → Prop} (h : ∀ i, Low C cL cP sc r i → P i)
    (exempt : ExemptPay R (cL sc) (cP sc) sc r) (left : Left R r (.call f as)) :
    MemoryCallBounds C sc f as P := by
  have low {i} (l : Low C cL cP sc (.call f as) i) := h i (left_low AL AP keep (.inr left) l)
  refine ⟨fun _ _ _ _ => low result_low, fun _ _ callee T y a s ha hs => ?_,
    fun _ _ callee tag dst fail ys cands ht _ room scope hf => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with hs | hs | hs | rfl
    iterate 3 exact low (capture_low (T := T) (y := y) (callee_operand callee ha) (by simp [hs]))
    have free {c p n} : value (even c p) (.stmt (.declMemory T y none)) sc ≤ n :=
      Fits.value ⟨rfl, weight_le.mpr ⟨nofun, Nat.zero_le _, nofun⟩⟩
    exact low ⟨free, free, weight_pos (C := C) _⟩
  · have pays {c : ElabScope → String → Nat} {p} (A : Charges R (c sc) p sc) (h : ¬ Exempt sc f) :=
      A.pays f (callee.imp And.left And.left) h
    have pays (g) (hg : sc.funs.any (·.1 == g) = true) : cL sc g ≤ cL sc f ∧ cP sc g ≤ cP sc f :=
      Classical.byCases (exempt f as left · g hg) fun h => ⟨pays (AL sc) h g hg, pays (AP sc) h g hg⟩
    have operand := callee_operand callee ht
    have hf : fail = .revert ∨ fail = CallArm.panicRevert := by simpa [CallArm.panicRevert] using hf
    refine low ⟨tree_le (AL sc) (pays · · |>.1) operand scope hf,
      tree_le (AP sc) (pays · · |>.2) operand scope hf, ?_⟩
    have := tree_cost (C := C) (sc := sc) (tag := tag) (dst := dst) hf (names_weights ys) cands scope
    have := unit_le_reserve (C := C) f as.length; have := operand_weight (C := C) operand
    show stmtCost C sc _ ≤ _
    rw [call_weight]; unfold unit at *; omega

variable [FreshNames] (out : AnyHoistV2.WithinV2 C R (rank C cL cP))
include out

/-- **`T memory x = e;`**, of any type but `#sliceBase`, at one scope. -/
theorem declMemoryInit (T : RawTy) (x : String) (e : RawExpr) (guard : T ≠ .named "#sliceBase")
    (sc st memo)
    (site : ∀ Γ r, Prepared C sc Γ (.declMemory T x (some e)) (.declMemory T x (some r)) →
      ExemptPay R (cL sc) (cP sc) sc r ∧ TieLe C cL cP sc e r (weight C r)) :
    StmtSelectedDecreasesAt C (rank C cL cP) (.declMemory T x (some e)) sc st memo := by
  have low {Γ r} (prep : Prepared C sc Γ (.declMemory T x (some e)) (.declMemory T x (some r)))
      (i) (l : Low C cL cP sc r i) := low_drops (.inl rfl) T x (passes_le (AL sc) (.inl rfl) prep)
    (passes_le (AP sc) (.inl rfl) prep)
    (fun a b => Nat.le_trans l.cost ((site Γ r prep).2 a b)) l.leading l.payment
  exact StatementMemoryInitGeneralOrder.declMemoryInit out T x e guard sc st memo
    (fun _ _ prep => initializer_low AL AP keep (low prep))
    fun Γ r prep _ _ => called_low AL AP keep (low prep) (site Γ r prep).1

/-- **`T storage x = e;`** at one scope. It writes no dispatch, so no `Exempt` name is asked to pay. -/
theorem declStorageInit (T : RawTy) (x : String) (e : RawExpr) (sc st memo)
    (tie : ∀ Γ r, Prepared C sc Γ (.declStorage T x (some e)) (.declStorage T x (some r)) →
      TieLe C cL cP sc e r (weight C r)) :
    StmtSelectedDecreasesAt C (rank C cL cP) (.declStorage T x (some e)) sc st memo := by
  have low {Γ r} (prep : Prepared C sc Γ (.declStorage T x (some e)) (.declStorage T x (some r)))
      {i} (l : Low C cL cP sc r i) := low_drops (.inr rfl) T x (passes_le (AL sc) (.inr rfl) prep)
    (passes_le (AP sc) (.inr rfl) prep)
    (fun a b => Nat.le_trans l.cost (tie Γ r prep a b)) l.leading l.payment
  refine StatementStorageInitGeneralOrder.declStorageInit out T x e sc st memo
    (fun _ prep _ _ q => low prep (request_low AL AP keep q))
    (fun _ _ prep _ _ ha _ q => low prep (argument_low ha (request_low AL AP keep q)))
    (fun _ _ prep _ _ _ _ z => low prep (capture_low (.inr ⟨z, rfl⟩) (.inr (.inl rfl))))
    fun r prep f args call _ _ _ _ _ => low prep (left_low AL AP keep ?_ result_low)
  cases call with
  | ordinary _ out => exact .inl out
  | retained _ _ prepared len => exact .inr (.inr (.inr ⟨_, _, _, rfl, rfl, prepared, len⟩))

/-- **The field `sliceBase`**: the first hoist, without a further condition, and the memory
declaration at the resolved type. -/
theorem sliceBase
    (site : ∀ e sc (Γ : ECtx) b, R e b → ∀ E (path : MPath C Γ.toNCtx.ctx (.ref (.array E))),
      synth C Γ.toNCtx b = .ok (.mpath (.ref (.array E)) path) → ∀ x r,
      Prepared C sc Γ (.declMemory (.array (rawTyW (exprShape C Γ b) E "[]")) x (some b))
        (.declMemory (.array (rawTyW (exprShape C Γ b) E "[]")) x (some r)) →
      ExemptPay R (cL sc) (cP sc) sc r ∧ TieLe C cL cP sc e r (weight C r)) :
    ∀ x e, StatementCasesV2.Always C (rank C cL cP) (.declMemory (.named "#sliceBase") x (some e)) := by
  refine StatementSliceBaseGeneralOrder.sliceBase out ⟨fun x e sc i q => ?_,
    fun x e sc Γ b related E path typed r prep => ?_⟩
  · exact low_drops (.inl rfl) _ x (Nat.le_refl _) (Nat.le_refl _) (fun _ _ =>
      (ReceiverPush.request_cost (TailLexLift.requests_mono keep q)).1)
      (request_le (AL sc) q) (request_le (AP sc) q)
  · have site := site e sc Γ b related E path typed x r prep
    have low (i) (l : Low C cL cP sc r i) := low_drops (.inl rfl) (.named "#sliceBase") x
      (Nat.le_trans (passes_le (AL sc) (.inl rfl) prep) ((AL sc).keep _ _ related))
      (Nat.le_trans (passes_le (AP sc) (.inl rfl) prep) ((AP sc).keep _ _ related))
      (fun a b => Nat.le_trans l.cost (site.2 a b)) l.leading l.payment
    have init := initializer_low AL AP keep low
    have called {f as} := called_low (f := f) (as := as) AL AP keep low site.1
    refine ⟨fun a reach i q => ?_, init.argument, init.lateCopy, fun f args left =>
      ⟨fun res w reached => ?_, fun h rest q T y a s ha hs _ => (called left).2 h rest q T y a s ha hs,
        fun h rest q tag dst fail ys cands ht len room hc hf _ =>
          (called left).3 h rest q tag dst fail ys cands ht len room hc hf⟩⟩
    · unfold StatementSliceBaseGeneralOrder.initializerHoist at reach
      split at reach
      · cases reach; exact init.size _ _ rfl i q
      · split at reach <;> cases reach
        exact init.whole (Bool.eq_false_iff.mpr ‹_›) i q
      · cases reach
        refine init.whole ?_ i q
        unfold StatementMemoryInitGeneralOrder.hoistsWhole; split <;> simp_all
    · rcases reached with same | ⟨_, same⟩ <;> cases same
      exact (called left).result none 256 rfl rfl

end Together

/-! ## At the reserved charges of the two decoders and of the payment -/
section Final
variable {cL cP : ElabScope → String → Nat}
/-- `leadV2`, at least one on `Raised`. -/
noncomputable abbrev leadingAt (sc : ElabScope) : String → Nat :=
  charge (Raised sc) 1 (DecodeDeclaredSlice.leadV2 sc)
/-- The landed payment charge, at least three on `Raised`. -/
noncomputable abbrev paymentAt (sc : ElabScope) : String → Nat :=
  charge (Raised sc) 3 (SlicePayment.sliced LoopPayment.hoistWeights.call)

private theorem final_free (h : Written f) : leadingAt sc f = 0 ∧ paymentAt sc f = 0 := by
  constructor <;> refine (if_neg (RaisedEntry.raised_written h)).trans ?_
  · have out := PassCodings.coding_unwritten h
    exact (DecodeDeclaredSlice.leadV2_other fun hf => out <| (by decide : ∀ g ∈ ["abi.decode",
      abiDecodeName, "#sliceDecode"], g ∈ CallCodings.coders) f hf).trans (LeadingCount.lead_other out)
  · by_cases lit : f = bytesLitName
    · subst lit; decide
    · exact PassPaymentCharges.sliced_free.free f h lit

/-- **Both charges meet the conditions** where hoisted values cost no more at `RaisedEntry.entry`, which
is `even` at them, with `leadV2` for its leading charge. -/
theorem final_charges (sc : ElabScope) :
    ((∀ e a, R e a → exprPotential (RaisedEntry.entry 1 DecodeDeclaredSlice.leadV2 .leading sc).w a ≤
        exprPotential (RaisedEntry.entry 1 DecodeDeclaredSlice.leadV2 .leading sc).w e) →
      Charges R (leadingAt sc) .leading sc) ∧
    ((∀ e a, R e a → exprPotential (RaisedEntry.payment sc).w a ≤
        exprPotential (RaisedEntry.payment sc).w e) → Charges R (paymentAt sc) .payment sc) := by
  have pays {u n} (low : ∀ g, u g ≤ n) (f) (hf : f = callValueName ∨ Undeclared sc f) (no : ¬ Exempt sc f)
      (g) (_ : sc.funs.any (·.1 == g) = true) : charge (Raised sc) n u g ≤ charge (Raised sc) n u f := by
    have := (charge_le (K := Raised sc) (r := n) u g).2; have := low g
    rw [show charge (Raised sc) n u f = max (u f) n from if_pos (hf.elim .inl fun h =>
      (RaisedEntry.raised_undeclared h).resolve_right fun k => no ⟨h, k⟩)]; omega
  exact ⟨(⟨fun _ h => (final_free h).1, (pays (DecodeDeclaredSlice.leadV2_le_one sc) · · · · ·), ·⟩),
    (⟨fun _ h => (final_free h).2, (pays (fun f => (charges_low (sc := sc) f).2) · · · · ·), ·⟩)⟩

/-- **`ExemptPay` holds for both charges** in a scope that declares no name of `Raised` and none of the five
listed names, whatever the initializer is. -/
theorem quiet_pays (quiet : ∀ g, sc.funs.any (·.1 == g) = true → ¬ Raised sc g ∧
      g ∉ ["abi.decode", abiDecodeName, "#sliceDecode", "#slice", "#sliceCopy"]) :
    ExemptPay R (leadingAt sc) (paymentAt sc) sc r := fun f as _ _ g hg => by
  obtain ⟨out, other⟩ := quiet g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at other
  constructor <;> refine Nat.le_trans (Nat.le_of_eq ((if_neg out).trans ?_)) (Nat.zero_le _)
  · exact (DecodeDeclaredSlice.leadV2_other (by simp [other])).trans (LeadingCount.lead_declared hg)
  · simp [SlicePayment.sliced, LoopPayment.hoistWeights, other]

/-- **`TieLe` holds where the passes keep an initializer** that is neither a literal of bytes nor a
call of `address`. -/
theorem kept_tie (literal : e.bytesLit? = none) (address : ∀ as, e ≠ .call "address" as) :
    TieLe C cL cP sc e e (weight C e) := fun _ _ => by
  unfold hoistCost
  split
  · rename_i f as
    exact Nat.le_of_eq (if_neg (by rintro (rfl | h) <;> simp_all)).symm
  · exact Nat.le_refl _

private theorem zero {n} (h : c sc f = 0) (T : RawTy) (x : String) :
    ¬ n < value (even c p) (.stmt (.declMemory T x (some (.call f [])))) sc := by
  rw [declared_value (.inl rfl), exprPotential, (scheme_call _).1, h]; exact Nat.not_lt_zero _

/-- **The dispatch of an `Exempt` name can rise.** For `T memory x = f();` with `f` undeclared and in
`Written`, such as `bool8`, the listed chain of tests costs more than the statement where `sc` declares a
function `#sliceCopy`, whatever `q` is: the leading component does not drop and the payment rises. -/
theorem exempt_rises (written : Written f) (undeclared : Undeclared sc f)
    (declared : sc.funs.any (·.1 == "#sliceCopy") = true) (room : 0 < C.funs.length) (T : RawTy)
    (x : String) (q : Call → ElabScope → Nat) :
    let rank := StatementLexLift.pair (StatementLexLift.pair
      (value (even leadingAt .leading)) (value (even paymentAt .payment))) q
    Left R (.call f []) (.call f []) ∧ ¬ MemoryCallBounds C sc f [] fun i =>
      WellFoundedRelation.rel (rank i sc) (rank (.stmt (.declMemory T x (some (.call f [])))) sc) := by
  refine ⟨.inr (.inr ⟨_, [], [], rfl, rfl, nofun, Nat.le_refl _⟩), fun bounds => ?_⟩
  have low := bounds.tree (.name f) [] (.inr ⟨undeclared, rfl, rfl⟩) (.name f) x .revert []
    [("#sliceCopy", 0)] (.inl rfl) rfl room (by simpa using declared) (.head _)
  have ⟨freeL, freeP⟩ := final_free (sc := sc) written
  have high : 0 < value (even paymentAt .payment)
      (.stmt (CallArm.memoryChain (.name f) x [] .revert [("#sliceCopy", 0)])) sc := by
    refine Nat.lt_of_lt_of_le ?_ (nested_le (S := even (paymentAt) .payment) (sc := sc) (sc' := sc)
      (t := .assign (.name x) (.call "#sliceCopy" [])) (b := [_]) (.head _) (.head _) rfl)
    refine Nat.lt_of_lt_of_le ?_ (statement_call (f := "#sliceCopy") (as := []) (.tail _ (.head _)))
    exact Nat.lt_of_lt_of_le (by decide) (Nat.le_trans (charge_le _ _).1 (Nat.le_add_right _ _))
  rcases rel_iff.mp low with low | ⟨same, _⟩
  · exact (rel_iff.mp low).elim (zero freeL T x) (zero freeP T x ·.2)
  · exact zero freeP T x (Nat.lt_of_lt_of_eq high (congrArg Prod.snd same))

/-- **The strict drop is missing where a prepared memory initializer is `hex""`**, in every scope that
does not declare `#bytes`: the result request that `StatementMemoryInitGeneralOrder.declMemoryInit` lists
for the literal itself ties in both components and costs more than the statement in `refined C`. -/
theorem literal_rises (freeL : cL sc bytesLitName = 0) (freeP : cP sc bytesLitName = 0)
    (undeclared : Undeclared sc bytesLitName) (T : RawTy) (x : String) :
    Left R (.bytesLit []) (.call bytesLitName []) ∧ ¬ MemoryCallBounds C sc bytesLitName [] fun i =>
      WellFoundedRelation.rel (rank C cL cP i sc)
        (rank C cL cP (.stmt (.declMemory T x (some (.bytesLit [])))) sc) := by
  refine ⟨.inr (.inr ⟨_, [], [], rfl, rfl, nofun, Nat.le_refl _⟩), fun bounds => ?_⟩
  rcases rel_iff.mp (bounds.result none 256 rfl rfl) with low | ⟨_, low⟩
  · exact (rel_iff.mp low).elim (zero freeL T x) (zero freeP T x ·.2)
  · have no : sc.funs.any (·.1 == bytesLitName) = false := by simpa using undeclared
    have parent : refined C (.stmt (.declMemory T x (some (.bytesLit [])))) sc = 4 * (1 + 8) := rfl
    have child : refined C (.callRet bytesLitName [] none 256 false false false false) sc =
        4 * (weight C (.call bytesLitName []) - 1) :=
      congrArg (4 * ·) (if_neg (by simp [no]))
    have := unit_le_reserve (C := C) bytesLitName 0; have := sixteen_le_unit (C := C)
    rw [parent, child, call_weight] at low
    simp only [List.length_nil, weights] at low; omega

end Final

/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementInit.declMemoryInit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms declMemoryInit
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementInit.declStorageInit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms declStorageInit
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementInit.sliceBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sliceBase
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementInit.final_charges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms final_charges
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementInit.quiet_pays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms quiet_pays
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementInit.kept_tie' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms kept_tie
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementInit.exempt_rises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms exempt_rises
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementInit.literal_rises' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms literal_rises

end Solidity.ElabKnotLaws.RankClosed.EntryStatementInit

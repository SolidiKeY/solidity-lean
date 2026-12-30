import Solidity.Correctness.Elab.KnotStable.RankClosed.DecodeDeclaredSlice
import Solidity.Correctness.Elab.KnotStable.RankClosed.DispatchReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.RefinedPotential
import Solidity.Correctness.Elab.KnotStable.RankClosed.SliceGeneratedReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementAssignGeneralOrder
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementOpAssignGeneralOrder
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementUncheckedPushGeneralOrder

/-!
# Assignments and push updates where a head costs what its call does

`rank c q` is the leading count, then the payment, then a last component `q`. Both schemes are `even`:
the head of a name costs what its call does, and the charges `c` may read the scope. `Suits` lists what
is used of `c`: names that the passes write are free, `#callValue` costs the most, and hoisted values
do not raise a charge. `reserved_suits` gives the first two at `leadV2` with reserve 1 and
`sliced hoistWeights.call` with reserve 3, for a reserve at any names that include `#callValue` and
none that the passes write. The third stays a hypothesis.

* **Neither charge rises** at a prepared initial value or right-hand side (`site_low`, with the call
  statements left by a call), at an operand (`requests_low`), at the rewritten assignment of a wrapping
  operator (`rewritten_low`) and at an unchecked push at every operator but `**` (`pushes_low`). A call of
  a name with no declaration also needs `Covers`: no function in scope costs more. It holds at each
  reserved name (`covers_reserved`), and without it a dispatch can rise (`covers_needed`).
* **The fields** `declInit`, `assign`, `opAssignOther`, `pushOpAssign` (not at `**`) and `pushIncDec`
  follow in the premises of the general orders, if `q` drops wherever both charges tie (`Last`).
* **At `q = refined C`** every site of a right-hand side drops if hoisting the prepared side does
  (`Room`) and it is no call of `address` or a byte literal: `declInit_refined`, `assign_refined`. For an
  assigned call of a declared function the arguments and the call drop without it (`declared_drops`).
* **`refined C` does not drop**, so the comparison is false, at the following sites:
  - hoisting `f(…)` whole at `z = f(…)`, with `f` declared (`declared_rises`, `assign_fails`);
  - the rewritten assignment of `u addW= v` at `int8` (`rewritten_fails`);
  - the push of an unchecked `b.push()++`, `b.push()--` or `b.push() op= k`, wherever the passes keep `b`
    (`pushIncDec_fails`, `pushOpAssign_fails`, `push_kept`);
  - a byte test that the passes make heavier (`declInit_fails`);
  - the call `address(y)` that `Left` leaves to a declaration (`address_rises`).

These refute premises of the general orders at this last component, not the fields themselves. No
final rank is chosen here, and `Solidity.Goals.elabKernelTotal` is not proved.
-/
namespace Solidity.ElabKnotLaws.RankClosed.EntryStatementWrites
open Semantics ElabV2 ElabV3 ElabAgree ElabAgree.CallDispatchConditional DispatchReserve
open ElabAgree.StmtDecreases (Prepared Passed Pushes Left Reaches Rewrites isCall stepOp CallBelow)
open HoistCallTailDecreases (Requests Output Callee)
open LoopCodings (most peak peak_le)
open TryPushCodings (Written)
open OutputCodings (count callWeights)
open LoopPayment (hoistWeights)
open SlicePayment (sliced)
open StatementLexLift (rel_iff)
open RankPotential (Within weight weights hoistCost stmtCost callCost potential charge_lt_stmtCost)
open FreshCallValue (refined)
open AnyHoistV2 (WithinV2)
open ElabNarrowBounds (obs_pure obs_any)
open StmtArmConditional (StmtSelectedDecreasesAt)

/-! ## The rank -/

/-- Charges for the two components, which may read the scope. -/
abbrev Charges := Part → ElabScope → String → Nat

/-- **The scheme of a component whose heads cost what its calls do.** -/
abbrev even (c : Charges) (p : Part) (sc : ElabScope) : Scheme := scheme (c p sc) (c p sc) p

/-- The common rank: the leading count, the payment, and a last component `q`. -/
abbrev rank (c : Charges) (q : Call → ElabScope → Nat) : Call → ElabScope → (Nat × Nat) × Nat :=
  StatementLexLift.pair (StatementLexLift.pair (value (even c .leading)) (value (even c .payment))) q

/-- **What the comparisons use of the charges**: the names that the passes write are free, no name
costs more than `#callValue`, and a hoisted value costs no more than its source. -/
structure Suits (R : RawExpr → RawExpr → Prop) (c : Charges) : Prop where
  written : ∀ p sc f, Written f → c p sc f = 0
  reserve : ∀ p sc f, c p sc f ≤ c p sc callValueName
  keep : ∀ p sc e a, R e a → exprPotential (even c p sc).w a ≤ exprPotential (even c p sc).w e

/-- The charges `u` with the reserves 1 and 3 at the names in `K sc`. -/
noncomputable def reserved (K : ElabScope → String → Prop) (u : Charges) : Charges
  | .leading, sc => charge (K sc) 1 (u .leading sc)
  | .payment, sc => charge (K sc) 3 (u .payment sc)

/-- The charges of the final rank, without a reserve. -/
def final : Charges
  | .leading => DecodeDeclaredSlice.leadV2
  | .payment => fun _ => sliced hoistWeights.call

/-- **The final charges meet the conditions** with a reserve at any names that include `#callValue` and
none that the passes write; that hoisted values keep them stays a hypothesis. -/
theorem reserved_suits {R : RawExpr → RawExpr → Prop} {K : ElabScope → String → Prop}
    (mem : ∀ sc, K sc callValueName) (out : ∀ sc f, Written f → ¬ K sc f)
    (keep : ∀ p sc e a, R e a → exprPotential (even (reserved K final) p sc).w a ≤
      exprPotential (even (reserved K final) p sc).w e) : Suits R (reserved K final) := by
  have low (sc f) : final .leading sc f ≤ 1 ∧ final .payment sc f ≤ 3 :=
    ⟨DecodeDeclaredSlice.leadV2_le_one sc f, (charges_low (sc := sc) f).2⟩
  refine ⟨fun p sc f h => ?_, fun p sc f => ?_, keep⟩
  · cases p <;> refine (if_neg (out sc f h)).trans ?_
    · exact (Classical.em (f = bytesLitName)).elim
        (fun eq => eq ▸ LoopPaymentCharges.charges_sliced.literal) (PassPaymentCharges.sliced_free.free f h)
    · have coder := PassCodings.coding_unwritten h
      exact (DecodeDeclaredSlice.leadV2_other fun three => coder <|
        (by decide : ∀ g ∈ ["abi.decode", abiDecodeName, "#sliceDecode"], g ∈ CallCodings.coders) f three).trans
        (LeadingCount.lead_other coder)
  · have := low sc f
    cases p <;> simp only [reserved] <;> rw [charge.eq_def _ _ _ callValueName, if_pos (mem sc)]
    · have := (charge_le (K := K sc) (r := 3) (final .payment sc) f).2; omega
    · have := (charge_le (K := K sc) (r := 1) (final .leading sc) f).2; omega

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {c : Charges} {q : Call → ElabScope → Nat}
  {sc : ElabScope} {s : RawStmt} {i : Call} {p : Part} {n : Nat}

local notation "cost" e:max => exprPotential (Scheme.w (even c p sc)) e

/-- What is left to the last component at `i`: a drop where both charges tie. -/
def Last (c : Charges) (q : Call → ElabScope → Nat) (sc : ElabScope) (s : RawStmt) (i : Call) : Prop :=
  (∀ p, value (even c p) i sc = value (even c p) (.stmt s) sc) → q i sc < q (.stmt s) sc

/-- **The comparison at the rank**: no charge rises, and the last component drops where both tie. -/
theorem falls (low : ∀ p, value (even c p) i sc ≤ value (even c p) (.stmt s) sc)
    (last : Last c q sc s i) :
    WellFoundedRelation.rel (rank c q i sc) (rank c q (.stmt s) sc) := by
  have a := low .leading; have b := low .payment
  refine rel_iff.mpr ?_
  by_cases tie : ∀ p, value (even c p) i sc = value (even c p) (.stmt s) sc
  · exact .of_stays (NestedOrdinaryOutside.stays_pair_iff.mpr (.inr ⟨a, b⟩)) (last tie)
  · refine .inl (rel_iff.mpr ?_)
    rcases Nat.lt_or_eq_of_le a with a | a
    · exact .inl a
    rcases Nat.lt_or_eq_of_le b with b | b
    · exact .inr ⟨a, b⟩
    · exact absurd (fun | .leading => a | .payment => b) tie

/-- Where neither charge drops and the last component does not, the comparison is false. -/
theorem not_falls (high : ∀ p, value (even c p) (.stmt s) sc ≤ value (even c p) i sc)
    (last : q (.stmt s) sc ≤ q i sc) :
    ¬ WellFoundedRelation.rel (rank c q i sc) (rank c q (.stmt s) sc) := fun h => by
  have a := high .leading; have b := high .payment
  rcases rel_iff.mp h with h | h
  · rcases rel_iff.mp h with h | h
    · exact absurd h (Nat.not_lt.mpr a)
    · exact absurd h.2 (Nat.not_lt.mpr b)
  · exact absurd h.2 (Nat.not_lt.mpr last)

/-! ## The two charges do not rise -/

theorem even_light : Light (even c p sc) := scheme_light ..

private theorem flat {t : RawStmt} (count : ElabLoopMeasure.stmtCount t = 0) (none : roots t = [])
    (blocks : t.blocks = []) (all : ∀ e ∈ t.exprs, cost e ≤ n) : value (even c p) (.stmt t) sc ≤ n :=
  Fits.value ⟨count, weight_le.mpr ⟨all, by rw [none]; exact Nat.zero_le _, by rw [blocks]; exact nofun⟩⟩

private theorem own_le {e : RawExpr} (h : e ∈ s.exprs) : cost e ≤ value (even c p) (.stmt s) sc :=
  Nat.le_trans ((weight_le.mp (Nat.le_refl _)).1 e h) (Nat.le_add_right _ _)

private theorem name_le (x : String) : cost (.name x) ≤ n :=
  Nat.le_trans (Nat.le_of_eq even_light.atom) (Nat.zero_le _)

/-- **No statement that hoisting an expression writes has a call statement in it.** -/
theorem requests_roots {e : RawExpr} (h : Requests C R e i) : ∀ t, i = .stmt t → t.flatMapDeep roots = [] := by
  induction h with
  | call | named => exact nofun
  | operand _ _ ih => exact ih
  | generated g =>
    rintro _ ⟨⟩
    cases g
    case power hs =>
      simp only [HoistCallTailDecreases.powerBlock, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl <;>
        simp only [RawStmt.flatMapDeep_eq, roots, RawStmt.blocks, List.flatMap_cons,
          List.flatMap_nil, List.append_nil]
    case shortCircuit hs | ternary hs =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;>
        simp only [RawStmt.flatMapDeep_eq, roots, RawStmt.blocks, List.flatMap_cons,
          List.flatMap_nil, List.append_nil]
    all_goals simp only [RawStmt.flatMapDeep_eq, roots, RawStmt.blocks, List.nil_append, List.flatMap_nil]

private theorem narrow_count [FreshNames] {c : String → Nat} (free : ∀ f, Written f → c f = 0) (unc : Bool)
    (Γ : ECtx) (e : RawExpr) : ElabNarrowBounds.Obs (narrowWrapNode C unc Γ e) (count c · ≤ count c e) := by
  have type (p n) : c (tyName p n) = 0 := free _ (.type p n)
  have word : c "uint" = 0 ∧ c "int" = 0 := ⟨free _ (.fixed (by decide)), free _ (.fixed (by decide))⟩
  unfold narrowWrapNode
  dsimp only
  repeat' first
    | cases ‹RawExpr.binop _ _ _ = .binop .shl _ _›
    | with_reducible exact obs_pure (Nat.le_refl _)
    | (with_reducible refine obs_pure ?_
       (repeat' split) <;> simp only [count, exprPotential, exprPotentials, callWeights, type, word] <;> omega
       done)
    | (intro _ run; cases run; done)
    | rw [pure_bind]
    | with_reducible refine iteInduction (motive := (ElabNarrowBounds.Obs · _)) (fun _ => ?_) fun _ => ?_
    | with_reducible refine obs_any fun _ => ?_
    | split

private theorem requests_callRet {e : RawExpr} (h : Requests C R e i) {f as res w t k rn sf} :
    i ≠ .callRet f as res w t k rn sf := by
  induction h with
  | operand _ _ ih => exact ih
  | _ => exact nofun

section Charges
variable (H : Suits R c)
include H

private theorem conditions (sc : ElabScope) : TryPushCodings.Conditions (count (c .leading sc)) :=
  TryPushCodings.count_conditions fun f h => H.written .leading sc f h

private theorem writes (sc : ElabScope) : PassPaymentCharges.FreeWrites (c .payment sc) :=
  ⟨fun f h _ => H.written .payment sc f h⟩

/-- **What hoisting an expression requests costs no more than the expression.** -/
theorem requests_low {e : RawExpr} (h : Requests C R e i) : value (even c p) i sc ≤ cost e := by
  have none := requests_roots h
  cases p with
  | leading =>
    have low := TryPushCodings.requests_le (conditions H sc) (H.keep .leading sc) h
    cases i with
    | hoist => exact low
    | stmt t => exact Nat.le_trans (Nat.le_of_eq (SliceGeneratedReserve.leading_eq (none t rfl))) low
    | callRet => exact (requests_callRet h rfl).elim
  | payment =>
    have low := StatementLexLift.stays_nat_iff.mp (LoopPaymentCharges.requests_stays (sc := sc) (sc' := sc)
      (H.written .payment sc _ (.fixed (by decide))) (H.keep .payment sc) h)
    cases i with
    | hoist => exact low
    | stmt t => exact Nat.le_trans (Nat.le_of_eq (SliceGeneratedReserve.payment_eq (none t rfl))) low
    | callRet => exact (requests_callRet h rfl).elim

theorem reaches_low {r : RawExpr} (h : Reaches C R r i) : value (even c p) i sc ≤ cost r := by
  rcases h with h | ⟨f, args, rfl, ⟨a, ha, h⟩ | ⟨T, y, x, rfl⟩⟩
  · exact requests_low H h
  · exact Nat.le_trans (requests_low H h) (Nat.le_trans (argument_le _ ha) (Nat.le_add_left _ _))
  · exact flat rfl rfl rfl (List.forall_mem_cons.mpr ⟨name_le x, nofun⟩)

private theorem output_low {a b : RawExpr} (h : Output R a b) : cost b ≤ cost a := by
  rcases h with ⟨x, rfl⟩ | h
  · exact name_le x
  · exact H.keep p sc _ _ h

/-- **A call left on the right costs no more than the prepared right-hand side.** -/
theorem left_low {r : RawExpr} {f : String} {as : List RawExpr} (h : Left R r (.call f as)) :
    cost (.call f as) ≤ cost r := by
  rcases h with ⟨_, h⟩ | ⟨⟨⟩⟩ | ⟨g, args, _, rfl, ⟨⟩, prep, _⟩
  · exact H.keep p sc _ _ h
  · refine Nat.add_le_add_left (potentials_le _ _ _ fun b hb => ?_) _
    rcases prep b hb with hb | ⟨a, ha, h⟩
    · exact argument_le _ hb
    · exact Nat.le_trans (output_low H h) (argument_le _ ha)

/-- Where a call of `f` may dispatch as a local, no function in scope costs more than `f`. -/
def Covers (c : Charges) (sc : ElabScope) (f : String) : Prop :=
  sc.funs.all (·.1 != f) = true → ∀ g, sc.funs.any (·.1 == g) = true → ∀ p, c p sc g ≤ c p sc f

/-- **Binding the result of a call left on the right costs no more than the call.** The `.callRet` costs
what the call does; a capture costs an operand; a dispatch chain is paid by the head. -/
theorem called_low [FreshNames] {f : String} {as : List RawExpr} (cover : Covers c sc f)
    (parent : cost (.call f as) ≤ n) : CallBelow C sc f as fun i => value (even c p) i sc ≤ n := by
  have call (g) : (even c p sc).w.call g = c p sc g := (scheme_call g).1
  have parent' : c p sc f + exprPotentials (even c p sc).w as ≤ n := call f ▸ parent
  have operand {h : RawExpr} {rest : List RawExpr} (callee : Callee sc f as h rest) {e : RawExpr}
      (he : e = h ∨ e ∈ rest ∨ ∃ z, e = .name z) : cost e ≤ n := by
    have : CallArm.Operand as e := by
      rcases callee with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> rcases he with rfl | he | he <;>
        simp_all [CallArm.Operand]
    exact this.elim (fun he => by have := argument_le (even c p sc).w he; omega)
      fun ⟨z, eq⟩ => eq ▸ name_le z
  refine ⟨fun res w => Nat.le_trans (hoist_callRet_iff.mpr ?_) parent, fun h rest callee T y e s he hs => ?_,
    fun h rest callee tag dst fail ys cands ht _ _ known hf => ?_⟩
  · exact Nat.le_of_eq ((scheme_call f).2.trans (call f).symm)
  · have := operand callee he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> exact flat rfl rfl rfl (by simp [RawStmt.exprs, this])
  · refine chain_le even_light (body := fun g => .assign (.name dst) (.call g (ys.map .name)))
      (operand callee ht) cands (fun a ha => ⟨rfl, weight_le.mpr ⟨?_, Nat.zero_le _, nofun⟩⟩)
      (fail_le even_light ?_ (by simpa using hf))
    · have names : exprPotentials (even c p sc).w (ys.map .name) = 0 :=
        Nat.le_zero.mp <| potentials_le _ _ _ fun e he => by
          obtain ⟨z, _, rfl⟩ := List.mem_map.mp he; exact name_le z
      have paid : c p sc a.1 ≤ c p sc f := by
        rcases callee with ⟨rfl, _⟩ | ⟨free, _, _⟩
        · exact H.reserve p sc _
        · exact cover free _ (known a ha) p
      refine List.forall_mem_cons.mpr ⟨name_le dst, List.forall_mem_cons.mpr ⟨?_, nofun⟩⟩
      rw [exprPotential, call, names]; omega
    · rw [call, H.written p sc _ (.fixed (by decide))]; exact Nat.zero_le _

variable [FreshNames] {Γ : ECtx} {s' : RawStmt} {e : RawExpr}

omit H [FreshNames] in
private theorem of_peak (low : peak (exprPotential (even c p sc).w) s' ≤ peak (exprPotential (even c p sc).w) s)
    (h : e ∈ s'.exprs) : cost e ≤ value (even c p) (.stmt s) sc :=
  Nat.le_trans ((peak_le.mp low).1 e h) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_add_right _ _))

/-- **A prepared expression costs no more than its statement.** -/
theorem prepared_low (prep : Prepared C sc Γ s s') (h : e ∈ s'.exprs) :
    cost e ≤ value (even c p) (.stmt s) sc := by
  refine of_peak ?_ h
  cases p
  · exact PassPaymentCharges.prepared_peak (writes H sc) prep
  · exact PassCodings.prepared_peak (conditions H sc) prep

/-- The same after the passes that run before a push in an unchecked scope is written. -/
theorem passed_low (prep : Passed C sc Γ s s') (h : e ∈ s'.exprs) :
    cost e ≤ value (even c p) (.stmt s) sc := by
  refine of_peak ?_ h
  cases p
  · exact PassPaymentCharges.passes_keep (writes H sc) sc s s' prep
  · exact (PassCodings.loopPrepared_kept (conditions H sc) prep).peak

omit [FreshNames] in
/-- **What an unchecked push writes** costs no more than the array and the operand, except at `**`,
where the payment charges `0 ** r`. -/
theorem pushes_low {op : BinOp} {b r : RawExpr} {t : RawStmt} (h : Pushes op b r t) (power : op ≠ .pow)
    (hb : cost b ≤ n) (hr : cost r ≤ n) : value (even c p) (.stmt t) sc ≤ n := by
  have L : Light (even c p sc) := even_light
  have free : (even c p sc).w.unary = 0 ∧ (even c p sc).w.ternary = 0 := by cases p <;> exact ⟨rfl, rfl⟩
  have arg {v : RawExpr} (h : StmtDecreases.Operand r v) : cost v ≤ n := by
    rcases h with ⟨a, m, rfl⟩ | ⟨y, rfl⟩
    · simp only [exprPotential, exprPotentials, (scheme_call _).1, H.written p sc _ (.type a m)]; omega
    · exact name_le y
  cases h with
  | capture => exact flat rfl rfl rfl (List.forall_mem_cons.mpr ⟨hr, nofun⟩)
  | push v =>
    refine flat rfl (by cases b <;> simp [roots, builtinMember]) rfl (List.forall_mem_cons.mpr
      ⟨by simpa only [exprPotential, free.1, Nat.zero_add] using hb, List.forall_mem_cons.mpr ⟨?_, nofun⟩⟩)
    cases v with
    | same h => exact arg h
    | num | neg => simp only [exprPotential, L.atom, free.1]; omega
    | other => simp only [exprPotential, L.binary op power, L.atom]; omega
    | zero h | signed _ h | unsigned _ h =>
      have := arg h
      simp only [exprPotential, L.atom, free, L.binary .mul nofun, L.binary .eqB nofun,
        L.binary .add nofun, L.binary .sub nofun]; omega

/-- **The rewritten assignment** of a wrapping operator costs no more than its hoisted operands. -/
theorem rewritten_low {op : BinOp} {l r l₂ r₂ e : RawExpr} {unc : Bool} (rewrites : Rewrites op = true)
    (hl : R l l₂) (hr : Output R r r₂) (run : narrowWrapNode C unc Γ (.binop op l₂ r₂) = .ok e)
    (left : cost l ≤ n) (right : cost r ≤ n) : value (even c p) (.stmt (.assign l₂ e)) sc ≤ n := by
  have left := Nat.le_trans (H.keep p sc _ _ hl) left
  have right := Nat.le_trans (output_low H (sc := sc) (p := p) hr) right
  have node : cost e ≤ cost (.binop op l₂ r₂) := by
    cases p
    · exact PassPaymentCharges.narrowNode_keep (writes H sc) _ _ _ run
    · exact narrow_count (C := C) (H.written .leading sc) _ _ _ _ run
  simp only [exprPotential, even_light.binary op (by rintro rfl; cases rewrites)] at node
  exact flat rfl rfl rfl (List.forall_mem_cons.mpr ⟨left, List.forall_mem_cons.mpr
    ⟨Nat.le_trans node (by omega), nofun⟩⟩)
end Charges

/-! ## The sites of a prepared right-hand side -/

/-- **What a declaration or an assignment may request for the prepared right-hand side `e`**: what
hoisting it requests, and what binding a call left of it does. -/
inductive Site (C : Contract) (R : RawExpr → RawExpr → Prop) (sc : ElabScope) (e : RawExpr) : Call → Prop
  | reaches {i} : Reaches C R e i → Site C R sc e i
  | result {f as} (res : Option (Var × PrimTy)) (w : Nat) (new : Bool) : Left R e (.call f as) →
      Site C R sc e (.callRet f as res w false false new false)
  | capture {f as h rest a s} (T : RawTy) (y : String) : Left R e (.call f as) → Callee sc f as h rest →
      (a = h ∨ a ∈ rest ∨ ∃ z, a = .name z) →
      s ∈ [.decl T y (some a), .declMemory T y (some a), .declStorage T y (some a), .declMemory T y none] →
      Site C R sc e (.stmt s)
  | tree {f as h rest tag fail cands} (dst : String) (ys : List String) : Left R e (.call f as) →
      Callee sc f as h rest → (tag = h ∨ tag ∈ rest ∨ ∃ t, tag = .name t) → ys.length = rest.length →
      cands.length ≤ C.funs.length → (∀ c ∈ cands, sc.funs.any (·.1 == c.1) = true) →
      fail ∈ [.revert, .revertRaw (.bytesLit ((encodePanic 0x51).map UInt8.toNat))] →
      Site C R sc e (.stmt (CallArm.memoryChain tag dst (ys.map .name) fail cands))

/-- What holds at every site holds at those of a call left. -/
theorem Site.below {P : Call → Prop} {e : RawExpr} (all : ∀ i, Site C R sc e i → P i) {f : String}
    {as : List RawExpr} (left : Left R e (.call f as)) : CallBelow C sc f as P :=
  ⟨fun res w => all _ (.result res w false left),
    fun _ _ callee T y _ _ he hs => all _ (.capture T y left callee he hs),
    fun _ _ callee _ dst _ ys _ ht len count known hf => all _ (.tree dst ys left callee ht len count known hf)⟩

/-- **No site costs more than the prepared right-hand side**, where the calls left are covered. -/
theorem site_low [FreshNames] (H : Suits R c) {e : RawExpr}
    (cover : ∀ f as, Left R e (.call f as) → Covers c sc f) (h : Site C R sc e i) :
    value (even c p) i sc ≤ cost e := by
  cases h with
  | reaches h => exact reaches_low H h
  | result res w new left =>
    exact Nat.le_trans (Nat.le_of_eq (congrArg (· + _) ((scheme_call _).2.trans (scheme_call _).1.symm)))
      (left_low H left)
  | capture T y left callee he hs =>
    exact (called_low (C := C) H (cover _ _ left) (left_low H left)).capture _ _ callee T y _ _ he hs
  | tree dst ys left callee ht len count known hf =>
    exact (called_low H (cover _ _ left) (left_low H left)).tree _ _ callee _ dst _ ys _ ht len count known hf

/-- Where the reserve is paid at `f`, or `f` is `#callValue`, nothing in scope costs more. -/
theorem covers_reserved {K : ElabScope → String → Prop} {u : Charges} {f : String} (h : K sc f)
    (low : ∀ g, u .leading sc g ≤ 1 ∧ u .payment sc g ≤ 3) : Covers (reserved K u) sc f := by
  intro _ g _ p
  have := low g
  cases p <;> simp only [reserved] <;> rw [charge.eq_def _ _ _ f, if_pos h]
  · have := (charge_le (K := K sc) (r := 3) (u .payment sc) g).2; omega
  · have := (charge_le (K := K sc) (r := 1) (u .leading sc) g).2; omega

/-! ## The last component -/

/-- **Room for `e` below `s`** in the last component `refined C`. -/
def Room (C : Contract) (sc : ElabScope) (s : RawStmt) (e : RawExpr) : Prop :=
  refined C (.hoist e) sc < refined C (.stmt s) sc

/-- An own expression of the statement that the passes make no costlier has room, except a call that
an assignment is charged less for. -/
theorem room_of_own {e e₀ : RawExpr} (own : e₀ ∈ ElabV3.statementCallExprs s)
    (whole : RankPotential.direct s = true → RankPotential.charge C sc true e₀ = hoistCost C e₀)
    (kept : refined C (.hoist e) sc ≤ refined C (.hoist e₀) sc) : Room C sc s e :=
  Nat.lt_of_le_of_lt kept (RefinedPotential.refined_descent own whole)

private theorem requests_refined {e : RawExpr} (h : Requests C (Within C) e i) :
    refined C i sc ≤ refined C (.hoist e) sc := by
  by_cases call : ∃ f args, e = .call f args
  · obtain ⟨f, args, rfl⟩ := call
    cases h with
    | call => exact Nat.le_refl _
    | operand m => cases m
    | generated g => cases g
  · exact Nat.le_of_lt (RefinedPotential.transfer_hoist
      ((RankPotential.ReceiverPush.request_cost h).2 fun f args eq => call ⟨f, args, eq⟩))

private theorem weights_prepared {args as : List RawExpr} (h : HoistCallTailDecreases.Prepared (Within C) args as) :
    weights C as ≤ weights C args := RankPotential.weights_le.mpr fun b hb => by
  rcases h b hb with ha | ⟨a, ha, ⟨x, rfl⟩ | out⟩
  · exact RankPotential.weight_le_weights ha
  · exact Nat.le_trans (RankPotential.weight_pos a) (RankPotential.weight_le_weights ha)
  · exact Nat.le_trans out (RankPotential.weight_le_weights ha)

private theorem left_weight {e : RawExpr} {f : String} {as : List RawExpr} (h : Left (Within C) e (.call f as)) :
    weight C (.call f as) ≤ weight C e := by
  rcases h with ⟨_, h⟩ | ⟨⟨⟩⟩ | ⟨g, args, _, rfl, ⟨⟩, prep, len⟩
  · exact h
  · have := weights_prepared prep
    simp only [RankPotential.call_weight, RankPotential.callReserve]
    split <;> omega

/-- **Every site drops to the prepared right-hand side in `refined C`**, but for a call of `address` or
a byte literal, whose hoist owes less than its weight. -/
theorem site_refined {e : RawExpr} (late : ∀ g args, e = .call g args → ¬ RankPotential.Early g args)
    (h : Site C (Within C) sc e i) : refined C i sc ≤ refined C (.hoist e) sc := by
  have full : hoistCost C e = weight C e := by
    cases e <;> try rfl
    exact if_neg (late _ _ rfl)
  have strict (low : potential C i sc < weight C e) : refined C i sc ≤ refined C (.hoist e) sc :=
    Nat.le_of_lt (RefinedPotential.transfer_hoist (Nat.lt_of_lt_of_eq low full.symm))
  have B := RankPotential.potential_tailBounds C
  cases h with
  | reaches h =>
    rcases h with h | ⟨f, args, rfl, ⟨a, ha, h⟩ | ⟨T, y, x, rfl⟩⟩
    · exact requests_refined h
    · exact Nat.le_of_lt (RefinedPotential.transfer_hoist (B.argument _ _ _ _ _ ha h))
    · exact Nat.le_of_lt (RefinedPotential.transfer_hoist (B.lateCopy ..))
  | result res w new left =>
    exact strict (Nat.lt_of_lt_of_le (RankPotential.ReceiverPush.callCost_lt_weight _ _) (left_weight left))
  | capture T y left callee he hs =>
    exact strict (Nat.lt_of_lt_of_le (B.dispatchCapture _ _ _ _ _ callee T y _ _ he hs)
      (Nat.le_trans (RankPotential.hoistCost_le (.call _ _)) (left_weight left)))
  | @tree f as h rest tag fail cands dst ys left callee ht len count known hf =>
    refine strict (Nat.lt_of_lt_of_le ?_ (left_weight left))
    have chain := RankPotential.tree_cost (C := C) (tag := tag) (dst := dst) (by simpa using hf)
      (RankPotential.names_weights ys) cands known
    have : weight C tag ≤ max 1 (weights C as) := by
      (rcases callee with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> rcases ht with rfl | ht | ⟨z, rfl⟩ <;>
        first | simp only [weight, weights] | skip) <;>
        first | omega | (have := RankPotential.weight_le_weights (C := C) ht; omega)
    have := RankPotential.unit_le_reserve (C := C) f as.length
    show RankPotential.stmtCost C sc _ < _
    rw [RankPotential.call_weight]
    unfold RankPotential.unit at this
    omega

/-- **An assignment of a declared call**: preparing its arguments and calling it drop in `refined C`,
if the passes do not raise the arguments. Hoisting the whole call does not (`declared_rises`). -/
theorem declared_drops {l : RawExpr} {f : String} {args args' : List RawExpr} (other : f ≠ callValueName)
    (known : sc.funs.any (·.1 == f) = true) (light : weights C args' ≤ weights C args)
    (h : StmtDecreases.ArgReaches C (Within C) args' i ∨ ∃ as res w t k rn sf,
      weights C as ≤ weights C args' ∧ i = .callRet f as res w t k rn sf) :
    refined C i sc < refined C (.stmt (.assign l (.call f args))) sc := by
  have plain : FreshCallValue.selfCall? (.assign l (.call f args)) = none := by
    unfold FreshCallValue.selfCall?; split <;> simp_all
  refine RefinedPotential.transfer_stmt plain ?_
  have own : 2 + weights C args ≤ RankPotential.charge C sc true (.call f args) := by
    simp only [RankPotential.charge, RankPotential.root, known, or_true, if_true]; split <;> omega
  have := charge_lt_stmtCost (C := C) (sc := sc) (s := .assign l (.call f args)) (e := .call f args)
    (List.mem_cons_of_mem _ List.mem_cons_self)
  change RankPotential.charge C sc true _ < _ at this
  show _ < stmtCost C sc _
  rcases h with (⟨a, ha, h⟩ | ⟨T, y, x, rfl⟩) | ⟨as, res, w, t, k, rn, sf, low, rfl⟩
  · have := Nat.le_trans (RankPotential.ReceiverPush.request_cost (sc := sc) h).1 (RankPotential.hoistCost_le _)
    have := RankPotential.weight_le_weights (C := C) ha; omega
  · have : potential C (.stmt (.declMemory T y (some (.name x)))) sc = 2 := rfl
    omega
  · have : potential C (.callRet f as res w t k rn sf) sc = 1 + weights C as := if_pos ⟨other, known⟩
    omega

/-- Room leaves nothing to the last component, at every site. -/
theorem last_of_room {e : RawExpr} (within : ∀ e a, R e a → Within C e a) (room : Room C sc s e)
    (late : ∀ g args, e = .call g args → ¬ RankPotential.Early g args) (h : Site C R sc e i) :
    Last c (refined C) sc s i := by
  have left {f as} (h : Left R e (.call f as)) : Left (Within C) e (.call f as) := by
    rcases h with ⟨form, h⟩ | h | ⟨g, args, _, rfl, eq, prep, len⟩
    · exact .inl ⟨form, within _ _ h⟩
    · exact .inr (.inl h)
    · refine .inr (.inr ⟨g, args, _, rfl, eq, fun b hb => ?_, len⟩)
      exact (prep b hb).imp id fun ⟨a, ha, h⟩ => ⟨a, ha, h.imp id (within _ _)⟩
  refine fun _ => Nat.lt_of_le_of_lt (site_refined late ?_) room
  cases h with
  | reaches h =>
    refine .reaches (h.imp (TailLexLift.requests_mono within) ?_)
    exact fun ⟨f, args, eq, h⟩ => ⟨f, args, eq, h.imp
      (fun ⟨a, ha, h⟩ => ⟨a, ha, TailLexLift.requests_mono within h⟩) id⟩
  | result res w new h => exact .result res w new (left h)
  | capture T y h callee he hs => exact .capture T y (left h) callee he hs
  | tree dst ys h callee ht len count known hf => exact .tree dst ys (left h) callee ht len count known hf

/-- The same at what hoisting an operand requests, whatever the operand. -/
theorem last_of_operand {e : RawExpr} (within : ∀ e a, R e a → Within C e a) (room : Room C sc s e)
    (h : Requests C R e i) : Last c (refined C) sc s i :=
  fun _ => Nat.lt_of_le_of_lt (requests_refined (TailLexLift.requests_mono within h)) room

/-! ## The fields -/
section Fields
variable [FreshNames] [DecidableRel (WellFoundedRelation.rel (α := (Nat × Nat) × Nat))]

/-- **`declInit`** at the rank: what is left to `q` is a drop where both charges tie. -/
theorem declInit (out : WithinV2 C R (rank c q)) (H : Suits R c) (T : RawTy) (x : String) (r : RawExpr) (st memo)
    (cover : ∀ Γ r', Prepared C sc Γ (.decl T x (some r)) (.decl T x (some r')) →
      ∀ f as, Left R r' (.call f as) → Covers c sc f)
    (last : ∀ Γ r', Prepared C sc Γ (.decl T x (some r)) (.decl T x (some r')) →
      ∀ i, Site C R sc r' i → Last c q sc (.decl T x (some r)) i) :
    StmtSelectedDecreasesAt C (rank c q) (.decl T x (some r)) sc st memo := by
  have all Γ r' prep i (h : Site C R sc r' i) := falls (fun _ => Nat.le_trans
    (site_low H (cover Γ r' prep) h) (prepared_low H prep List.mem_cons_self)) (last Γ r' prep i h)
  exact StatementAssignGeneralOrder.declInit out T x r sc st memo
    (fun Γ r' prep i h => all Γ r' prep i (.reaches h))
    fun Γ r' prep f as left res w => all Γ r' prep _ (.result res w true left)

/-- **`assign`** at the rank. -/
theorem assign (out : WithinV2 C R (rank c q)) (H : Suits R c) (l r : RawExpr) (st memo)
    (cover : ∀ Γ l' r', Prepared C sc Γ (.assign l r) (.assign l' r') →
      ∀ f as, Left R r' (.call f as) → Covers c sc f)
    (last : ∀ Γ l' r', Prepared C sc Γ (.assign l r) (.assign l' r') →
      ∀ i, Requests C R l' i ∨ Site C R sc r' i → Last c q sc (.assign l r) i) :
    StmtSelectedDecreasesAt C (rank c q) (.assign l r) sc st memo := by
  have all Γ l' r' prep i (h : Requests C R l' i ∨ Site C R sc r' i) := falls (fun _ => h.elim
    (fun h => Nat.le_trans (requests_low H h) (prepared_low H prep List.mem_cons_self))
    fun h => Nat.le_trans (site_low H (cover Γ l' r' prep) h)
      (prepared_low H prep (List.mem_cons_of_mem _ List.mem_cons_self))) (last Γ l' r' prep i h)
  exact StatementAssignGeneralOrder.assign out l r sc st memo
    (fun Γ l' r' prep i h => all Γ l' r' prep i (h.imp id .reaches))
    fun Γ l' r' prep f as left => Site.below (fun i h => all Γ l' r' prep i (.inr h)) left

/-- **`opAssignOther`** at the rank: the operands, and the assignment that a wrapping operator
becomes. -/
theorem opAssignOther (out : WithinV2 C R (rank c q)) (H : Suits R c)
    (last : ∀ (op : BinOp) l r sc Γ l' r', op.hasCompoundAssign = false →
      Prepared C sc Γ (.opAssign op l r) (.opAssign op l' r') →
      ∀ i, Requests C R l' i ∨ Requests C R r' i → Last c q sc (.opAssign op l r) i)
    (rewritten : ∀ (op : BinOp) l r sc Γ l' r', op.hasCompoundAssign = false → Rewrites op = true →
      Prepared C sc Γ (.opAssign op l r) (.opAssign op l' r') → ∀ l₂ r₂ Γ' e, R l' l₂ → Output R r' r₂ →
      narrowWrapNode C sc.unchecked Γ' (.binop op l₂ r₂) = .ok e → isCall e = true →
      Last c q sc (.opAssign op l r) (.stmt (.assign l₂ e))) :
    ∀ (op : BinOp) l r, op.hasCompoundAssign = false → ∀ sc st memo,
      StmtSelectedDecreasesAt C (rank c q) (.opAssign op l r) sc st memo :=
  StatementOpAssignGeneralOrder.opAssignOther out {
    left := fun op l r sc Γ l' r' other prep i h => falls (fun _ => Nat.le_trans (requests_low H h)
      (prepared_low H prep List.mem_cons_self)) (last op l r sc Γ l' r' other prep i (.inl h))
    right := fun op l r sc Γ l' r' other prep i h => falls (fun _ => Nat.le_trans (requests_low H h)
      (prepared_low H prep (List.mem_cons_of_mem _ List.mem_cons_self)))
      (last op l r sc Γ l' r' other prep i (.inr h))
    rewritten := fun op l r sc Γ l' r' other rewrites prep l₂ r₂ Γ' e hl hr run called =>
      falls (fun _ => rewritten_low H rewrites hl hr run (prepared_low H prep List.mem_cons_self)
        (prepared_low H prep (List.mem_cons_of_mem _ List.mem_cons_self)))
        (rewritten op l r sc Γ l' r' other rewrites prep l₂ r₂ Γ' e hl hr run called) }

/-- **`pushOpAssign`** in an unchecked scope, at every operator but `**`. -/
theorem pushOpAssignUnchecked (out : WithinV2 C R (rank c q)) (H : Suits R c) (op : BinOp) (b r : RawExpr)
    (st memo) (wraps : sc.unchecked = true) (power : op ≠ .pow)
    (last : ∀ Γ b' r', Passed C sc Γ (.pushOpAssign op b r) (.pushOpAssign op b' r') →
      ∀ t, Pushes op b' r' t → Last c q sc (.pushOpAssign op b r) (.stmt t)) :
    StmtSelectedDecreasesAt C (rank c q) (.pushOpAssign op b r) sc st memo :=
  StatementUncheckedPushGeneralOrder.pushOpAssignUnchecked out op b r sc st memo wraps
    fun Γ b' r' prep t h => falls (fun _ => pushes_low H h power (passed_low H prep List.mem_cons_self)
      (passed_low H prep (List.mem_cons_of_mem _ List.mem_cons_self))) (last Γ b' r' prep t h)

/-- **`pushIncDec`** in an unchecked scope. -/
theorem pushIncDecUnchecked (out : WithinV2 C R (rank c q)) (H : Suits R c) (step : IncDec) (b : RawExpr)
    (st memo) (wraps : sc.unchecked = true)
    (last : ∀ Γ b', Passed C sc Γ (.pushIncDec step b) (.pushIncDec step b') →
      ∀ t, Pushes (stepOp step) b' (.num 1) t → Last c q sc (.pushIncDec step b) (.stmt t)) :
    StmtSelectedDecreasesAt C (rank c q) (.pushIncDec step b) sc st memo :=
  StatementUncheckedPushGeneralOrder.pushIncDecUnchecked out step b sc st memo wraps
    fun Γ b' prep t h => falls (fun _ => pushes_low H h (by cases step <;> exact nofun)
      (passed_low H prep List.mem_cons_self)
      (Nat.le_trans (Nat.le_of_eq even_light.atom) (Nat.zero_le _))) (last Γ b' prep t h)

/-- **`declInit` at `refined C`**, where the prepared initial value has room. -/
theorem declInit_refined (out : WithinV2 C R (rank c (refined C))) (H : Suits R c)
    (within : ∀ e a, R e a → Within C e a) (T : RawTy) (x : String) (r : RawExpr) (st memo)
    (cover : ∀ Γ r', Prepared C sc Γ (.decl T x (some r)) (.decl T x (some r')) →
      ∀ f as, Left R r' (.call f as) → Covers c sc f)
    (room : ∀ Γ r', Prepared C sc Γ (.decl T x (some r)) (.decl T x (some r')) →
      Room C sc (.decl T x (some r)) r' ∧ ∀ g args, r' = .call g args → ¬ RankPotential.Early g args) :
    StmtSelectedDecreasesAt C (rank c (refined C)) (.decl T x (some r)) sc st memo :=
  declInit out H T x r st memo cover fun Γ r' prep _ h =>
    last_of_room within (room Γ r' prep).1 (room Γ r' prep).2 h

/-- **`assign` at `refined C`**, where both prepared sides have room. -/
theorem assign_refined (out : WithinV2 C R (rank c (refined C))) (H : Suits R c)
    (within : ∀ e a, R e a → Within C e a) (l r : RawExpr) (st memo)
    (cover : ∀ Γ l' r', Prepared C sc Γ (.assign l r) (.assign l' r') →
      ∀ f as, Left R r' (.call f as) → Covers c sc f)
    (room : ∀ Γ l' r', Prepared C sc Γ (.assign l r) (.assign l' r') → Room C sc (.assign l r) l' ∧
      Room C sc (.assign l r) r' ∧ ∀ g args, r' = .call g args → ¬ RankPotential.Early g args) :
    StmtSelectedDecreasesAt C (rank c (refined C)) (.assign l r) sc st memo :=
  assign out H l r st memo cover fun Γ l' r' prep i h => by
    have ⟨left, right, late⟩ := room Γ l' r' prep
    rcases h with h | h
    · exact last_of_operand within left h
    · exact last_of_room within right late h
end Fields

/-! ## Where the comparison is false -/
section Rises
variable [FreshNames]

omit [FreshNames] in
private theorem not_drop (plain : FreshCallValue.selfCall? s = none) (slack : RefinedPotential.slack i sc = 0)
    (low : potential C (.stmt s) sc ≤ potential C i sc) : refined C (.stmt s) sc ≤ refined C i sc :=
  Nat.not_lt.mp fun h => by have := (RefinedPotential.stmt_iff plain).mp h; omega

omit [FreshNames] in
/-- **Hoisting a declared call that an assignment binds does not drop**, whatever the charges.
`hoistStmtWith` hoists the whole right-hand side in its last arm for an assignment, `hoistAssign`. -/
theorem declared_rises {f : String} {args : List RawExpr} (z : String) (other : f ≠ callValueName)
    (known : sc.funs.any (·.1 == f) = true) (late : ¬ RankPotential.Early f args) :
    ¬ WellFoundedRelation.rel (rank c (refined C) (.hoist (.call f args)) sc)
      (rank c (refined C) (.stmt (.assign (.name z) (.call f args))) sc) := by
  refine not_falls (fun _ => flat rfl rfl rfl (List.forall_mem_cons.mpr ⟨name_le z,
    List.forall_mem_cons.mpr ⟨Nat.le_refl _, nofun⟩⟩)) (not_drop (if_neg other) (if_neg fun h => other h.1) ?_)
  have := RankPotential.unit_le_reserve (C := C) f args.length
  have := RankPotential.sixteen_le_unit (C := C)
  have : RankPotential.charge C sc true (.call f args) ≤ 8 + weights C args := by
    simp only [RankPotential.charge, RankPotential.root, known, or_true, if_true]; split <;> omega
  show 1 + max (max 1 (max (RankPotential.charge C sc true (.call f args)) 0)) 0 ≤ hoistCost C (.call f args)
  rw [hoistCost, if_neg (show ¬(_ ∨ _) from late), RankPotential.call_weight]
  omega

/-- `z = f();`, with `z` a local of type `uint`. -/
private abbrev bound : RawStmt := .assign (.name "z") (.call "f" [])

private theorem bound_prepared : Prepared C sc [("z", .val .uint 256 [])] bound bound := by
  have width : bytesTy? "f" = none := by
    rw [bytesTy?, Correctness.Lowering.Total.FunctionTypeParserLaws.startsWith_lit "f".data "bytes"]; rfl
  have order : RawExpr.orderNamed sc.funs (.call "f" []) = .ok (.call "f" []) := by
    obtain ⟨n, fuel⟩ : ∃ n, RawExpr.mapMSlack + (RawExpr.call "f" []).fuel = n + 1 + 1 :=
      ⟨_, (Nat.sub_add_cancel (m := 2) (by unfold RawExpr.mapMSlack; omega)).symm⟩
    rw [RawExpr.orderNamed, RawExpr.mapM, fuel, RawExpr.mapMFuel_succ]
    simp only [show ModOp.ofName? "f" = none by decide, ite_self]; rfl
  have bytes : bytesPure C [("z", .val .uint 256 [])] (.call "f" []) = .ok (.call "f" []) := by
    rw [bytesPure_call C _ _ _ (by decide)]
    simp only [List.mapM_nil, show "f".startsWith "#bytesPrefix" = false by decide, width,
      show ("f" == "string.concat") = false by decide, show ("f" == "bytes.concat") = false by decide,
      Bool.false_and, Bool.false_eq_true, show ("f" == "erc7201") = false by decide, if_false,
      show dynBytesTy "f" = false by decide, show encodeBuiltin "f" = false by decide]
    cases lookupBy "f" C.funs with
    | none => rfl
    | some d => cases h : d.params <;> simp [h, pure, Except.pure, bind, Except.bind]
  have target : bytesOf? C [("z", .val .uint 256 [])] (.name "z") = none := by
    rw [bytesOf?_name]; simp [localBytes?, lookupBy, LocalTy.shape]
  refine ⟨bound, bound, bound, ?_, ?_, ?_, ?_⟩
  · simp only [RawStmt.mapExprsM, order]; rfl
  · simp only [RawStmt.mapExprsM, fnPure_call_nil, fnPure_other]; rfl
  · simp only [bytesStmt, RawStmt.mapExprsM, bytes, (bytesPure_other C _).2.1, pure_bind]
    simp only [bind, Except.bind, pure, Except.pure, target, toBytesAt?]
  · simp only [RawStmt.mapExprsM, narrowPure_call, List.mapM_nil, narrowPure_other]; rfl

/-- **The premise `low` of `StatementAssignGeneralOrder.assign` is false at `z = f();`** with `f` in
scope, in every contract and for every charges and outputs. -/
theorem assign_fails (known : sc.funs.any (·.1 == "f") = true) :
    ¬ ∀ Γ l' r', Prepared C sc Γ bound (.assign l' r') → ∀ i, Requests C R l' i ∨ Reaches C R r' i →
      WellFoundedRelation.rel (rank c (refined C) i sc) (rank c (refined C) (.stmt bound) sc) := fun h =>
  declared_rises "z" (by decide) known (by simp [RankPotential.Early, RawExpr.bytesLit?, bytesLitName])
    (h _ _ _ bound_prepared _ (.inr (.inl (.call _ _))))

/-- Two locals of type `int8`, and the sum of their words. -/
private abbrev signed : ECtx := [("u", .val .int 8 []), ("v", .val .int 8 [])]
private abbrev words : List RawExpr := [.binop .addW (.call "uint" [.name "u"]) (.call "uint" [.name "v"])]

/-- **The rewritten assignment does not drop**: at `u addW= v;` on `int8` locals it is
`u = int8(uint(u) addW uint(v));`, and both charges tie. -/
theorem rewritten_fails (named : ∀ x, R (.name x) (.name x)) (sc : ElabScope) :
    ¬ StatementOpAssignGeneralOrder.SiteComparisons C R (rank c (refined C)) := fun h => by
  let s : RawStmt := .opAssign .addW (.name "u") (.name "v")
  have target : bytesOf? C signed (.name "u") = none := by
    rw [bytesOf?_name]; simp [localBytes?, lookupBy, LocalTy.shape]
  have prep : Prepared C sc signed s s := by
    refine ⟨s, s, s, rfl, ?_, ?_, ?_⟩
    · simp only [s, RawStmt.mapExprsM, fnPure_other]; rfl
    · simp only [s, bytesStmt, RawStmt.mapExprsM, bytesPure_other, pure_bind]
      simp only [bind, Except.bind, pure, Except.pure, target, toBytesAt?]
    · simp only [s, RawStmt.mapExprsM, narrowPure_other]; rfl
  have run : narrowWrapNode C sc.unchecked signed (.binop .addW (.name "u") (.name "v")) =
      .ok (.call "int8" words) := by
    simp [narrowWrapNode, show intTyOf C signed (.binop .addW (.name "u") (.name "v")) =
      some (.int, 8) from rfl]
    rfl
  have other : FreshCallValue.selfCall? (.assign (.name "u") (.call "int8" words)) = none := by
    simp [FreshCallValue.selfCall?, callValueName]
  refine not_falls (s := s) (fun _ => flat rfl rfl rfl (List.forall_mem_cons.mpr ⟨name_le "u",
    List.forall_mem_cons.mpr ⟨name_le "v", nofun⟩⟩)) (not_drop rfl ?_ ?_)
    (h.rewritten .addW _ _ sc _ _ _ rfl rfl prep _ _ _ _ (named "u") (.inl ⟨"v", rfl⟩) run rfl)
  · simp [RefinedPotential.slack, other]
  · have := RankPotential.unit_le_reserve (C := C) "int8" 1
    have := RankPotential.sixteen_le_unit (C := C)
    have : 2 ≤ RankPotential.charge C sc true (.call "int8" words) := by
      simp only [RankPotential.charge, RankPotential.root, RankPotential.call_weight, List.length_singleton]
      split <;> (try simp only [if_true]) <;> (try split) <;> omega
    show 1 + max (max 1 (max 1 0)) 0 ≤ 1 + max (max 1 (max (RankPotential.charge C sc true _) 0)) 0
    omega

omit [FreshNames] in
private theorem push_rises {t : RawStmt} {b v : RawExpr} (exprs : ∀ e ∈ t.exprs, e = b ∨ ∃ k, e = .num k)
    (flat' : ElabLoopMeasure.stmtCount t = 0 ∧ roots t = [] ∧ t.blocks = []) (own : FreshCallValue.selfCall? t = none)
    (low : stmtCost C sc t ≤ 2 + weight C b) :
    ¬ WellFoundedRelation.rel (rank c (refined C) (.stmt (.call (.field b "push") [v])) sc)
      (rank c (refined C) (.stmt t) sc) := by
  refine not_falls (fun _ => flat flat'.1 flat'.2.1 flat'.2.2 fun e he => ?_) (not_drop own rfl ?_)
  · rcases exprs e he with rfl | ⟨k, rfl⟩
    · refine Nat.le_trans ?_ (own_le (s := .call (.field e "push") [v]) List.mem_cons_self)
      rw [exprPotential.eq_def _ (.field _ _)]; exact Nat.le_add_left _ _
    · exact Nat.le_trans (Nat.le_of_eq even_light.atom) (Nat.zero_le _)
  · refine Nat.le_trans low ?_
    show _ ≤ 1 + max (max (weight C (.field b "push")) _) 0
    simp only [weight]; omega

/-- **An unchecked `b.push()++` or `b.push()--` never drops** where the passes keep `b`: the written
`b.push(1)` costs more in `refined C`, and both charges tie or rise. -/
theorem pushIncDec_fails {Γ : ECtx} {b : RawExpr} (step : IncDec)
    (kept : Passed C sc Γ (.pushIncDec step b) (.pushIncDec step b)) :
    ¬ ∀ Γ b', Passed C sc Γ (.pushIncDec step b) (.pushIncDec step b') →
      ∀ t, Pushes (stepOp step) b' (.num 1) t →
        WellFoundedRelation.rel (rank c (refined C) (.stmt t) sc)
          (rank c (refined C) (.stmt (.pushIncDec step b)) sc) := fun h => by
  refine push_rises (by simp [RawStmt.exprs]) ⟨rfl, rfl, rfl⟩ rfl ?_ (h _ _ kept _ (.push (.num 1 rfl)))
  have := RankPotential.hoistCost_le (C := C) b
  show 1 + max (max (hoistCost C b) 0) 0 ≤ _; omega

/-- **Nor does an unchecked `b.push() op= k`** with a literal `k`. -/
theorem pushOpAssign_fails {Γ : ECtx} {b : RawExpr} (op : BinOp) (k : Nat)
    (kept : Passed C sc Γ (.pushOpAssign op b (.num k)) (.pushOpAssign op b (.num k))) :
    ¬ ∀ Γ b' r', Passed C sc Γ (.pushOpAssign op b (.num k)) (.pushOpAssign op b' r') →
      ∀ t, Pushes op b' r' t →
        WellFoundedRelation.rel (rank c (refined C) (.stmt t) sc)
          (rank c (refined C) (.stmt (.pushOpAssign op b (.num k))) sc) := fun h => by
  refine push_rises (by simp [RawStmt.exprs]) ⟨rfl, rfl, rfl⟩ rfl ?_ (h _ _ _ kept _ (.push (.num 1 rfl)))
  have := RankPotential.hoistCost_le (C := C) b; have := RankPotential.weight_pos (C := C) b
  show 1 + max (max (hoistCost C b) (max 1 0)) 0 ≤ _; omega

/-- The passes keep the array `a` of both, in every context. -/
theorem push_kept (Γ : ECtx) (step : IncDec) (op : BinOp) (k : Nat) :
    Passed C sc Γ (.pushIncDec step (.name "a")) (.pushIncDec step (.name "a")) ∧
      Passed C sc Γ (.pushOpAssign op (.name "a") (.num k)) (.pushOpAssign op (.name "a") (.num k)) := by
  have order : RawExpr.orderNamed sc.funs (.num k) = .ok (.num k) := by
    obtain ⟨n, fuel⟩ : ∃ n, RawExpr.mapMSlack + (RawExpr.num k).fuel = n + 1 + 1 :=
      ⟨_, (Nat.sub_add_cancel (m := 2) (by unfold RawExpr.mapMSlack; omega)).symm⟩
    rw [RawExpr.orderNamed, RawExpr.mapM, fuel, RawExpr.mapMFuel_succ]; rfl
  refine ⟨⟨.pushIncDec step (.name "a"), .pushIncDec step (.name "a"), ?_, ?_, ?_⟩,
    ⟨.pushOpAssign op (.name "a") (.num k), .pushOpAssign op (.name "a") (.num k), ?_, ?_, ?_⟩⟩
  all_goals first
    | (simp only [RawStmt.mapExprsM, order]; rfl)
    | simp only [RawStmt.mapExprsM, fnPure_other]; rfl
    | simp only [bytesStmt, RawStmt.mapExprsM, bytesPure_other]; rfl

/-- **The passes can raise the right-hand side above the statement**: at `bool z = x[y] == b;`, with
`x` a `bytes32`, the premise `low` of `StatementAssignGeneralOrder.declInit` is false. -/
theorem declInit_fails (sc : ElabScope) :
    let r := RankPotential.byteTest (.name "y")
    ¬ ∀ Γ r', Prepared C sc Γ (.decl (.named "bool") "z" (some r)) (.decl (.named "bool") "z" (some r')) →
      ∀ i, Reaches C R r' i → WellFoundedRelation.rel (rank c (refined C) i sc)
        (rank c (refined C) (.stmt (.decl (.named "bool") "z" (some r))) sc) := fun h => by
  have pass {F : RawExpr → Except String RawExpr} {a : RawExpr} {s' : RawStmt}
      (h : (RawStmt.ite a [] []).mapExprsM F = .ok s') : ∃ a', F a = .ok a' ∧ s' = .ite a' [] [] := by
    obtain ⟨a', one, eq⟩ := StmtDecreases.bind_ok h; cases eq; exact ⟨a', one, rfl⟩
  obtain ⟨_, _, _, one, two, three, four⟩ := RankPotential.byteTest_prepared (C := C) (sc := sc)
    (i := .name "y") (j := .name "y") (k := .name "y") [] [] rfl ((fnPure_other C _).2.1 _)
    ((bytesPure_other C _).2.1 _) (by simp only [RawExpr.hasIncDec, RawExpr.any]; rfl) rfl
    ((narrowPure_other C _ _).2.1 _)
  obtain ⟨a, one', rfl⟩ := pass one
  obtain ⟨b, two', rfl⟩ := pass two
  obtain ⟨d, three, eq⟩ := StmtDecreases.bind_ok three
  cases eq
  obtain ⟨d, three', rfl⟩ := pass three
  obtain ⟨_, four', ⟨⟩⟩ := pass four
  have prep : Prepared C sc RankPotential.byteCtx
      (.decl (.named "bool") "z" (some (RankPotential.byteTest (.name "y"))))
      (.decl (.named "bool") "z" (some (.binop .eqB (RankPotential.byteAt (.name "y")) (.name "b")))) := by
    let w (e : RawExpr) : RawStmt := .decl (.named "bool") "z" (some e)
    refine ⟨w a, w b, w d, ?_, ?_, ?_, ?_⟩ <;> dsimp only [w]
    · simp only [RawStmt.mapExprsM, Option.mapM, one']; rfl
    · simp only [RawStmt.mapExprsM, Option.mapM, two']; rfl
    · simp only [bytesStmt, RawStmt.mapExprsM, Option.mapM, three', toBytesAt?]; rfl
    · simp only [RawStmt.mapExprsM, Option.mapM, four']; rfl
  refine not_falls (fun p => flat rfl rfl rfl (List.forall_mem_cons.mpr ⟨?_, nofun⟩)) (not_drop rfl ?_ ?_)
    (h _ _ prep _ (.inl (.operand List.mem_cons_self (.call _ _))))
  · refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.zero_le _)
    cases p <;> rfl
  · simp [RefinedPotential.slack, callValueName]
  · have := RankPotential.unit_le_reserve (C := C) "uint8" 1
    have := RankPotential.sixteen_le_unit (C := C)
    have : hoistCost C (RankPotential.byteAt (.name "y")) = weight C (RankPotential.byteAt (.name "y")) := by
      simp [RankPotential.byteAt, hoistCost, RawExpr.bytesLit?, bytesLitName]
    show 1 + max (max (4 + max (1 + max 1 1) 1) 0) 0 ≤ hoistCost C (RankPotential.byteAt (.name "y"))
    rw [this, RankPotential.byteAt, RankPotential.call_weight, List.length_singleton]
    omega

omit [FreshNames] in
/-- **Binding `address(y)` as a call does not drop** where no function is named `address`; `Left`
leaves this call to a declaration, and so the premise `called` asks for it. -/
theorem address_rises (T : RawTy) (x y : String) (res : Option (Var × PrimTy)) (w : Nat)
    (free : sc.funs.any (·.1 == "address") = false) :
    ¬ WellFoundedRelation.rel (rank c (refined C) (.callRet "address" [.name y] res w false false true false) sc)
      (rank c (refined C) (.stmt (.decl T x (some (.call "address" [.name y])))) sc) := by
  refine not_falls (fun _ => flat rfl rfl rfl (List.forall_mem_cons.mpr ⟨?_, nofun⟩)) (not_drop rfl rfl ?_)
  · exact Nat.le_of_eq (congrArg (· + _) ((scheme_call _).1.trans (scheme_call _).2.symm))
  · have := RankPotential.unit_le_reserve (C := C) "address" 1
    have := RankPotential.sixteen_le_unit (C := C)
    show 1 + max (max (hoistCost C (.call "address" [.name y])) 0) 0 ≤ RankPotential.callCost C sc _ _
    rw [show hoistCost C (.call "address" [.name y]) = 8 + max 1 0 by simp only [hoistCost, true_or, if_true]; rfl,
      RankPotential.callCost, if_neg (by simp [free]), RankPotential.call_weight, List.length_singleton]
    show _ ≤ _ + max 1 0 - 1
    omega

omit [FreshNames] in
/-- **`Covers` is needed**: a dispatch of a local `f` on a function `g` that costs more in the leading
count rises, whatever the last component. -/
theorem covers_needed {f g : String} (x : String) (free : sc.funs.all (·.1 != f) = true)
    (known : sc.funs.any (·.1 == g) = true) (more : c .leading sc f < c .leading sc g) (some : 1 ≤ C.funs.length) :
    ¬ CallBelow C sc f [] fun i => WellFoundedRelation.rel (rank c q i sc)
      (rank c q (.stmt (.assign (.name x) (.call f []))) sc) := fun h => by
  have low := h.tree (.name f) [] (.inr ⟨free, rfl, rfl⟩) (.name f) "y" .revert [] [(g, 0)] (.inl rfl) rfl some
    (by simpa using known) List.mem_cons_self
  have call (e : String) : exprPotential (even c .leading sc).w (.call e []) = c .leading sc e := rfl
  have parent : value (even c .leading) (.stmt (.assign (.name x) (.call f []))) sc ≤ c .leading sc f :=
    flat rfl rfl rfl (List.forall_mem_cons.mpr ⟨name_le x, List.forall_mem_cons.mpr ⟨Nat.le_of_eq (call f), nofun⟩⟩)
  have child : c .leading sc g ≤ value (even c .leading)
      (.stmt (CallArm.memoryChain (.name f) "y" ([].map .name) .revert [(g, 0)])) sc :=
    Nat.le_trans (Nat.le_trans (Nat.le_of_eq (call g).symm) (own_le (s := .assign (.name "y") (.call g []))
      (List.mem_cons_of_mem _ List.mem_cons_self))) (nested_le List.mem_cons_self List.mem_cons_self rfl)
  have rise := Nat.not_lt.mpr (Nat.le_trans parent (Nat.le_trans (Nat.le_of_lt more) child))
  rcases rel_iff.mp low with h | ⟨h, _⟩
  · rcases rel_iff.mp h with h | ⟨h, _⟩
    · exact rise h
    · exact Nat.not_lt.mpr parent (Nat.lt_of_lt_of_le more (Nat.le_trans child (Nat.le_of_eq h)))
  · exact Nat.not_lt.mpr parent (Nat.lt_of_lt_of_le more (Nat.le_trans child (Nat.le_of_eq (congrArg Prod.fst h))))
end Rises

/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementWrites.reserved_suits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms reserved_suits
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementWrites.declInit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms declInit
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementWrites.assign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms assign
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementWrites.opAssignOther' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms opAssignOther
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementWrites.pushOpAssignUnchecked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pushOpAssignUnchecked
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementWrites.pushIncDecUnchecked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pushIncDecUnchecked
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementWrites.declInit_refined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms declInit_refined
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementWrites.assign_refined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms assign_refined
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementWrites.declared_drops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms declared_drops
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementWrites.assign_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms assign_fails
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementWrites.rewritten_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rewritten_fails
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementWrites.pushIncDec_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pushIncDec_fails
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementWrites.pushOpAssign_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pushOpAssign_fails
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementWrites.declInit_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms declInit_fails
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementWrites.address_rises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms address_rises
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementWrites.covers_needed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms covers_needed

end Solidity.ElabKnotLaws.RankClosed.EntryStatementWrites

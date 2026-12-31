import Solidity.Correctness.Elab.KnotStable.RankClosed.DecodeDeclaredSlice
import Solidity.Correctness.Elab.KnotStable.RankClosed.DispatchReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.RefinedPotential
import Solidity.Correctness.Elab.KnotStable.RankClosed.SliceGeneratedReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementAssignGeneralOrder
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementOpAssignGeneralOrder
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementUncheckedPushGeneralOrder

/-!
# Assignments and push updates where a head costs what its call does
`rank c q` is the leading count, the payment, then a last component `q`; in both schemes the head of a name costs what
its call does (`headed`), at charges `c` that may read the scope. `Suits` lists what is used of `c`; `reserved_suits`
has it at `leadV2` with reserve 1 and `sliced hoistWeights.call` with reserve 3, if `#callValue` is reserved, no name
that the passes write is, and `keep` holds, which stays a hypothesis.
* **Neither charge rises** at an operand or right-hand side (`requests_low`, `reaches_low`), at a call left of it
  (`called_low`), at the rewritten assignment of a wrapping operator (`rewritten_low`) and at an unchecked push but for
  `**` (`pushes_low`). `called_low` needs `Covers`: a callee with no declaration costs as much as each function in
  scope, as a reserved name does (`reserved_most`). Without it a dispatch can rise (`covers_needed`), as at casts.
* **The fields** `declInit`, `assign`, `opAssignOther` and, in unchecked scopes only, `pushOpAssignUnchecked` (not
  `**`) and `pushIncDecUnchecked` need `Suits`, `WithinV2` and `Last` (`q` drops at ties), `assign` also `Covers`.
* **At `q = refined C`**, with outputs `Within C`, all that `declInit` and `assign` may request for a right-hand side
  costs no more than its hoist (`reaches_refined`, `called_refined`), the second not for a call of `address` or a byte
  literal. That this hoist drops below the statement is not proved here.
* **`refined C` does not drop**, and a premise of the general order is false, at `z = f(…);`, `f` declared but not
  `#callValue`, `address` or a byte literal (`assign_fails`), at `u addW= v;` on `int8` if a name is an output of
  itself (`rewritten_fails`), and at `b.push()++`, `b.push()--` and `b.push() op= k`, `k` a literal
  (`pushIncDec_fails`, `pushOpAssign_fails`), each push and call if the passes keep it, as `a.push()++` (`push_kept`).
The fields themselves are not refuted, and `Solidity.Goals.elabKernelTotal` is not proved.
-/
namespace Solidity.ElabKnotLaws.RankClosed.EntryStatementWrites
open Semantics ElabV2 ElabV3 ElabAgree ElabAgree.CallDispatchConditional DispatchReserve
open ElabAgree.StmtDecreases (Prepared Passed Pushes Left Reaches Rewrites isCall stepOp CallBelow)
open HoistCallTailDecreases (Requests Output Callee)
open TryPushCodings (Written)
open OutputCodings (count callWeights)
open RankPotential (Within weight weights hoistCost stmtCost potential)
open FreshCallValue (refined)
open AnyHoistV2 (WithinV2)
open ElabNarrowBounds (obs_pure obs_any)
open StmtArmConditional (StmtSelectedDecreasesAt)
local infix:50 " ≺ " => WellFoundedRelation.rel

/-! ## The rank -/
/-- Charges for the two components, which may read the scope. -/
abbrev Charges := Part → ElabScope → String → Nat
/-- **The scheme of a component whose heads cost what its calls do.** -/
abbrev headed (c : Charges) (p : Part) (sc : ElabScope) : Scheme := scheme (c p sc) (c p sc) p
/-- The common rank: the leading count, the payment, and a last component `q`. -/
abbrev rank (c : Charges) (q : Call → ElabScope → Nat) : Call → ElabScope → (Nat × Nat) × Nat :=
  StatementLexLift.pair (StatementLexLift.pair (value (headed c .leading)) (value (headed c .payment))) q
/-- **What the comparisons use of the charges**: the names that the passes write are free, no name
costs more than `#callValue`, and a hoisted value costs no more than its source. -/
structure Suits (R : RawExpr → RawExpr → Prop) (c : Charges) : Prop where
  written : ∀ p sc f, Written f → c p sc f = 0
  reserve : ∀ p sc f, c p sc f ≤ c p sc callValueName
  keep : ∀ p sc e a, R e a → exprPotential (headed c p sc).w a ≤ exprPotential (headed c p sc).w e
/-- The charges `u` with the reserves 1 and 3 at the names in `K sc`. -/
noncomputable def reserved (K : ElabScope → String → Prop) (u : Charges) : Charges
  | .leading, sc => charge (K sc) 1 (u .leading sc)
  | .payment, sc => charge (K sc) 3 (u .payment sc)
/-- The landed charges of the two components, without a reserve. -/
def landed : Charges
  | .leading => DecodeDeclaredSlice.leadV2
  | .payment => fun _ => SlicePayment.sliced LoopPayment.hoistWeights.call
/-- **At a reserved name nothing costs more**, if the reserves bound the charges. -/
theorem reserved_most {K : ElabScope → String → Prop} {u : Charges} {sc : ElabScope} {f : String} (h : K sc f)
    (low : ∀ g, u .leading sc g ≤ 1 ∧ u .payment sc g ≤ 3) (p : Part) (g : String) :
    reserved K u p sc g ≤ reserved K u p sc f := by
  have := low g
  cases p <;> simp only [reserved] <;> rw [charge.eq_def _ _ _ f, if_pos h]
  · have := (charge_le (K := K sc) (r := 3) (u .payment sc) g).2; omega
  · have := (charge_le (K := K sc) (r := 1) (u .leading sc) g).2; omega
/-- **The landed charges meet the conditions** with a reserve at any names that include `#callValue` and
none that the passes write; that hoisted values keep them stays a hypothesis. -/
theorem reserved_suits {R : RawExpr → RawExpr → Prop} {K : ElabScope → String → Prop}
    (mem : ∀ sc, K sc callValueName) (out : ∀ sc f, Written f → ¬ K sc f)
    (keep : ∀ p sc e a, R e a → exprPotential (headed (reserved K landed) p sc).w a ≤
      exprPotential (headed (reserved K landed) p sc).w e) : Suits R (reserved K landed) := by
  refine ⟨fun p sc f h => ?_, fun p sc f => reserved_most (mem sc)
    (fun g => ⟨DecodeDeclaredSlice.leadV2_le_one sc g, (charges_low (sc := sc) g).2⟩) p f, keep⟩
  cases p <;> refine (if_neg (out sc f h)).trans ?_
  · exact (Classical.em (f = bytesLitName)).elim
      (fun eq => eq ▸ LoopPaymentCharges.charges_sliced.literal) (PassPaymentCharges.sliced_free.free f h)
  · have coder := PassCodings.coding_unwritten h
    exact (DecodeDeclaredSlice.leadV2_other fun three => coder <|
      (by decide : ∀ g ∈ ["abi.decode", abiDecodeName, "#sliceDecode"], g ∈ CallCodings.coders) f three).trans
      (LeadingCount.lead_other coder)
variable {C : Contract} {R : RawExpr → RawExpr → Prop} {c : Charges} {q : Call → ElabScope → Nat}
  {sc : ElabScope} {s : RawStmt} {i : Call} {p : Part} {n : Nat}
local notation "cost" e:max => exprPotential (Scheme.w (headed c p sc)) e
/-- What is left to the last component at `i`: a drop where both charges tie. -/
def Last (c : Charges) (q : Call → ElabScope → Nat) (sc : ElabScope) (s : RawStmt) (i : Call) : Prop :=
  (∀ p, value (headed c p) i sc = value (headed c p) (.stmt s) sc) → q i sc < q (.stmt s) sc
/-- **The comparison at the rank**: no charge rises, and the last component drops where both tie. -/
theorem falls (low : ∀ p, value (headed c p) i sc ≤ value (headed c p) (.stmt s) sc) (last : Last c q sc s i) :
    rank c q i sc ≺ rank c q (.stmt s) sc := by
  have a := low .leading; have b := low .payment
  refine StatementLexLift.rel_iff.mpr ?_
  by_cases tie : ∀ p, value (headed c p) i sc = value (headed c p) (.stmt s) sc
  · exact .of_stays (NestedOrdinaryOutside.stays_pair_iff.mpr (.inr ⟨a, b⟩)) (last tie)
  · refine .inl (StatementLexLift.rel_iff.mpr ((Nat.lt_or_eq_of_le a).imp id fun a =>
      ⟨a, (Nat.lt_or_eq_of_le b).resolve_right fun b => tie fun | .leading => a | .payment => b⟩))
/-- Where neither charge drops and the last component does not, the comparison is false. -/
theorem not_falls (high : ∀ p, value (headed c p) (.stmt s) sc ≤ value (headed c p) i sc)
    (last : q (.stmt s) sc ≤ q i sc) : ¬ rank c q i sc ≺ rank c q (.stmt s) sc := fun h =>
  (StatementLexLift.rel_iff.mp h).elim (fun h => (StatementLexLift.rel_iff.mp h).elim
    (absurd · (Nat.not_lt.mpr (high .leading))) fun h => absurd h.2 (Nat.not_lt.mpr (high .payment)))
    fun h => absurd h.2 (Nat.not_lt.mpr last)
/-! ## The two charges do not rise -/
theorem headed_light : Light (headed c p sc) := scheme_light ..
private theorem flat {t : RawStmt} (count : ElabLoopMeasure.stmtCount t = 0) (none : roots t = [])
    (blocks : t.blocks = []) (all : ∀ e ∈ t.exprs, cost e ≤ n) : value (headed c p) (.stmt t) sc ≤ n :=
  Fits.value ⟨count, weight_le.mpr ⟨all, by rw [none]; exact Nat.zero_le _, by rw [blocks]; exact nofun⟩⟩
private theorem name_le (x : String) : cost (.name x) ≤ n := Nat.le_trans (Nat.le_of_eq headed_light.atom) (Nat.zero_le _)
private theorem names_free (ys : List String) : exprPotentials (headed c p sc).w (ys.map .name) = 0 :=
  Nat.le_zero.mp <| potentials_le _ _ _ fun e he => by obtain ⟨z, _, rfl⟩ := List.mem_map.mp he; exact name_le z
private theorem second {a b : RawExpr} : b ∈ [a, b] := .tail _ (.head _)
private theorem both {P : RawExpr → Prop} {a b : RawExpr} (ha : P a) (hb : P b) : ∀ e ∈ [a, b], P e := by simp [ha, hb]
private theorem own_le {e : RawExpr} (h : e ∈ s.exprs) : cost e ≤ value (headed c p) (.stmt s) sc :=
  Nat.le_trans ((weight_le.mp (Nat.le_refl _)).1 e h) (Nat.le_add_right _ _)
/-- Hoisting an expression requests hoists, and statements without a call statement in them. -/
theorem requests_shape {e : RawExpr} (h : Requests C R e i) :
    (∃ a, i = .hoist a) ∨ ∃ t, i = .stmt t ∧ t.flatMapDeep roots = [] := by
  induction h with
  | call | named => exact .inl ⟨_, rfl⟩
  | operand _ _ ih => exact ih
  | generated g =>
    refine .inr ⟨_, rfl, ?_⟩
    cases g
    case power hs =>
      simp only [HoistCallTailDecreases.powerBlock, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl <;> simp [RawStmt.flatMapDeep_eq, roots, RawStmt.blocks]
    case shortCircuit hs | ternary hs =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;> simp [RawStmt.flatMapDeep_eq, roots, RawStmt.blocks]
    all_goals simp [RawStmt.flatMapDeep_eq, roots, RawStmt.blocks]
private theorem narrow_count [FreshNames] {c : String → Nat} (free : ∀ f, Written f → c f = 0) (unc : Bool)
    (Γ : ECtx) (e : RawExpr) : ElabNarrowBounds.Obs (narrowWrapNode C unc Γ e) (count c · ≤ count c e) := by
  have type (p n) : c (tyName p n) = 0 := free _ (.type p n)
  have word : c "uint" = 0 ∧ c "int" = 0 := ⟨free _ (.fixed (by decide)), free _ (.fixed (by decide))⟩
  unfold narrowWrapNode; dsimp only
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
section Charges
variable (H : Suits R c)
include H
private theorem conditions (sc : ElabScope) : TryPushCodings.Conditions (count (c .leading sc)) :=
  TryPushCodings.count_conditions fun f h => H.written .leading sc f h
private theorem writes (sc : ElabScope) : PassPaymentCharges.FreeWrites (c .payment sc) :=
  ⟨fun f h _ => H.written .payment sc f h⟩
/-- **What hoisting an expression requests costs no more than the expression.** -/
theorem requests_low {e : RawExpr} (h : Requests C R e i) : value (headed c p) i sc ≤ cost e := by
  have count := TryPushCodings.requests_le (conditions H sc) (H.keep .leading sc) h
  have pay := StatementLexLift.stays_nat_iff.mp (LoopPaymentCharges.requests_stays (sc := sc) (sc' := sc)
    (H.written .payment sc _ (.fixed (by decide))) (H.keep .payment sc) h)
  rcases requests_shape h with ⟨a, rfl⟩ | ⟨t, rfl, none⟩ <;> cases p <;> first | exact pay | exact count | skip
  · exact Nat.le_trans (Nat.le_of_eq (SliceGeneratedReserve.payment_eq none)) pay
  · exact Nat.le_trans (Nat.le_of_eq (SliceGeneratedReserve.leading_eq none)) count
theorem reaches_low {r : RawExpr} (h : Reaches C R r i) : value (headed c p) i sc ≤ cost r := by
  rcases h with h | ⟨f, args, rfl, ⟨a, ha, h⟩ | ⟨T, y, x, rfl⟩⟩
  · exact requests_low H h
  · exact Nat.le_trans (requests_low H h) (Nat.le_trans (argument_le _ ha) (Nat.le_add_left _ _))
  · exact flat rfl rfl rfl (List.forall_mem_cons.mpr ⟨name_le x, nofun⟩)
private theorem output_low {a b : RawExpr} (h : Output R a b) : cost b ≤ cost a :=
  h.elim (fun ⟨x, eq⟩ => eq ▸ name_le x) (H.keep p sc _ _)
/-- **A call left on the right costs no more than the prepared right-hand side.** -/
theorem left_low {r : RawExpr} {f : String} {as : List RawExpr} (h : Left R r (.call f as)) :
    cost (.call f as) ≤ cost r := by
  rcases h with ⟨_, h⟩ | ⟨⟨⟩⟩ | ⟨g, args, _, rfl, ⟨⟩, prep, _⟩
  · exact H.keep p sc _ _ h
  · refine Nat.add_le_add_left (potentials_le _ _ _ fun b hb => ?_) _
    exact (prep b hb).elim (argument_le _ ·) fun ⟨a, ha, h⟩ => Nat.le_trans (output_low H h) (argument_le _ ha)
/-- Where a call of `f` may dispatch as a local, no function in scope costs more than `f`. -/
def Covers (c : Charges) (sc : ElabScope) (f : String) : Prop :=
  sc.funs.all (·.1 != f) = true → ∀ g, sc.funs.any (·.1 == g) = true → ∀ p, c p sc g ≤ c p sc f
/-- **Binding the result of a call left on the right costs no more than the call.** The `.callRet` costs
what the call does; a capture costs an operand; a dispatch chain is paid by the head. -/
theorem called_low [FreshNames] {f : String} {as : List RawExpr} (cover : Covers c sc f)
    (parent : cost (.call f as) ≤ n) : CallBelow C sc f as fun i => value (headed c p) i sc ≤ n := by
  have call (g) : (headed c p sc).w.call g = c p sc g := (scheme_call g).1
  have parent' : c p sc f + exprPotentials (headed c p sc).w as ≤ n := call f ▸ parent
  have operand {h : RawExpr} {rest : List RawExpr} (callee : Callee sc f as h rest) {e : RawExpr}
      (he : e = h ∨ e ∈ rest ∨ ∃ z, e = .name z) : cost e ≤ n := by
    have : CallArm.Operand as e := by
      rcases callee with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> rcases he with rfl | he | he <;> simp_all [CallArm.Operand]
    exact this.elim (fun he => by have := argument_le (headed c p sc).w he; omega) fun ⟨z, eq⟩ => eq ▸ name_le z
  refine ⟨fun res w => Nat.le_trans (hoist_callRet_iff.mpr ?_) parent, fun h rest callee T y e s he hs => ?_,
    fun h rest callee tag dst fail ys cands ht _ _ known hf => ?_⟩
  · exact Nat.le_of_eq ((scheme_call f).2.trans (call f).symm)
  · have := operand callee he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> exact flat rfl rfl rfl (by simp [RawStmt.exprs, this])
  · refine chain_le headed_light (body := fun g => .assign (.name dst) (.call g (ys.map .name)))
      (operand callee ht) cands (fun a ha => ⟨rfl, weight_le.mpr ⟨?_, Nat.zero_le _, nofun⟩⟩)
      (fail_le headed_light ?_ (by simpa using hf))
    · have paid : c p sc a.1 ≤ c p sc f := by
        rcases callee with ⟨rfl, _⟩ | ⟨free, _, _⟩
        · exact H.reserve p sc _
        · exact cover free _ (known a ha) p
      refine both (name_le dst) ?_
      rw [exprPotential, call, names_free]; omega
    · rw [call, H.written p sc _ (.fixed (by decide))]; exact Nat.zero_le _
variable [FreshNames] {Γ : ECtx} {s' : RawStmt} {e : RawExpr}
/-- **An expression after the passes costs no more than the statement before them**; only the first three
run before an unchecked push is written. -/
theorem prepared_low (prep : Prepared C sc Γ s s' ∨ Passed C sc Γ s s') (h : e ∈ s'.exprs) :
    cost e ≤ value (headed c p) (.stmt s) sc := by
  suffices low : LoopCodings.peak (exprPotential (headed c p sc).w) s' ≤ LoopCodings.peak (exprPotential _) s from
    Nat.le_trans ((LoopCodings.peak_le.mp low).1 e h) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_add_right _ _))
  cases p <;> rcases prep with prep | prep
  · exact PassPaymentCharges.prepared_peak (writes H sc) prep
  · exact PassPaymentCharges.passes_keep (writes H sc) sc s s' prep
  · exact PassCodings.prepared_peak (conditions H sc) prep
  · exact (PassCodings.loopPrepared_kept (conditions H sc) prep).peak
omit [FreshNames] in
/-- **What an unchecked push writes** costs no more than the array and the operand, except at `**`,
where the payment charges `0 ** r`. -/
theorem pushes_low {op : BinOp} {b r : RawExpr} {t : RawStmt} (h : Pushes op b r t) (power : op ≠ .pow)
    (hb : cost b ≤ n) (hr : cost r ≤ n) : value (headed c p) (.stmt t) sc ≤ n := by
  have L : Light (headed c p sc) := headed_light
  have free : (headed c p sc).w.unary = 0 ∧ (headed c p sc).w.ternary = 0 := by cases p <;> exact ⟨rfl, rfl⟩
  have arg {v : RawExpr} (h : StmtDecreases.Operand r v) : cost v ≤ n := by
    rcases h with ⟨a, m, rfl⟩ | ⟨y, rfl⟩
    · simp only [exprPotential, exprPotentials, (scheme_call _).1, H.written p sc _ (.type a m)]; omega
    · exact name_le y
  cases h with
  | capture => exact flat rfl rfl rfl (List.forall_mem_cons.mpr ⟨hr, nofun⟩)
  | push v =>
    refine flat rfl (by cases b <;> simp [roots, builtinMember]) rfl (both
      (by simpa only [exprPotential, free.1, Nat.zero_add] using hb) ?_)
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
    (left : cost l ≤ n) (right : cost r ≤ n) : value (headed c p) (.stmt (.assign l₂ e)) sc ≤ n := by
  have left := Nat.le_trans (H.keep p sc _ _ hl) left
  have right := Nat.le_trans (output_low H (sc := sc) (p := p) hr) right
  have node : cost e ≤ cost (.binop op l₂ r₂) := by
    cases p
    · exact PassPaymentCharges.narrowNode_keep (writes H sc) _ _ _ run
    · exact narrow_count (C := C) (H.written .leading sc) _ _ _ _ run
  simp only [exprPotential, headed_light.binary op (by rintro rfl; cases rewrites)] at node
  exact flat rfl rfl rfl (both left (Nat.le_trans node (by omega)))
end Charges
/-! ## The last component -/
/-- What hoisting an expression requests drops to its hoist, or is it. -/
theorem requests_refined {e : RawExpr} (h : Requests C (Within C) e i) : refined C i sc ≤ refined C (.hoist e) sc := by
  by_cases call : ∃ f args, e = .call f args
  · obtain ⟨f, args, rfl⟩ := call
    rcases h with _ | _ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
    exact Nat.le_refl _
  · exact Nat.le_of_lt (RefinedPotential.transfer_hoist
      ((RankPotential.ReceiverPush.request_cost h).2 fun f args eq => call ⟨f, args, eq⟩))
private theorem left_weight {e : RawExpr} {f : String} {as : List RawExpr} (h : Left (Within C) e (.call f as)) :
    weight C (.call f as) ≤ weight C e := by
  rcases h with ⟨_, h⟩ | ⟨⟨⟩⟩ | ⟨g, args, _, rfl, ⟨⟩, prep, len⟩
  · exact h
  · have := RankPotential.ReceiverPush.prepared_weights prep
    simp only [RankPotential.call_weight, RankPotential.callReserve]
    split <;> omega
/-- **What a right-hand side may request drops to its hoist in `refined C`.** -/
theorem reaches_refined {e : RawExpr} (h : Reaches C (Within C) e i) : refined C i sc ≤ refined C (.hoist e) sc := by
  rcases h with h | ⟨f, args, rfl, ⟨a, ha, h⟩ | ⟨T, y, x, rfl⟩⟩
  · exact requests_refined h
  · exact Nat.le_of_lt (RefinedPotential.transfer_hoist ((RankPotential.potential_tailBounds C).argument _ _ _ _ _ ha h))
  · exact Nat.le_of_lt (RefinedPotential.transfer_hoist ((RankPotential.potential_tailBounds C).lateCopy ..))
/-- **Binding a call left of the right-hand side drops to its hoist too**, at every flag, but for a call
of `address` or a byte literal, whose hoist owes less than its weight. -/
theorem called_refined {e : RawExpr} {f : String} {as : List RawExpr}
    (late : ∀ g args, e = .call g args → ¬ RankPotential.Early g args) (left : Left (Within C) e (.call f as)) :
    (∀ res w t k rn sf, refined C (.callRet f as res w t k rn sf) sc < refined C (.hoist e) sc) ∧
      CallBelow C sc f as fun i => refined C i sc < refined C (.hoist e) sc := by
  have full : hoistCost C e = weight C e := by
    cases e <;> try rfl
    exact if_neg (late _ _ rfl)
  have strict {i} (low : potential C i sc < weight C (.call f as)) : refined C i sc < refined C (.hoist e) sc :=
    RefinedPotential.transfer_hoist (Nat.lt_of_lt_of_le low (Nat.le_trans (left_weight left) (Nat.le_of_eq full.symm)))
  have ret res w t k rn sf : refined C (.callRet f as res w t k rn sf) sc < refined C (.hoist e) sc :=
    strict (RankPotential.ReceiverPush.callCost_lt_weight f as)
  refine ⟨ret, fun res w => ret .., fun h rest callee T y a s ha hs => ?_,
    fun h rest callee tag dst fail ys cands ht _ count known hf => ?_⟩
  · exact strict (Nat.lt_of_lt_of_le ((RankPotential.potential_tailBounds C).dispatchCapture _ _ _ _ _ callee T y
      _ _ ha hs) (RankPotential.hoistCost_le (.call f as)))
  · have chain := RankPotential.tree_cost (C := C) (tag := tag) (dst := dst) (by simpa using hf)
      (RankPotential.names_weights ys) cands known
    have : weight C tag ≤ max 1 (weights C as) := by
      have own {a} (h : a ∈ as) := RankPotential.weight_le_weights (C := C) h
      rcases callee with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> rcases ht with rfl | ht | ⟨z, rfl⟩ <;>
        first | exact Nat.le_max_left _ _ | exact Nat.le_trans (own (by simp_all)) (Nat.le_max_right _ _)
    have := RankPotential.unit_le_reserve (C := C) f as.length
    refine strict (show stmtCost C sc _ < _ from ?_)
    rw [RankPotential.call_weight]; unfold RankPotential.unit at this; omega
/-! ## The fields -/
section Fields
variable [FreshNames] [DecidableRel (WellFoundedRelation.rel (α := (Nat × Nat) × Nat))]
/-- **`declInit`** at the rank: what is left to `q` is a drop where both charges tie. -/
theorem declInit (out : WithinV2 C R (rank c q)) (H : Suits R c) (T : RawTy) (x : String) (r : RawExpr) (st memo)
    (last : ∀ Γ r', Prepared C sc Γ (.decl T x (some r)) (.decl T x (some r')) →
      (∀ i, Reaches C R r' i → Last c q sc (.decl T x (some r)) i) ∧ ∀ f as, Left R r' (.call f as) →
        ∀ res w, Last c q sc (.decl T x (some r)) (.callRet f as res w false false true false)) :
    StmtSelectedDecreasesAt C (rank c q) (.decl T x (some r)) sc st memo :=
  StatementAssignGeneralOrder.declInit out T x r sc st memo
    (fun Γ r' prep i h => falls (fun _ => Nat.le_trans (reaches_low H h) (prepared_low H (.inl prep) (.head _)))
      ((last Γ r' prep).1 i h))
    fun Γ r' prep f as left res w => falls (fun _ => Nat.le_trans (hoist_callRet_iff.mpr (Nat.le_of_eq
      ((scheme_call f).2.trans (scheme_call f).1.symm))) (Nat.le_trans (left_low H left)
        (prepared_low H (.inl prep) (.head _)))) ((last Γ r' prep).2 f as left res w)
/-- **`assign`** at the rank. -/
theorem assign (out : WithinV2 C R (rank c q)) (H : Suits R c) (l r : RawExpr) (st memo)
    (last : ∀ Γ l' r', Prepared C sc Γ (.assign l r) (.assign l' r') →
      (∀ i, Requests C R l' i ∨ Reaches C R r' i → Last c q sc (.assign l r) i) ∧
      ∀ f as, Left R r' (.call f as) → Covers c sc f ∧ CallBelow C sc f as (Last c q sc (.assign l r))) :
    StmtSelectedDecreasesAt C (rank c q) (.assign l r) sc st memo := by
  refine StatementAssignGeneralOrder.assign out l r sc st memo (fun Γ l' r' prep i h => falls (fun _ => h.elim
    (fun h => Nat.le_trans (requests_low H h) (prepared_low H (.inl prep) (.head _))) fun h => Nat.le_trans
      (reaches_low H h) (prepared_low H (.inl prep) second)) ((last Γ l' r' prep).1 i h))
    fun Γ l' r' prep f as left => ?_
  have ⟨cover, B⟩ := (last Γ l' r' prep).2 f as left
  have A (p) := called_low (C := C) (p := p) H cover (Nat.le_trans (left_low H left) (prepared_low H (.inl prep) second))
  exact ⟨fun res w => falls (fun p => (A p).result res w) (B.result res w),
    fun _ _ k T y _ _ he hs => falls (fun p => (A p).capture _ _ k T y _ _ he hs) (B.capture _ _ k T y _ _ he hs),
    fun _ _ k _ dst _ ys _ ht len n known hf => falls (fun p => (A p).tree _ _ k _ dst _ ys _ ht len n known hf)
      (B.tree _ _ k _ dst _ ys _ ht len n known hf)⟩
/-- **`opAssignOther`** at the rank: the operands, and the assignment that a wrapping operator becomes. -/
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
  StatementOpAssignGeneralOrder.opAssignOther out
    ⟨fun op l r sc Γ l' r' other prep i h => falls (fun _ => Nat.le_trans (requests_low H h)
      (prepared_low H (.inl prep) (.head _))) (last op l r sc Γ l' r' other prep i (.inl h)),
    fun op l r sc Γ l' r' other prep i h => falls (fun _ => Nat.le_trans (requests_low H h)
      (prepared_low H (.inl prep) second)) (last op l r sc Γ l' r' other prep i (.inr h)),
    fun op l r sc Γ l' r' other rewrites prep l₂ r₂ Γ' e hl hr run called => falls (fun _ => rewritten_low H rewrites
      hl hr run (prepared_low H (.inl prep) (.head _)) (prepared_low H (.inl prep) second))
      (rewritten op l r sc Γ l' r' other rewrites prep l₂ r₂ Γ' e hl hr run called)⟩
/-- **`pushOpAssign`** in an unchecked scope, at every operator but `**`. -/
theorem pushOpAssignUnchecked (out : WithinV2 C R (rank c q)) (H : Suits R c) (op : BinOp) (b r : RawExpr)
    (st memo) (wraps : sc.unchecked = true) (power : op ≠ .pow)
    (last : ∀ Γ b' r', Passed C sc Γ (.pushOpAssign op b r) (.pushOpAssign op b' r') →
      ∀ t, Pushes op b' r' t → Last c q sc (.pushOpAssign op b r) (.stmt t)) :
    StmtSelectedDecreasesAt C (rank c q) (.pushOpAssign op b r) sc st memo :=
  StatementUncheckedPushGeneralOrder.pushOpAssignUnchecked out op b r sc st memo wraps
    fun Γ b' r' prep t h => falls (fun _ => pushes_low H h power (prepared_low H (.inr prep) (.head _))
      (prepared_low H (.inr prep) second)) (last Γ b' r' prep t h)
/-- **`pushIncDec`** in an unchecked scope. -/
theorem pushIncDecUnchecked (out : WithinV2 C R (rank c q)) (H : Suits R c) (step : IncDec) (b : RawExpr)
    (st memo) (wraps : sc.unchecked = true)
    (last : ∀ Γ b', Passed C sc Γ (.pushIncDec step b) (.pushIncDec step b') →
      ∀ t, Pushes (stepOp step) b' (.num 1) t → Last c q sc (.pushIncDec step b) (.stmt t)) :
    StmtSelectedDecreasesAt C (rank c q) (.pushIncDec step b) sc st memo :=
  StatementUncheckedPushGeneralOrder.pushIncDecUnchecked out step b sc st memo wraps
    fun Γ b' prep t h => falls (fun _ => pushes_low H h (by cases step <;> exact nofun)
      (prepared_low H (.inr prep) (.head _))
      (name_le "")) (last Γ b' prep t h)
end Fields
/-! ## Where the comparison is false -/
section Rises
variable [FreshNames]
omit [FreshNames] in
private theorem not_drop (plain : FreshCallValue.selfCall? s = none) (slack : RefinedPotential.slack i sc = 0)
    (low : potential C (.stmt s) sc ≤ potential C i sc) : refined C (.stmt s) sc ≤ refined C i sc :=
  Nat.not_lt.mp fun h => by have := (RefinedPotential.stmt_iff plain).mp h; omega
/-- **The premise `low` of `StatementAssignGeneralOrder.assign` is false at `z = f(…);`**, with `f` declared but not
`#callValue`, `address` or a byte literal, if the passes keep it: the whole call's hoist is not below the statement.
`hoistStmtWith` requests it for a state variable (`hoistAssign`); for a value local, only the arguments of such `f`. -/
theorem assign_fails {Γ : ECtx} {z f : String} {args : List RawExpr} (other : f ≠ callValueName)
    (known : sc.funs.any (·.1 == f) = true) (late : ¬ RankPotential.Early f args)
    (kept : Prepared C sc Γ (.assign (.name z) (.call f args)) (.assign (.name z) (.call f args))) :
    ¬ ∀ Γ l' r', Prepared C sc Γ (.assign (.name z) (.call f args)) (.assign l' r') →
      ∀ i, Requests C R l' i ∨ Reaches C R r' i →
        rank c (refined C) i sc ≺ rank c (refined C) (.stmt (.assign (.name z) (.call f args))) sc := fun h => by
  refine not_falls (i := .hoist (.call f args)) (s := .assign (.name z) (.call f args))
    (fun _ => flat rfl rfl rfl (both (name_le z) (Nat.le_refl _)))
    (not_drop (if_neg other) (if_neg fun h => other h.1) ?_) (h _ _ _ kept _ (.inr (.inl (.call f args))))
  have := RankPotential.unit_le_reserve (C := C) f args.length; have := RankPotential.sixteen_le_unit (C := C)
  have : RankPotential.charge C sc true (.call f args) ≤ 8 + weights C args := by
    simp only [RankPotential.charge, RankPotential.root, known, or_true, if_true]; split <;> omega
  show 1 + max (max 1 (max (RankPotential.charge C sc true (.call f args)) 0)) 0 ≤ hoistCost C (.call f args)
  rw [hoistCost, if_neg (show ¬(_ ∨ _) from late), RankPotential.call_weight]; omega
/-- Two locals of type `int8`, and the sum of their words. -/
private abbrev signed : ECtx := [("u", .val .int 8 []), ("v", .val .int 8 [])]
private abbrev words : List RawExpr := [.binop .addW (.call "uint" [.name "u"]) (.call "uint" [.name "v"])]
/-- **The rewritten assignment does not drop**: at `u addW= v;` on `int8` locals it is
`u = int8(uint(u) addW uint(v));`, and neither charge drops. Outputs must allow a name for itself. -/
theorem rewritten_fails (named : ∀ x, R (.name x) (.name x)) (sc : ElabScope) :
    ¬ StatementOpAssignGeneralOrder.SiteComparisons C R (rank c (refined C)) := fun h => by
  let s : RawStmt := .opAssign .addW (.name "u") (.name "v")
  have target : bytesOf? C signed (.name "u") = none := by rw [bytesOf?_name]; simp [localBytes?, lookupBy, LocalTy.shape]
  have prep : Prepared C sc signed s s := by
    refine ⟨s, s, s, rfl, ?_, ?_, ?_⟩
    · simp only [s, RawStmt.mapExprsM, fnPure_other]; rfl
    · simp only [s, bytesStmt, RawStmt.mapExprsM, bytesPure_other, pure_bind]
      simp only [bind, Except.bind, pure, Except.pure, target, toBytesAt?]
    · simp only [s, RawStmt.mapExprsM, narrowPure_other]; rfl
  have run : narrowWrapNode C sc.unchecked signed (.binop .addW (.name "u") (.name "v")) = .ok (.call "int8" words) := by
    simp [narrowWrapNode, show intTyOf C signed (.binop .addW (.name "u") (.name "v")) = some (.int, 8) from rfl]; rfl
  refine not_falls (s := s) (fun _ => flat rfl rfl rfl (both (name_le "u") (name_le "v"))) (not_drop rfl ?_ ?_)
    (h.rewritten .addW _ _ sc _ _ _ rfl rfl prep _ _ _ _ (named "u") (.inl ⟨"v", rfl⟩) run rfl)
  · simp [RefinedPotential.slack, FreshCallValue.selfCall?, callValueName]
  · have := RankPotential.unit_le_reserve (C := C) "int8" 1; have := RankPotential.sixteen_le_unit (C := C)
    have : 2 ≤ RankPotential.charge C sc true (.call "int8" words) := by
      simp only [RankPotential.charge, RankPotential.root, RankPotential.call_weight, List.length_singleton]
      split <;> (try simp only [if_true]) <;> (try split) <;> omega
    show 1 + max (max 1 (max 1 0)) 0 ≤ 1 + max (max 1 (max (RankPotential.charge C sc true _) 0)) 0; omega
omit [FreshNames] in
private theorem push_rises {t : RawStmt} {b v : RawExpr} (exprs : ∀ e ∈ t.exprs, e = b ∨ ∃ k, e = .num k)
    (flat' : ElabLoopMeasure.stmtCount t = 0 ∧ roots t = [] ∧ t.blocks = []) (own : FreshCallValue.selfCall? t = none)
    (low : stmtCost C sc t ≤ 2 + weight C b) :
    ¬ rank c (refined C) (.stmt (.call (.field b "push") [v])) sc ≺ rank c (refined C) (.stmt t) sc := by
  refine not_falls (fun _ => flat flat'.1 flat'.2.1 flat'.2.2 fun e he => ?_) (not_drop own rfl ?_)
  · rcases exprs e he with rfl | ⟨k, rfl⟩
    · refine Nat.le_trans ?_ (own_le (s := .call (.field e "push") [v]) (.head _))
      rw [exprPotential.eq_def _ (.field _ _)]; exact Nat.le_add_left _ _
    · exact name_le ""
  · refine Nat.le_trans low ?_
    show _ ≤ 1 + max (max (weight C (.field b "push")) _) 0; simp only [weight]; omega
/-- **The premise at an unchecked `b.push()++` or `b.push()--` is false** where the passes keep `b`: the
written `b.push(1)` does not drop in `refined C`, nor in either charge. -/
theorem pushIncDec_fails {Γ : ECtx} {b : RawExpr} (step : IncDec)
    (kept : Passed C sc Γ (.pushIncDec step b) (.pushIncDec step b)) :
    ¬ ∀ Γ b', Passed C sc Γ (.pushIncDec step b) (.pushIncDec step b') →
      ∀ t, Pushes (stepOp step) b' (.num 1) t →
        rank c (refined C) (.stmt t) sc ≺ rank c (refined C) (.stmt (.pushIncDec step b)) sc := fun h => by
  refine push_rises (by simp [RawStmt.exprs]) ⟨rfl, rfl, rfl⟩ rfl ?_ (h _ _ kept _ (.push (.num 1 rfl)))
  have := RankPotential.hoistCost_le (C := C) b
  show 1 + max (max (hoistCost C b) 0) 0 ≤ _; omega
/-- **So is the one at an unchecked `b.push() op= k`** with a literal `k`. -/
theorem pushOpAssign_fails {Γ : ECtx} {b : RawExpr} (op : BinOp) (k : Nat)
    (kept : Passed C sc Γ (.pushOpAssign op b (.num k)) (.pushOpAssign op b (.num k))) :
    ¬ ∀ Γ b' r', Passed C sc Γ (.pushOpAssign op b (.num k)) (.pushOpAssign op b' r') → ∀ t, Pushes op b' r' t →
        rank c (refined C) (.stmt t) sc ≺ rank c (refined C) (.stmt (.pushOpAssign op b (.num k))) sc := fun h => by
  refine push_rises (by simp [RawStmt.exprs]) ⟨rfl, rfl, rfl⟩ rfl ?_ (h _ _ _ kept _ (.push (.num 1 rfl)))
  have := RankPotential.hoistCost_le (C := C) b; have := RankPotential.weight_pos (C := C) b
  show 1 + max (max (hoistCost C b) (max 1 0)) 0 ≤ _; omega
/-- The passes keep the array `a`, in every context. -/
theorem push_kept (Γ : ECtx) (step : IncDec) :
    Passed C sc Γ (.pushIncDec step (.name "a")) (.pushIncDec step (.name "a")) := by
  refine ⟨.pushIncDec step (.name "a"), .pushIncDec step (.name "a"), rfl, ?_, ?_⟩
  · simp only [RawStmt.mapExprsM, fnPure_other]; rfl
  · simp only [bytesStmt, RawStmt.mapExprsM, bytesPure_other]; rfl
omit [FreshNames] in
/-- **`Covers` is needed**: a dispatch of an undeclared `f` at names, on a `g` in scope that costs more in the
leading count, does not drop, whatever `q`, if the contract has a function. A cast `f`, being free, is such a case. -/
theorem covers_needed {f g : String} (x : String) (ys : List String) (free : sc.funs.all (·.1 != f) = true)
    (known : sc.funs.any (·.1 == g) = true) (more : c .leading sc f < c .leading sc g) (some : 1 ≤ C.funs.length) :
    ¬ CallBelow C sc f (ys.map .name) fun i =>
      rank c q i sc ≺ rank c q (.stmt (.assign (.name x) (.call f (ys.map .name)))) sc := fun h => by
  have low := h.tree (.name f) _ (.inr ⟨free, rfl, rfl⟩) (.name f) "y" .revert ys [(g, 0)] (.inl rfl)
    (List.length_map _).symm some (by simpa using known) (.head _)
  have call (e : String) : exprPotential (headed c .leading sc).w (.call e (ys.map .name)) = c .leading sc e :=
    congrArg (c .leading sc e + ·) (names_free ys)
  have parent : value (headed c .leading) (.stmt (.assign (.name x) (.call f (ys.map .name)))) sc ≤ c .leading sc f :=
    flat rfl rfl rfl (both (name_le x) (Nat.le_of_eq (call f)))
  have child : c .leading sc g ≤ value (headed c .leading)
      (.stmt (CallArm.memoryChain (.name f) "y" (ys.map .name) .revert [(g, 0)])) sc :=
    Nat.le_trans (Nat.le_trans (Nat.le_of_eq (call g).symm) (own_le (s := .assign (.name "y") (.call g (ys.map .name)))
      second)) (nested_le (.head _) (.head _) rfl)
  have short := fun h => Nat.not_lt.mpr parent (Nat.lt_of_lt_of_le more (Nat.le_trans child h))
  rcases StatementLexLift.rel_iff.mp low with h | ⟨h, _⟩
  · exact (StatementLexLift.rel_iff.mp h).elim (fun h => short (Nat.le_of_lt h)) fun h => short (Nat.le_of_eq h.1)
  · exact short (Nat.le_of_eq (congrArg Prod.fst h))
end Rises
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementWrites.reserved_suits' depends on axioms: [propext, Classical.choice, Quot.sound] -/ #guard_msgs (whitespace := lax) in #print axioms reserved_suits
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementWrites.reaches_refined' depends on axioms: [propext, Classical.choice, Quot.sound] -/ #guard_msgs (whitespace := lax) in #print axioms reaches_refined
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementWrites.called_refined' depends on axioms: [propext, Classical.choice, Quot.sound] -/ #guard_msgs (whitespace := lax) in #print axioms called_refined
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementWrites.declInit' depends on axioms: [propext, Classical.choice, Quot.sound] -/ #guard_msgs (whitespace := lax) in #print axioms declInit
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementWrites.assign' depends on axioms: [propext, Classical.choice, Quot.sound] -/ #guard_msgs (whitespace := lax) in #print axioms assign
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementWrites.opAssignOther' depends on axioms: [propext, Classical.choice, Quot.sound] -/ #guard_msgs (whitespace := lax) in #print axioms opAssignOther
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementWrites.pushOpAssignUnchecked' depends on axioms: [propext, Classical.choice, Quot.sound] -/ #guard_msgs (whitespace := lax) in #print axioms pushOpAssignUnchecked
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementWrites.pushIncDecUnchecked' depends on axioms: [propext, Classical.choice, Quot.sound] -/ #guard_msgs (whitespace := lax) in #print axioms pushIncDecUnchecked
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementWrites.assign_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/ #guard_msgs (whitespace := lax) in #print axioms assign_fails
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementWrites.rewritten_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/ #guard_msgs (whitespace := lax) in #print axioms rewritten_fails
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementWrites.pushIncDec_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/ #guard_msgs (whitespace := lax) in #print axioms pushIncDec_fails
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementWrites.pushOpAssign_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/ #guard_msgs (whitespace := lax) in #print axioms pushOpAssign_fails
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementWrites.push_kept' depends on axioms: [propext, Quot.sound] -/ #guard_msgs (whitespace := lax) in #print axioms push_kept
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementWrites.covers_needed' depends on axioms: [propext, Classical.choice, Quot.sound] -/ #guard_msgs (whitespace := lax) in #print axioms covers_needed
end Solidity.ElabKnotLaws.RankClosed.EntryStatementWrites

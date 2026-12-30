import Solidity.Correctness.Elab.KnotStable.RankClosed.DecodeDeclaredSlice
import Solidity.Correctness.Elab.KnotStable.RankClosed.DispatchReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.OutputRelation
import Solidity.Correctness.Elab.KnotStable.RankClosed.RefinedPotential
import Solidity.Correctness.Elab.KnotStable.RankClosed.TryPushNested

/-!
# `try`/`catch` at the final common rank

The rank is `rank C A B`: a leading and a payment component, which may read the scope, then `tried C`.
`tryBounds` proves `TryBoundsV2` there. `final_tryCall` proves the field `tryCall` of
`StatementCasesV2.StatementFamilies`, per statement, at the charges `leadV2` with reserve 1 and
`sliced hoistWeights.call` with reserve 3.

* `request_le`: neither earlier component rises, at the request's own reader, if the charges meet `Meets`
  and the component `Covers`. The latter asks a statement to pay `due`, the head of `g` where
  `try this.g(…)` can run `g`. `paid`, which is `DispatchReserve.value` raised to that, meets it.
* `last_lt`: `tried C` drops at every request. It is `refined C`, which can fail to drop where both
  earlier components are `value` and tie (`refined_fails`), plus the largest `room` of a `try` in the
  statement. A drop of `refined C` carries over if that addition does not rise (`carries`).
* `external_rises`: `tried C` rises from `x.g()`, as a `.callRet` of `#callValue`, to the `try` that
  `callValueWith` writes for it without a result. An earlier component has to drop there, or `tried C` is
  no last component; `paid` does if `due` is less than the head of `#callValue` (`external_drops`). So
  `final_tryCall` alone does not make `A`, `B` and `K` fit the other arms.

Assumed, and not proved: `ArityKept`, that the passes return no call of `#callValue` with more arguments
than the largest one in the source operands. `arity_kept` proves it where these make no such call.
Not shown: that the other arms decrease at `tried C`, among them `unchecked` blocks and loops around a
`try` and selector chains. `refined_fails` refutes a comparison over `TryRequest`; that a run of production makes the request
is not proved. `Solidity.Goals.elabKernelTotal` stays open.
-/
namespace Solidity.ElabKnotLaws.RankClosed.EntryStatementTry
open Semantics ElabV2 ElabV3 ElabAgree StatementLexLift
open RankPotential hiding roots charge
open ElabAgree.HoistCallTailDecreases (Requests powerBlock)
open ElabAgree.StmtDecreases (Prepared)
open ElabAgree.TryDecreases (SimpleRaw DecodeCheck TryBoundsV2 tryCallV2)
open FreshCallValue (refined)
open LoopCodings (most peak most_le peak_le)
open LoopPayment (hoistWeights)
open OutputCodings (count callWeights)
open SlicePayment (sliced)
open TryPushCodings (Written)
open TryPushPaymentCharges (TryRequest)
open ElabKnotLaws.CallArm (GeneratedExtCall)
open DispatchReserve (Scheme Part scheme value roots charge)

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {sc sc' : ElabScope} {i : Call}
  {c k : ElabScope → String → Nat} {p : Part} {V : Call → ElabScope → Nat} {n : Nat}
  {e : RawExpr} {g : String} {args : List RawExpr} {rets : List (RawTy × String)}
  {ok err : List RawStmt} {code : Option String} {pnc other : List RawStmt}

/-- The statement at hand. -/
local notation "tryStmt" => RawStmt.tryCall e g args rets ok err code pnc other

/-- The call statements, `try`s and sends in a statement, at any depth. -/
def makers (s : RawStmt) : List RawStmt :=
  s.flatMapDeep fun | s@(.call ..) | s@(.tryCall ..) | s@(.send ..) => [s] | _ => []

/-- A request of an expression is a hoist, or a statement without maker and root. -/
theorem request_quiet {a : RawExpr} (h : Requests C R a i) :
    (∃ e, i = .hoist e) ∨ ∃ s, i = .stmt s ∧ makers s = [] ∧ s.flatMapDeep roots = [] := by
  induction h with
  | call | named => exact .inl ⟨_, rfl⟩
  | operand _ _ ih => exact ih
  | generated g =>
    refine .inr ⟨_, rfl, ?_⟩
    cases g <;> (try simp_all [powerBlock]) <;> (try rename_i hs) <;> (try rcases hs with rfl | rfl | rfl) <;>
      simp [makers, RawStmt.flatMapDeep, roots]

theorem check_quiet {t : RawStmt} (h : DecodeCheck rets t) :
    makers t = [] ∧ t.flatMapDeep roots = [] := by
  cases h <;> simp [makers, RawStmt.flatMapDeep, roots]

/-- The scheme with charges `c` of calls and `k` of heads. -/
abbrev costs (c k : ElabScope → String → Nat) (p : Part) (sc : ElabScope) : Scheme :=
  scheme (c sc) (k sc) p

/-- **The charge that `try this.g(…)` has to pay**: the head of `g` in `S`, where the attempt runs `g`.
It is zero where `g` is undeclared or no external entry; the simple values passed are free. -/
def due (C : Contract) (S : Scheme) (sc : ElabScope) (g : String) : Nat :=
  if sc.funs.any (·.1 == g) = true ∧ fnExternalEntry C g = true then S.head g else 0

/-- **What a component `V` over the scheme `S` has to meet**: it is `value S` where nothing calls, tries or
sends, no less at a statement, does not rise to a statement of a block, and pays what is `due`. -/
structure Covers (C : Contract) (S : ElabScope → Scheme) (V : Call → ElabScope → Nat) : Prop where
  quiet : ∀ i sc, (∀ s, i = .stmt s → makers s = []) → V i sc = value S i sc
  least : ∀ s sc, value S (.stmt s) sc ≤ V (.stmt s) sc
  nested : ∀ s b t sc sc', b ∈ s.blocks → t ∈ b → S sc' = S sc →
    sc'.funs = sc.funs → V (.stmt t) sc' ≤ V (.stmt s) sc
  pays : ∀ e g args rets ok err code pnc other sc,
    due C (S sc) sc g ≤ V (.stmt (.tryCall e g args rets ok err code pnc other)) sc

/-- **The conditions on the charges `c` and heads `k` at a scope**: names that the passes write are free,
a clause's reader has the same charges, and a hoisted value costs no more than its source. -/
structure Meets (R : RawExpr → RawExpr → Prop) (c k : ElabScope → String → Nat) (p : Part)
    (sc : ElabScope) : Prop where
  free : ∀ f, Written f → c sc f = 0
  below : c {sc with top := false} = c sc ∧ k {sc with top := false} = k sc
  outputs : ∀ e a, R e a →
    exprPotential (costs c k p sc).w a ≤ exprPotential (costs c k p sc).w e

private theorem simple_free {raw : List RawExpr} (simple : ∀ a ∈ raw, SimpleRaw a) :
    exprPotentials (costs c k p sc).w raw = 0 :=
  Nat.le_zero.mp <| potentials_le _ raw 0 fun a ha => by
    have := simple a ha
    unfold SimpleRaw at this
    split at this <;> first | exact this.elim | (cases p <;> exact Nat.le_refl 0)

private theorem check_free {t : RawStmt} (h : DecodeCheck rets t) :
    value (costs c k p) (.stmt t) sc = 0 := by
  rw [value, Scheme.weight, (check_quiet h).2]
  cases h with
  | width => unfold inTyCond; split <;> cases p <;> rfl
  | member => cases p <;> rfl

private theorem request_value (M : Meets R c k p sc) {a : RawExpr} (h : Requests C R a i) :
    value (costs c k p) i sc ≤ exprPotential (costs c k p sc).w a := by
  cases p with
  | leading =>
    have low := TryPushCodings.requests_le (TryPushCodings.count_conditions M.free) M.outputs h
    rcases request_quiet h with ⟨e, rfl⟩ | ⟨s, rfl, _, none⟩
    · exact low
    · simpa [value, Scheme.weight, none, most, scheme] using low
  | payment =>
    have low := stays_nat_iff.mp (LoopPaymentCharges.requests_stays (sc := sc) (sc' := sc)
      (M.free _ (.fixed (by decide))) M.outputs h)
    rcases request_quiet h with ⟨e, rfl⟩ | ⟨s, rfl, _, none⟩
    · exact low
    · simpa [value, Scheme.weight, none, most, scheme, SlicePayment.paymentAt,
        SlicePayment.stmtCost] using low

/-- **No request of a `try` costs more than the statement**, at its own reader. -/
theorem request_le [FreshNames] (P : Covers C (costs c k p) V) (M : Meets R c k p sc)
    (h : TryRequest C R e g args rets ok err code pnc other sc i sc') :
    V i sc' ≤ V (.stmt tryStmt) sc := by
  have same : costs c k p {sc with top := false} = costs c k p sc := by simp only [costs, M.below]
  cases h with
  | operand prep ha hi =>
    rw [P.quiet _ _ fun s eq => by
      rcases request_quiet hi with ⟨_, rfl⟩ | ⟨_, rfl, none, _⟩ <;> cases eq; exact none]
    refine Nat.le_trans (request_value M hi) (Nat.le_trans ?_ (P.least _ _))
    refine Nat.le_trans ((peak_le.mp ?_).1 _ ha) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_add_right _ _))
    cases p with
    | leading => exact PassCodings.prepared_peak (TryPushCodings.count_conditions M.free) prep
    | payment => exact PassPaymentCharges.prepared_peak ⟨fun f h _ => M.free f h⟩ prep
  | @attempt raw targets declared entry _ simple =>
    have self := P.pays e g args rets ok err code pnc other sc
    rw [due, if_pos ⟨declared, entry⟩] at self
    rw [P.quiet (.callRet g raw none 256 targets false false true) sc nofun, value, simple_free simple]
    exact self
  | check ht =>
    rw [P.quiet _ _ fun s eq => by cases eq; exact (check_quiet ht).1, check_free ht]
    exact Nat.zero_le _
  | own ht =>
    rcases ht with ht | ⟨_, ht⟩ <;> exact P.nested _ _ _ _ _ (by simp [RawStmt.blocks]) ht rfl rfl
  | clause ht =>
    rcases ht with ht | ht | ht <;> exact P.nested _ _ _ _ _ (by simp [RawStmt.blocks]) ht same rfl
  | binder =>
    rw [P.quiet _ _ fun s eq => by cases eq; simp [makers, RawStmt.flatMapDeep], value,
      Scheme.weight, show (RawStmt.declMemory _ _ none).flatMapDeep roots = [] by
        simp [RawStmt.flatMapDeep, roots]]
    cases p <;> exact Nat.zero_le _

/-- The largest `f m` over the makers `m` in a statement. -/
def deep (f : RawStmt → Nat) (s : RawStmt) : Nat := ((makers s).map f).foldr max 0

theorem deep_le {f : RawStmt → Nat} {s : RawStmt} : deep f s ≤ n ↔ ∀ m ∈ makers s, f m ≤ n := by
  unfold deep
  induction makers s <;> simp_all [Nat.max_le]

theorem deep_quiet {f : RawStmt → Nat} {s : RawStmt} (h : makers s = []) : deep f s = 0 := by
  rw [deep, h]; rfl

theorem deep_child {f : RawStmt → Nat} {s t : RawStmt} {b : List RawStmt} (hb : b ∈ s.blocks)
    (ht : t ∈ b) : deep f t ≤ deep f s := deep_le.mpr fun m hm => by
  refine deep_le.mp (Nat.le_refl _) m ?_
  rw [makers, RawStmt.flatMapDeep_eq]
  exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨b, hb, List.mem_flatMap.mpr ⟨t, ht, hm⟩⟩))

theorem deep_self {f : RawStmt → Nat} : f tryStmt ≤
    deep f tryStmt := deep_le.mp (Nat.le_refl _) _ (by
  rw [makers, RawStmt.flatMapDeep_eq]; exact List.mem_append.mpr (.inl (.head _)))

/-- What is `due` at a `try`. -/
def dues (C : Contract) (S : Scheme) (sc : ElabScope) : RawStmt → Nat
  | .tryCall _ g .. => due C S sc g
  | _ => 0

/-- `value S`, but a statement costs at least what is `due` at every `try` in it. -/
def paid (C : Contract) (S : ElabScope → Scheme) : Call → ElabScope → Nat
  | .stmt s, sc => max (value S (.stmt s) sc) (deep (dues C (S sc) sc) s)
  | i, sc => value S i sc

theorem covers_paid (C : Contract) (S : ElabScope → Scheme) : Covers C S (paid C S) where
  quiet i sc h := by
    cases i with
    | stmt s => rw [paid, deep_quiet (h s rfl), Nat.max_zero]
    | _ => rfl
  least _ _ := Nat.le_max_left _ _
  nested s b t sc sc' hb ht same funs := by
    have : dues C (S sc') sc' = dues C (S sc) sc := by
      funext s; cases s <;> simp only [dues, due, same, funs]
    rw [paid, paid, this]
    have := DispatchReserve.nested_le hb ht same
    have := deep_child (f := dues C (S sc) sc) hb ht
    omega
  pays _ _ _ _ _ _ _ _ _ sc := Nat.le_trans (deep_self (f := dues C (S sc) sc)) (Nat.le_max_right _ _)

mutual
/-- The largest number of arguments of a call of `#callValue` in an expression; at `f({n₁: e₁, …})` the
number of names, which is that of the arguments `RawExpr.orderNamed` writes. -/
def arity : RawExpr → Nat
  | .num _ | .name _ | .bool _ | .env _ => 0
  | .field a _ | .unop _ a | .incDec _ a | .newArr _ a => arity a
  | .index a b | .binop _ a b | .assign a b | .opAssign _ a b => max (arity a) (arity b)
  | .ternary a b c | .modular _ a b c => max (arity a) (max (arity b) (arity c))
  | .call f as => max (if f = callValueName then as.length else 0) (arities as)
  | .named f ns as => max (if f = callValueName then ns.length else 0) (arities as)
  | .tuple as => arities as
/-- The largest `arity` in a list. -/
def arities : List RawExpr → Nat
  | [] => 0
  | a :: as => max (arity a) (arities as)
end

/-- What one level of `ElabCallHeight.height` weighs at most, but for the arguments of `#callValue`. -/
def level (C : Contract) : Nat := 3 * unit C + 40 + (C.structFields callValueName).length

private theorem reserve_le (f : String) (m : Nat)
    (h : (if f = callValueName then m else 0) ≤ (C.structFields callValueName).length + n) :
    callReserve C f m ≤ (level C + n) * ElabCallHeight.cost f := by
  have k : 1 ≤ ElabCallHeight.cost f := by
    unfold ElabCallHeight.cost; split <;> first | decide | (split <;> decide)
  have a := Nat.mul_le_mul_left ((C.structFields callValueName).length + n) k
  have b : level C + n = unit C + (2 * unit C + 40) + ((C.structFields callValueName).length + n) := by
    unfold level; omega
  rw [b, Nat.add_mul, Nat.add_mul, callReserve]
  omega

/-- **The weight is at most a multiple of the height**, `n` bounding the arguments of `#callValue`. -/
theorem weight_height : (∀ e, arity e ≤ n → weight C e ≤ (level C + n) * ElabCallHeight.height e) ∧
    ∀ es, arities es ≤ n → weights C es ≤ (level C + n) * ElabCallHeight.heights es := by
  have reserve := reserve_le (C := C) (n := n)
  have room : 3 * unit C + 40 + (C.structFields callValueName).length ≤ level C + n := by
    unfold level; omega
  have bin (op) : binary C op ≤ 2 * unit C + 24 := by
    unfold binary; split <;> (try split) <;> omega
  apply arity.mutual_induct <;> intros <;>
    simp only [arity, arities, Nat.max_le, weight, weights, ElabCallHeight.height,
      ElabCallHeight.heights, Nat.mul_add, ← Nat.mul_max_mul_left] at * <;> grind

/-- Where weights charge `#callValue` and an expression costs nothing, it does not call that name. -/
private theorem arity_free {w : ElabV3.ExprWeights} (hw : 0 < w.call callValueName) :
    (∀ e, exprPotential w e = 0 → arity e = 0) ∧ ∀ es, exprPotentials w es = 0 → arities es = 0 := by
  apply arity.mutual_induct <;> intros <;>
    simp_all [arity, arities, exprPotential, exprPotentials] <;> (intro eq; subst eq; omega)

/-- What the last component adds for a `try`. -/
def room (C : Contract) : RawStmt → Nat
  | .tryCall e _ args .. => 4 * ((level C + arities (e :: args)) *
      (2112 * ElabCallHeight.heights (e :: args) + 110) + 10 * unit C + args.length + 60)
  | _ => 0

/-- **The last component**: `refined C`, and at a statement the largest `room` of a `try` in it. -/
def tried (C : Contract) : Call → ElabScope → Nat
  | .stmt s, sc => refined C (.stmt s) sc + deep (room C) s
  | i, sc => refined C i sc

/-- **A strict drop of `refined C` carries over** to a statement whose extra does not rise, and to
every hoist, `.callRet` and statement without a maker. -/
theorem carries {s : RawStmt} (low : refined C i sc' < refined C (.stmt s) sc)
    (keep : ∀ t, i = .stmt t → deep (room C) t ≤ deep (room C) s) :
    tried C i sc' < tried C (.stmt s) sc := by
  cases i with
  | stmt t => exact Nat.add_lt_add_of_lt_of_le low (keep t rfl)
  | _ => exact Nat.lt_of_lt_of_le low (Nat.le_add_right _ _)

/-- A call without a maker drops if its landed potential fits in the `room`. -/
private theorem fits (quiet : ∀ s, i = .stmt s → makers s = [])
    (low : 4 * potential C i sc' ≤ room C tryStmt) :
    tried C i sc' < tried C (.stmt tryStmt) sc := by
  have same : tried C i sc' = refined C i sc' := by
    cases i with
    | stmt s => rw [tried, deep_quiet (quiet s rfl), Nat.add_zero]
    | _ => rfl
  have small := RefinedPotential.refined_eq (C := C) i sc'
  have big := RefinedPotential.refined_eq (C := C) (.stmt tryStmt) sc
  have pos : 0 < potential C (.stmt tryStmt) sc := Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_add_right 1 _)
  have : _ ≤ deep (room C) tryStmt := deep_self
  rw [same, tried]
  omega

/-- **What stays assumed of the passes**: no operand they return has a call of `#callValue` with more
arguments than the largest one in the source operands. -/
def ArityKept [FreshNames] (C : Contract) (sc : ElabScope) (s : RawStmt) : Prop :=
  ∀ Γ s', Prepared C sc Γ s s' → ∀ a ∈ s'.exprs, arity a ≤ arities s.exprs

/-- **`ArityKept` holds where the source operands make no call of `#callValue`.** -/
theorem arity_kept [FreshNames] {s : RawStmt} (none : ∀ a ∈ s.exprs, count (fun f =>
    if f = callValueName then 1 else 0) a = 0) : ArityKept C sc s := fun Γ s' prep a ha => by
  have cond := TryPushCodings.count_conditions (c := fun f => if f = callValueName then 1 else 0)
    fun f h => if_neg fun eq => DispatchReserve.callable_written f h (.inl eq)
  have low := Nat.le_trans (TryPushCodings.le_most ha) (TryPushCodings.prepared_le cond prep)
  rw [(arity_free (w := callWeights _) (by simp [callWeights])).1 a (Nat.le_zero.mp (Nat.le_trans low
    (most_le.mpr fun x hx => Nat.le_of_eq (none x hx))))]
  exact Nat.zero_le _

/-- **`tried C` drops strictly at every request of a `try`**, ties or not. -/
theorem last_lt [FreshNames] (sub : ∀ a b, R a b → Within C a b)
    (kept : ArityKept C sc tryStmt)
    (h : TryRequest C R e g args rets ok err code pnc other sc i sc') : tried C i sc' <
      tried C (.stmt tryStmt) sc := by
  cases h with
  | @operand Γ s' a _ prep ha hi =>
    refine fits (fun s eq => ?_) ?_
    · rcases request_quiet hi with ⟨_, rfl⟩ | ⟨_, rfl, none, _⟩ <;> cases eq; exact none
    · have wide : Requests C (Within C) a i := TailLexLift.requests_mono sub hi
      have low := Nat.le_trans (Try.request_le (sc := sc) wide) (hoistCost_le a)
      have size := (weight_height (C := C)).1 a (kept Γ s' prep a ha)
      obtain ⟨s₁, s₂, s₃, h₁, h₂, h₃, h₄⟩ := prep
      have first := mapExprsM_weighted_height 1 (Nat.le_refl _) _
        (fun a b h => by have := orderNamed_height _ a b h; omega) _ _ h₁
      have rest := ElabV3.fnStmt_bytes_narrow_weighted_height_fresh C _ _ _ _ _ _ _ _ h₂ h₃ h₄
      have grow := Nat.mul_le_mul_left (level C + arities (e :: args)) (show
        ElabCallHeight.height a ≤ 2112 * ElabCallHeight.heights (e :: args) + 110 by
          have := ElabCallHeight.mem_height_le ha
          change _ ≤ 1 * ElabCallHeight.heights (e :: args) at first; omega)
      simp only [room]; exact Nat.mul_le_mul_left 4 (by
        change weight C a ≤ (level C + arities (e :: args)) * _ at size; omega)
  | @attempt raw targets declared entry len simple =>
    refine fits nofun ?_
    have simple : weights C raw ≤ 2 := weights_le.mpr fun a ha => by
      have := simple a ha
      unfold SimpleRaw at this
      split at this <;> first | exact this.elim | (simp only [weight]; omega)
    have := Nat.mul_le_mul_left (unit C) (call_cost_le g)
    have := unit_le_reserve (C := C) g raw.length
    simp only [potential, room, callCost, call_weight, callReserve] at this ⊢
    split at this <;> split <;> omega
  | check ht =>
    refine fits (fun s eq => by cases eq; exact (check_quiet ht).1) ?_
    have low : potential C (.stmt _) sc < unit C + 60 := Try.check_field.mpr (fun r _ => by
      simp only [inTyCond, if_true, potential, stmtCost, own, nested, ElabV3.statementCallExprs,
        RawStmt.exprs, direct, charges, RankPotential.charge, hoistCost, weight, binary, BinOp.shortCircuits,
        Bool.false_eq_true, if_false]
      omega) _ ht
    simp only [room]; omega
  | own ht =>
    refine carries (RefinedPotential.transfer_stmt rfl (Try.own_field _ ht)) ?_
    rintro t ⟨⟩
    rcases ht with ht | ⟨_, ht⟩ <;> exact deep_child (by simp [RawStmt.blocks]) ht
  | clause ht =>
    refine carries (RefinedPotential.transfer_stmt rfl (Try.clause_field _ ht)) ?_
    rintro t ⟨⟩
    rcases ht with ht | ht | ht <;> exact deep_child (by simp [RawStmt.blocks]) ht
  | binder ht =>
    refine carries (RefinedPotential.transfer_stmt rfl (Try.binder_field _ _ _ ht)) ?_
    rintro t ⟨⟩
    rw [deep_quiet (by simp [makers, RawStmt.flatMapDeep])]; exact Nat.zero_le _

/-- **A tie does not rescue `refined C`**, in every contract and scope, at any charges and heads of the two
earlier components `value`: at `try this.g() returns (T x) {} catch {}` a decode check that `TryRequest`
allows, whatever its width, ties in both. `Try.attempt_fails` is the landed failure at the attempt. -/
theorem refined_fails [FreshNames] {c' k' : ElabScope → String → Nat} {p' : Part} (T : RawTy)
    (x : String) :
    let s := Try.bare (.env .selfAddress) g [] [(T, x)]
    ¬ ∀ i sc', TryRequest C R (.env .selfAddress) g [] [(T, x)] [] [] none [] [] sc i sc' →
      value (costs c k p) i sc' = value (costs c k p) (.stmt s) sc →
      value (costs c' k' p') i sc' = value (costs c' k' p') (.stmt s) sc →
      refined C i sc' < refined C (.stmt s) sc := by
  intro s h
  have zero (c k p) : value (costs c k p) (.stmt s) sc = 0 := by
    cases p <;> simp [s, Try.bare, value, Scheme.weight, RawStmt.flatMapDeep, roots] <;>
      exact ⟨⟨rfl, rfl⟩, rfl⟩
  refine (Try.check_fails (C := C) (sc := sc) g x T).2.1 (Try.check_field.mp fun t ht => ?_)
  have low := h _ _ (.check ht) (by rw [check_free ht, zero]) (by rw [check_free ht, zero])
  refine Nat.lt_of_lt_of_le ((RefinedPotential.stmt_iff rfl).mp low) (Nat.le_of_eq ?_)
  cases ht <;> rfl

/-- **`paid` drops from a call `r.g(…)` through `#callValue` to the `try` written for it**, where `due` is
less than the head of `#callValue`; it is zero for a `g` that is undeclared or no external entry. -/
theorem external_drops {S : ElabScope → Scheme} (light : DispatchReserve.Light (S sc))
    {r r' : RawExpr} {rest : List RawExpr} {s : RawStmt} (h : GeneratedExtCall r' g rest s)
    (hr : r' = r ∨ r' = .env .selfAddress) (small : due C (S sc) sc g < (S sc).head callValueName)
    (res : Option (Var × PrimTy)) (w : Nat) (t c rn sf : Bool) : paid C S (.stmt s) sc <
      paid C S (.callRet callValueName (.field r g :: rest) res w t c rn sf) sc := by
  have own : exprPotential (S sc).w r' ≤ exprPotentials (S sc).w (.field r g :: rest) := by
    rcases hr with rfl | rfl <;> simp only [exprPotentials, exprPotential, light.atom] <;> omega
  have low := (DispatchReserve.external_le light h own (Nat.le_max_right _ _)).value
  have self : deep (dues C (S sc) sc) s ≤ due C (S sc) sc g := deep_le.mpr fun m hm => by
    cases h <;> simp [makers, RawStmt.flatMapDeep] at hm <;> subst hm <;> exact Nat.le_refl _
  show max _ _ < (S sc).head callValueName + _
  omega

/-- **`tried C` rises at the same step**, already for `x.g()`, in every contract and scope. -/
theorem external_rises (x : String) (res : Option (Var × PrimTy)) (w : Nat) (t c rn sf : Bool) :
    tried C (.callRet callValueName [.field (.name x) g] res w t c rn sf) sc <
      tried C (.stmt (.tryCall (.name x) g [] rets [] [.revert] none [.revert] [.revert])) sc := by
  have parent := RefinedPotential.refined_eq (C := C)
    (.callRet callValueName [.field (.name x) g] res w t c rn sf) sc
  have cost : potential C (.callRet callValueName [.field (.name x) g] res w t c rn sf) sc =
      unit C * 9 + 1 + 2 - 1 := by
    simp only [potential, callCost, ne_eq, not_true_eq_false, false_and, if_false]; rfl
  have child := deep_self (f := room C) (e := .name x) (g := g) (args := []) (rets := rets) (ok := [])
    (err := [.revert]) (code := none) (pnc := [.revert]) (other := [.revert])
  simp only [room, ElabCallHeight.heights, ElabCallHeight.height, arities, arity, level,
    List.length_nil] at child
  simp only [tried]
  omega

/-- The rank: the two earlier components, then `tried C`. -/
abbrev rank (C : Contract) (A B : Call → ElabScope → Nat) : Call → ElabScope → (Nat × Nat) × Nat :=
  StatementLexLift.pair (StatementLexLift.pair A B) (tried C)

/-- The charges of the final rank, for calls and heads alike: `leadV2` and `sliced hoistWeights.call`,
raised to 1 and to 3 at the names in `K`. -/
noncomputable def final (K : ElabScope → String → Prop) : Part → ElabScope → String → Nat
  | .leading, sc => charge (K sc) 1 (DecodeDeclaredSlice.leadV2 sc)
  | .payment, sc => charge (K sc) 3 (sliced hoistWeights.call)

section Fields
variable [FreshNames] {A B : Call → ElabScope → Nat} {cA kA cB kB : ElabScope → String → Nat}
  {a b : Part}

/-- **`TryBoundsV2` at the final rank**, below the statement at hand. -/
theorem tryBounds (PA : Covers C (costs cA kA a) A) (PB : Covers C (costs cB kB b) B)
    (MA : Meets R cA kA a sc) (MB : Meets R cB kB b sc) (sub : ∀ e e', R e e' → Within C e e')
    (kept : ArityKept C sc tryStmt) : TryBoundsV2 C R (rank C A B) e g args rets ok err code pnc
      other sc (rank C A B (.stmt tryStmt) sc) := by
  have all (i sc') (h : TryRequest C R e g args rets ok err code pnc other sc i sc') :
      WellFoundedRelation.rel (rank C A B i sc') (rank C A B (.stmt tryStmt) sc) := by
    refine rel_iff.mpr ?_
    rcases Nat.lt_or_eq_of_le (request_le PA MA h) with drop | tie
    · exact .first (rel_iff.mpr (.first drop))
    rcases Nat.lt_or_eq_of_le (request_le PB MB h) with drop | same
    · exact .first (rel_iff.mpr (.inr ⟨tie, drop⟩))
    · exact .inr ⟨Prod.ext tie same, last_lt sub kept h⟩
  exact ⟨fun s' Γ prep a ha i hi => all i sc (.operand prep ha hi), fun declared entry raw targets
    len simple => all _ sc (.attempt targets declared entry len simple), fun t ht => all _ sc (.check ht),
    fun t ht => all _ sc (.own ht), fun t ht => all _ _ (.clause ht), fun T x k hk => all _ _ (.binder hk)⟩

/-- **The field `tryCall` of `StatementCasesV2.StatementFamilies`** at the charges of the final rank, for
costs `A` and `B` such as `paid`; `K` is any set of names with the two conditions shown. What is
asked of hoisted values comes from `OutputRelation.outputsWithin_scoped`. -/
theorem final_tryCall [DecidableRel (WellFoundedRelation.rel (α := (Nat × Nat) × Nat))]
    {K : ElabScope → String → Prop} (unwritten : ∀ sc f, Written f → ¬ K sc f)
    (below : ∀ sc : ElabScope, K {sc with top := false} = K sc)
    (PA : Covers C (costs (final K .leading) (final K .leading) .leading) A)
    (PB : Covers C (costs (final K .payment) (final K .payment) .payment) B)
    (kept : ∀ sc, ArityKept C sc tryStmt) : StatementCasesV2.Always C (rank C A B) tryStmt := by
  have free (p sc f) (h : Written f) : final K p sc f = 0 := by
    refine Eq.trans (by cases p <;> exact if_neg (unwritten sc f h)) (?_ : (match p with
      | .leading => DecodeDeclaredSlice.leadV2 sc f | .payment => sliced hoistWeights.call f) = 0)
    cases p with
    | payment =>
      by_cases lit : f = bytesLitName
      · rw [lit]; exact TryPushPaymentCharges.sliced_literal
      · exact PassPaymentCharges.sliced_free.free f h lit
    | leading =>
      have out := PassCodings.coding_unwritten h
      rw [DecodeDeclaredSlice.leadV2_other fun m => out (by
        revert m; simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro (rfl | rfl | rfl) <;> decide)]
      exact LeadingCount.lead_other out
  have written {f} (h : OutputCodings.Silent f) : Written f := by
    rcases h with h | rfl | h
    · exact .primitive (.inr (.inl h))
    · exact .fixed (by decide)
    · exact .primitive (.inl h)
  have reader (p sc) : final K p {sc with top := false} = final K p sc := by
    cases p <;> simp only [final, below] <;> rfl
  have landed (sc f) : hoistWeights.call f ≤ final K .payment sc f := Nat.le_trans
    (OutputsPaymentCharges.sliced_landed f) (DispatchReserve.charge_le _ f).1
  intro sc st memo
  exact tryCallV2 (tryBounds PA PB
    ⟨free .leading sc, ⟨reader _ sc, reader _ sc⟩, fun _ _ h => (h.2 sc).1⟩
    ⟨free .payment sc, ⟨reader _ sc, reader _ sc⟩, fun _ _ h => (h.2 sc).2⟩ (fun _ _ h => h.1)
    (kept sc))
    (OutputRelation.outputsWithin_scoped _ C (final K .leading) (final K .payment)
      (fun sc f h => free _ sc f (written h)) (fun sc f h => by
        have := landed sc f; have := free .payment sc f (written h); omega) landed) st memo

end Fields

/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementTry.arity_kept' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms arity_kept
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementTry.refined_fails' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms refined_fails
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementTry.external_rises' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms external_rises
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementTry.final_tryCall' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms final_tryCall

end Solidity.ElabKnotLaws.RankClosed.EntryStatementTry

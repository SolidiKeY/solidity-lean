import Solidity.Correctness.Elab.KnotStable.RankClosed.DecodeDeclaredSlice
import Solidity.Correctness.Elab.KnotStable.RankClosed.DispatchReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.RefinedPotential
import Solidity.Correctness.Elab.KnotStable.RankClosed.TryPushNested

/-!
# `try`/`catch` at the final common rank

The rank is `pair (pair A B) q`: a leading and a payment component of `DispatchReserve.value`, whose
charges may read the scope, then a last one. `tryCall` proves the field `tryCall` of
`StatementCasesV2.StatementFamilies` there, for `q = tried C`; `final_tryCall` is the instance at the
charges `leadV2` with reserve 1 and `sliced hoistWeights.call` with reserve 3. Both are conditional.

* **The two earlier components.** `request_le`: no `TryRequest` rises, at its own reader, if the charges
  meet `Meets` and the statement costs at least `due`, the head of `g` where `try this.g(…)` can run
  `g` itself. `value` does not always pay that (`value_fails`). So `A` and `B` are any costs that meet
  `Pays`: they equal `value` where no call, `try` or send occurs, are nowhere less at a statement, and
  do not rise to a nested statement. The other comparisons hold at every such cost. `paid` is
  `value` raised to that charge at every `try`.
* **The last component.** At a tie of both earlier components `refined C` need not drop: it fails at a
  decode check and at an attempt (`refined_fails`). `tried C` adds to a statement the largest `room` of
  a `try` in it, and drops at every request (`last_lt`). A drop of `refined C` below a statement is one
  of `tried C` if the extra does not rise (`carries`); hoists and `.callRet`s keep `refined C`.

Assumed, and not proved here:

* `ArityKept`: the four passes return no call of `#callValue` with more arguments than the largest one in
  the source operands. `arity_kept` proves it where these make no such call. In general it is open:
  `TryPushCodings.Conditions` does not see the number of arguments.
* of the relation `R` for hoisted values: it lies in `RankPotential.Within C`, it does not raise the two
  charges, and the knot's outputs satisfy it (`OutputsWithin`).

Not shown either: that the other statement arms, among them `unchecked` blocks and loops around a `try`,
decrease with the extra of `tried C`. `extra_child` gives only the step to a statement of a block.

`Solidity.Goals.elabKernelTotal` is not proved here and stays open.
-/
namespace Solidity.ElabKnotLaws.RankClosed.EntryStatementTry
open Semantics ElabV2 ElabV3 ElabAgree StatementLexLift
open RankPotential hiding roots charge
open ElabAgree.HoistBuiltinDecreases (OutputsWithin)
open ElabAgree.HoistCallTailDecreases (Requests powerBlock)
open ElabAgree.StmtDecreases (Prepared)
open ElabAgree.TryDecreases (SimpleRaw DecodeCheck TryBoundsV2 tryCallV2)
open ElabLoopMeasure (stmtCount)
open FreshCallValue (refined)
open LoopCodings (most peak most_le peak_le)
open LoopPayment (hoistWeights)
open OutputCodings (count callWeights)
open SlicePayment (sliced)
open StatementCasesV2 (Always)
open TryPushCodings (Written)
open TryPushPaymentCharges (TryRequest)
open DispatchReserve (Scheme Part scheme value roots charge)

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {sc sc' : ElabScope} {i : Call}
  {c k : ElabScope → String → Nat} {p : Part} {V : Call → ElabScope → Nat} {n : Nat}
  {e : RawExpr} {g : String} {args : List RawExpr} {rets : List (RawTy × String)}
  {ok err : List RawStmt} {code : Option String} {pnc other : List RawStmt}

/-! ## Statements that make no call of their own -/

/-- The call statements, `try`s and sends in a statement, at any depth. -/
def makers (s : RawStmt) : List RawStmt :=
  s.flatMapDeep fun | s@(.call ..) | s@(.tryCall ..) | s@(.send ..) => [s] | _ => []

/-- A request of an expression is a hoist, or a statement without a maker and without a root. -/
theorem request_quiet {a : RawExpr} (h : Requests C R a i) :
    (∃ e, i = .hoist e) ∨ ∃ s, i = .stmt s ∧ makers s = [] ∧ s.flatMapDeep roots = [] := by
  induction h with
  | call | named => exact .inl ⟨_, rfl⟩
  | operand _ _ ih => exact ih
  | generated g =>
    refine .inr ⟨_, rfl, ?_⟩
    cases g <;> (try rename_i hs) <;>
      (try simp only [powerBlock, List.mem_cons, List.not_mem_nil, or_false] at hs) <;>
      (try rcases hs with rfl | rfl | rfl) <;> (try rcases hs with rfl | rfl) <;>
      simp [makers, RawStmt.flatMapDeep, roots]

theorem check_quiet {t : RawStmt} (h : DecodeCheck rets t) :
    makers t = [] ∧ t.flatMapDeep roots = [] := by
  cases h <;> simp [makers, RawStmt.flatMapDeep, roots]

/-! ## The two earlier components -/

/-- The scheme with charges `c` of calls and `k` of heads. -/
abbrev costs (c k : ElabScope → String → Nat) (p : Part) (sc : ElabScope) : Scheme :=
  scheme (c sc) (k sc) p

/-- **What a component `V` over the scheme `S` has to meet**: it is `value S` where nothing calls, tries or
sends, no less at a statement, and does not rise to a statement of a block. -/
structure Pays (S : ElabScope → Scheme) (V : Call → ElabScope → Nat) : Prop where
  quiet : ∀ i sc, (∀ s, i = .stmt s → makers s = []) → V i sc = value S i sc
  covers : ∀ s sc, value S (.stmt s) sc ≤ V (.stmt s) sc
  nested : ∀ s b t sc sc', b ∈ s.blocks → t ∈ b → S sc' = S sc →
    sc'.funs = sc.funs → V (.stmt t) sc' ≤ V (.stmt s) sc

theorem pays_value (S : ElabScope → Scheme) : Pays S (value S) where
  quiet _ _ _ := rfl
  covers _ _ := Nat.le_refl _
  nested _ _ _ _ _ hb ht same _ := DispatchReserve.nested_le hb ht same

/-- **The charge that `try this.g(…)` has to pay**: the head of `g` in `S`, where the attempt runs `g`.
It is zero where `g` is undeclared or no external entry; the simple values passed are free. -/
def due (C : Contract) (S : Scheme) (sc : ElabScope) (g : String) : Nat :=
  if sc.funs.any (·.1 == g) = true ∧ fnExternalEntry C g = true then S.head g else 0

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

section NonRise
variable [FreshNames]

private theorem passes_low (M : Meets R c k p sc) {Γ : ECtx} {s s' : RawStmt}
    (prep : Prepared C sc Γ s s') : peak (exprPotential (costs c k p sc).w) s' ≤
      peak (exprPotential (costs c k p sc).w) s := by
  cases p with
  | leading => exact PassCodings.prepared_peak (TryPushCodings.count_conditions M.free) prep
  | payment => exact PassPaymentCharges.prepared_peak ⟨fun f h _ => M.free f h⟩ prep

/-- **No request of a `try` costs more than `n`**, if the statement does not and what is `due` does not. -/
theorem request_le (P : Pays (costs c k p) V) (M : Meets R c k p sc)
    (statement : V (.stmt (.tryCall e g args rets ok err code pnc other)) sc ≤ n)
    (self : due C (costs c k p sc) sc g ≤ n)
    (h : TryRequest C R e g args rets ok err code pnc other sc i sc') : V i sc' ≤ n := by
  have same : costs c k p {sc with top := false} = costs c k p sc := by
    simp only [costs, M.below]
  cases h with
  | operand prep ha hi =>
    rw [P.quiet _ _ fun s eq => by
      rcases request_quiet hi with ⟨_, rfl⟩ | ⟨_, rfl, none, _⟩ <;> cases eq; exact none]
    refine Nat.le_trans (request_value M hi) (Nat.le_trans ?_ (Nat.le_trans (P.covers _ _) statement))
    exact Nat.le_trans ((peak_le.mp (passes_low M prep)).1 _ ha)
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_add_right _ _))
  | @attempt raw targets declared entry _ simple =>
    rw [P.quiet (.callRet g raw none 256 targets false false true) sc nofun, value, simple_free simple]
    rw [due, if_pos ⟨declared, entry⟩] at self
    exact self
  | check ht =>
    rw [P.quiet _ _ fun s eq => by cases eq; exact (check_quiet ht).1, check_free ht]
    exact Nat.zero_le _
  | own ht =>
    refine Nat.le_trans ?_ statement
    rcases ht with ht | ⟨_, ht⟩ <;> exact P.nested _ _ _ _ _ (by simp [RawStmt.blocks]) ht rfl rfl
  | clause ht =>
    refine Nat.le_trans ?_ statement
    rcases ht with ht | ht | ht <;> exact P.nested _ _ _ _ _ (by simp [RawStmt.blocks]) ht same rfl
  | binder =>
    rw [P.quiet _ _ fun s eq => by cases eq; simp [makers, RawStmt.flatMapDeep], value,
      Scheme.weight, show (RawStmt.declMemory _ _ none).flatMapDeep roots = [] by
        simp [RawStmt.flatMapDeep, roots]]
    cases p <;> exact Nat.zero_le _
end NonRise

/-! ## The last component -/

/-- The largest number in a list. -/
def top : List Nat → Nat := List.foldr max 0

theorem top_le {ns : List Nat} : top ns ≤ n ↔ ∀ m ∈ ns, m ≤ n := by
  induction ns with
  | nil => simp [top]
  | cons m ns ih =>
    simp only [top, List.foldr_cons, Nat.max_le, List.forall_mem_cons] at ih ⊢; rw [ih]

theorem makers_child {s t : RawStmt} {b : List RawStmt} (hb : b ∈ s.blocks) (ht : t ∈ b) :
    ∀ m ∈ makers t, m ∈ makers s := fun m hm => by
  rw [makers, RawStmt.flatMapDeep_eq]
  exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨b, hb, List.mem_flatMap.mpr ⟨t, ht, hm⟩⟩))

theorem self_maker : .tryCall e g args rets ok err code pnc other ∈
    makers (.tryCall e g args rets ok err code pnc other) := by
  rw [makers, RawStmt.flatMapDeep_eq]; exact List.mem_append.mpr (.inl (.head _))

/-- `value S`, but a statement costs at least what is `due` at every `try` in it. -/
def paid (C : Contract) (S : ElabScope → Scheme) : Call → ElabScope → Nat
  | .stmt s, sc => max (value S (.stmt s) sc) (top ((makers s).map fun
      | .tryCall _ g .. => due C (S sc) sc g
      | _ => 0))
  | i, sc => value S i sc

theorem pays_paid (C : Contract) (S : ElabScope → Scheme) : Pays S (paid C S) where
  quiet i sc h := by
    cases i with
    | stmt s => simp [paid, h s rfl, top]
    | _ => rfl
  covers _ _ := Nat.le_max_left _ _
  nested s b t sc sc' hb ht same funs := by
    refine Nat.max_le.mpr ⟨Nat.le_trans (DispatchReserve.nested_le hb ht same)
      (Nat.le_max_left _ _), Nat.le_trans (top_le.mpr ?_) (Nat.le_max_right _ _)⟩
    intro m hm
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
    refine top_le.mp (Nat.le_refl _) _ (List.mem_map.mpr ⟨a, makers_child hb ht a ha, ?_⟩)
    simp only [due, same, funs]

theorem paid_self {S : ElabScope → Scheme} : due C (S sc) sc g ≤
    paid C S (.stmt (.tryCall e g args rets ok err code pnc other)) sc :=
  Nat.le_trans (top_le.mp (Nat.le_refl _) _ (List.mem_map.mpr ⟨_, self_maker, rfl⟩))
    (Nat.le_max_right _ _)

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

private theorem cost_pos (f : String) : 1 ≤ ElabCallHeight.cost f := by
  unfold ElabCallHeight.cost; split <;> first | decide | (split <;> decide)

private theorem binary_le (op : BinOp) : binary C op ≤ 2 * unit C + 24 := by
  unfold binary; split <;> (try split) <;> omega

private theorem reserve_le (f : String) {m : Nat}
    (h : f = callValueName → m ≤ (C.structFields callValueName).length + n) :
    callReserve C f m ≤ (level C + n) * ElabCallHeight.cost f := by
  have k := cost_pos f
  have a := Nat.mul_le_mul_left ((C.structFields callValueName).length + n) k
  have b : (level C + n) * ElabCallHeight.cost f = unit C * ElabCallHeight.cost f +
      ((2 * unit C + 40) * ElabCallHeight.cost f +
        ((C.structFields callValueName).length + n) * ElabCallHeight.cost f) := by
    rw [← Nat.add_mul, ← Nat.add_mul]; congr 1; unfold level; omega
  unfold callReserve
  split
  · have := h ‹_›; omega
  · omega

mutual
/-- **The weight is at most a multiple of the height**, `n` bounding the arguments of `#callValue`. -/
theorem weight_height : ∀ e : RawExpr, arity e ≤ n →
    weight C e ≤ (level C + n) * ElabCallHeight.height e
  | .num _, _ | .name _, _ | .bool _, _ | .env _, _ => by
    simp only [weight, ElabCallHeight.height, level]; omega
  | .field a _, h | .unop _ a, h | .incDec _ a, h | .newArr _ a, h => by
    have := weight_height a (by simpa only [arity] using h)
    simp only [weight, ElabCallHeight.height, Nat.mul_add]; unfold level at *; omega
  | .index a b, h | .assign a b, h => by
    simp only [arity, Nat.max_le] at h
    have := weight_height a h.1; have := weight_height b h.2
    simp only [weight, ElabCallHeight.height, Nat.mul_add, ← Nat.mul_max_mul_left]; unfold level at *; omega
  | .binop op a b, h | .opAssign op a b, h => by
    simp only [arity, Nat.max_le] at h
    have := weight_height a h.1; have := weight_height b h.2; have := binary_le (C := C) op
    simp only [weight, ElabCallHeight.height, Nat.mul_add, ← Nat.mul_max_mul_left]; unfold level at *; omega
  | .ternary c a b, h | .modular _ c a b, h => by
    simp only [arity, Nat.max_le] at h
    have := weight_height c h.1
    have := weight_height a h.2.1
    have := weight_height b h.2.2
    simp only [weight, ElabCallHeight.height, Nat.mul_add, ← Nat.mul_max_mul_left]; unfold level at *; omega
  | .call f as, h => by
    simp only [arity, Nat.max_le] at h
    have := weights_height as h.2
    have := reserve_le (C := C) (n := n) f (m := as.length) fun hf => by
      have := h.1; rw [if_pos hf] at this; omega
    simp only [weight, ElabCallHeight.height, Nat.mul_add]; omega
  | .named f _ as, h => by
    simp only [arity, Nat.max_le] at h
    have := weights_height as h.2
    have := reserve_le (C := C) (n := n) f (m := (C.structFields f).length) fun hf => by
      subst hf; omega
    have : 2 ≤ (level C + n) * 2 := by unfold level; omega
    simp only [weight, ElabCallHeight.height, Nat.mul_add]; omega
  | .tuple as, h => by
    have := weights_height as (by simpa only [arity] using h)
    have : 2 ≤ level C + n := by unfold level; omega
    simp only [weight, ElabCallHeight.height, Nat.mul_add]; omega
/-- `weight_height` at a list. -/
theorem weights_height : ∀ es : List RawExpr, arities es ≤ n →
    weights C es ≤ (level C + n) * ElabCallHeight.heights es
  | [], _ => Nat.zero_le _
  | a :: as, h => by
    simp only [arities, Nat.max_le] at h
    have := weight_height a h.1
    have := weights_height as h.2
    simp only [weights, ElabCallHeight.heights, ← Nat.mul_max_mul_left]; omega
end

mutual
theorem height_weight : ∀ e : RawExpr, ElabCallHeight.height e ≤ weight C e
  | .num _ | .name _ | .bool _ | .env _ => Nat.le_refl _
  | .field a _ | .unop _ a | .incDec _ a | .newArr _ a => Nat.add_le_add_left (height_weight a) 1
  | .index a b | .assign a b => by
    have := height_weight a; have := height_weight b
    simp only [weight, ElabCallHeight.height]; omega
  | .binop op a b | .opAssign op a b => by
    have := height_weight a; have := height_weight b; have := four_le_binary (C := C) op
    simp only [weight, ElabCallHeight.height]; omega
  | .ternary c a b | .modular _ c a b => by
    have := height_weight c; have := height_weight a; have := height_weight b
    simp only [weight, ElabCallHeight.height]; omega
  | .call f as | .named f _ as => by
    have := heights_weights as
    have := Nat.mul_le_mul_right (ElabCallHeight.cost f) (show 1 ≤ unit C by unfold unit; omega)
    simp only [weight, ElabCallHeight.height, callReserve]; omega
  | .tuple as => by have := heights_weights as; simp only [weight, ElabCallHeight.height]; omega
theorem heights_weights : ∀ es : List RawExpr, ElabCallHeight.heights es ≤ weights C es
  | [] => Nat.le_refl _
  | a :: as => by
    have := height_weight a; have := heights_weights as
    simp only [weights, ElabCallHeight.heights]; omega
end

/-- What the last component adds for a `try`. -/
def room (C : Contract) : RawStmt → Nat
  | .tryCall e _ args .. => 4 * ((level C + arities (e :: args)) * (2112 * weights C (e :: args)) +
      10 * unit C + args.length + 60)
  | _ => 0

/-- The largest `room` in a statement, at any depth. -/
def extra (C : Contract) (s : RawStmt) : Nat := top ((makers s).map (room C))

/-- **The last component**: `refined C`, and at a statement the largest `room` of a `try` in it. -/
def tried (C : Contract) : Call → ElabScope → Nat
  | .stmt s, sc => refined C (.stmt s) sc + extra C s
  | i, sc => refined C i sc

theorem extra_quiet {s : RawStmt} (h : makers s = []) : extra C s = 0 := by rw [extra, h]; rfl

theorem extra_child {s t : RawStmt} {b : List RawStmt} (hb : b ∈ s.blocks) (ht : t ∈ b) :
    extra C t ≤ extra C s := top_le.mpr fun m hm => by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
  exact top_le.mp (Nat.le_refl _) _ (List.mem_map.mpr ⟨a, makers_child hb ht a ha, rfl⟩)

theorem tried_quiet (h : ∀ s, i = .stmt s → makers s = []) : tried C i sc = refined C i sc := by
  cases i with
  | stmt s => rw [tried, extra_quiet (h s rfl), Nat.add_zero]
  | _ => rfl

/-- **A strict drop of `refined C` carries over** to a statement whose extra does not rise, and to
every hoist, `.callRet` and statement without a maker. -/
theorem carries {s : RawStmt} (low : refined C i sc' < refined C (.stmt s) sc)
    (keep : ∀ t, i = .stmt t → extra C t ≤ extra C s) : tried C i sc' < tried C (.stmt s) sc := by
  cases i with
  | stmt t => exact Nat.add_lt_add_of_lt_of_le low (keep t rfl)
  | _ => exact Nat.lt_of_lt_of_le low (Nat.le_add_right _ _)

/-- A call without a maker drops if its landed potential fits in the `room`. -/
private theorem fits (quiet : ∀ s, i = .stmt s → makers s = [])
    (low : 4 * potential C i sc' ≤ room C (.tryCall e g args rets ok err code pnc other)) :
    tried C i sc' < tried C (.stmt (.tryCall e g args rets ok err code pnc other)) sc := by
  rw [tried_quiet quiet]
  have small := RefinedPotential.refined_eq (C := C) i sc'
  have big := RefinedPotential.refined_eq (C := C)
    (.stmt (.tryCall e g args rets ok err code pnc other)) sc
  have pos : 0 < potential C (.stmt (.tryCall e g args rets ok err code pnc other)) sc := by
    show 0 < 1 + _; omega
  have : room C (.tryCall e g args rets ok err code pnc other) ≤
      extra C (.tryCall e g args rets ok err code pnc other) :=
    top_le.mp (Nat.le_refl _) _ (List.mem_map.mpr ⟨_, self_maker, rfl⟩)
  simp only [tried]
  omega

mutual
/-- Where weights charge `#callValue` and an expression costs nothing, it does not call that name. -/
private theorem arity_free {w : ExprWeights} (hw : 0 < w.call callValueName) :
    ∀ e : RawExpr, exprPotential w e = 0 → arity e = 0
  | .num _, _ | .name _, _ | .bool _, _ | .env _, _ => rfl
  | .field a _, h | .unop _ a, h | .incDec _ a, h | .newArr _ a, h => by
    simp only [exprPotential] at h; exact arity_free hw a (by omega)
  | .index a b, h | .binop _ a b, h | .assign a b, h | .opAssign _ a b, h => by
    simp only [exprPotential] at h
    simp only [arity, arity_free hw a (by omega), arity_free hw b (by omega), Nat.max_self]
  | .ternary c a b, h | .modular _ c a b, h => by
    simp only [exprPotential] at h
    simp only [arity, arity_free hw c (by omega), arity_free hw a (by omega),
      arity_free hw b (by omega), Nat.max_self]
  | .call f as, h => by
    simp only [exprPotential] at h
    have other : f ≠ callValueName := fun eq => by subst eq; omega
    simp only [arity, if_neg other, arities_free hw as (by omega), Nat.max_self]
  | .named f _ as, h => by
    simp only [exprPotential] at h
    have other : f ≠ callValueName := fun eq => by subst eq; omega
    simp only [arity, if_neg other, arities_free hw as (by omega), Nat.max_self]
  | .tuple as, h => by
    simp only [exprPotential] at h; simp only [arity, arities_free hw as (by omega)]
private theorem arities_free {w : ExprWeights} (hw : 0 < w.call callValueName) :
    ∀ es : List RawExpr, exprPotentials w es = 0 → arities es = 0
  | [], _ => rfl
  | a :: as, h => by
    simp only [exprPotentials] at h
    simp only [arities, arity_free hw a (by omega), arities_free hw as (by omega), Nat.max_self]
end

section Strict
variable [FreshNames]

/-- **What stays assumed of the passes**: no operand they return has a call of `#callValue` with more
arguments than the largest one in the source operands. -/
def ArityKept (C : Contract) (sc : ElabScope) (s : RawStmt) : Prop :=
  ∀ Γ s', Prepared C sc Γ s s' → ∀ a ∈ s'.exprs, arity a ≤ arities s.exprs

/-- **`ArityKept` holds where the source operands make no call of `#callValue`.** -/
theorem arity_kept {s : RawStmt} (none : ∀ a ∈ s.exprs, count (fun f =>
    if f = callValueName then 1 else 0) a = 0) : ArityKept C sc s := fun Γ s' prep a ha => by
  have cond : TryPushCodings.Conditions (count _) := TryPushCodings.count_conditions (c := fun f =>
    if f = callValueName then 1 else 0) fun f h =>
      if_neg fun eq => DispatchReserve.callable_written f h (.inl eq)
  have low := Nat.le_trans (TryPushCodings.le_most ha) (TryPushCodings.prepared_le cond prep)
  rw [arity_free (w := callWeights _) (by simp [callWeights]) a (Nat.le_zero.mp (Nat.le_trans low
    (most_le.mpr fun x hx => Nat.le_of_eq (none x hx))))]
  exact Nat.zero_le _

/-- The passes multiply the height of the operands by at most `16 * 12 * 11`. -/
private theorem operand_height {Γ : ECtx} {s' : RawStmt} (prep : Prepared C sc Γ
      (.tryCall e g args rets ok err code pnc other) s') {a : RawExpr} (ha : a ∈ s'.exprs) :
    ElabCallHeight.height a ≤ 2112 * weights C (e :: args) := by
  obtain ⟨s₁, s₂, s₃, h₁, h₂, h₃, h₄⟩ := prep
  have b₁ := mapExprsM_weighted_height 1 (Nat.le_refl _) _
    (fun a b h => by have := orderNamed_height _ a b h; omega) _ _ h₁
  have b₂ := mapExprsM_weighted_height 12 (by decide) _ (ElabV3.fnPure_weighted_height_fresh C Γ) _ _ h₂
  have b₃ : ElabCallHeight.heights s₃.exprs ≤ 16 * ElabCallHeight.heights s₂.exprs := by
    obtain ⟨mid, run, last⟩ := StmtDecreases.bind_ok h₃
    have low := mapExprsM_weighted_height 16 (by decide) _
      (ElabV3.bytesPure_weighted_height_fresh C Γ) _ _ run
    have shape : ∃ e g args rets ok err code pnc other,
        s₂ = .tryCall e g args rets ok err code pnc other := by
      simp only [RawStmt.mapExprsM] at h₁
      obtain ⟨_, _, h₁⟩ := StmtDecreases.bind_ok h₁
      obtain ⟨_, _, h₁⟩ := StmtDecreases.bind_ok h₁
      cases h₁
      simp only [RawStmt.mapExprsM] at h₂
      obtain ⟨_, _, h₂⟩ := StmtDecreases.bind_ok h₂
      obtain ⟨_, _, h₂⟩ := StmtDecreases.bind_ok h₂
      cases h₂
      exact ⟨_, _, _, _, _, _, _, _, _, rfl⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := shape
    cases last
    exact low
  have b₄ := mapExprsM_weighted_height 11 (by decide) _ 
    (ElabNarrowBounds.narrowPure_height_le_fresh C sc.unchecked Γ) _ _ h₄
  have top := ElabCallHeight.mem_height_le ha
  have source := heights_weights (C := C) (RawStmt.tryCall e g args rets ok err code pnc other).exprs
  have : (RawStmt.tryCall e g args rets ok err code pnc other).exprs = e :: args := rfl
  rw [this] at source b₁
  omega

/-- **`tried C` drops strictly at every request of a `try`**, ties or not. -/
theorem last_lt (sub : ∀ a b, R a b → Within C a b)
    (kept : ArityKept C sc (.tryCall e g args rets ok err code pnc other))
    (h : TryRequest C R e g args rets ok err code pnc other sc i sc') : tried C i sc' <
      tried C (.stmt (.tryCall e g args rets ok err code pnc other)) sc := by
  cases h with
  | @operand Γ s' a _ prep ha hi =>
    refine fits (fun s eq => ?_) ?_
    · rcases request_quiet hi with ⟨_, rfl⟩ | ⟨_, rfl, none, _⟩ <;> cases eq; exact none
    · have wide : Requests C (Within C) a i := TailLexLift.requests_mono sub hi
      have low := Nat.le_trans (Try.request_le (sc := sc) wide) (hoistCost_le a)
      have size := weight_height (C := C) a (kept Γ s' prep a ha)
      have grow := Nat.mul_le_mul_left (level C + arities (e :: args)) (operand_height prep ha)
      have : (RawStmt.tryCall e g args rets ok err code pnc other).exprs = e :: args := rfl
      rw [this] at size
      simp only [room]; omega
  | @attempt raw targets declared entry len simple =>
    refine fits nofun ?_
    have simple : weights C raw ≤ 2 := weights_le.mpr fun a ha => by
      have := simple a ha
      unfold SimpleRaw at this
      split at this <;> first | exact this.elim | (simp only [weight]; omega)
    have cost : callCost C sc g raw ≤ weight C (.call g raw) := by
      have := unit_le_reserve (C := C) g raw.length
      simp only [callCost, call_weight]; unfold unit at this; split <;> omega
    have := Nat.mul_le_mul_left (unit C) (call_cost_le g)
    rw [call_weight, callReserve] at cost
    simp only [potential, room]
    split at cost <;> omega
  | check ht =>
    refine fits (fun s eq => by cases eq; exact (check_quiet ht).1) ?_
    have low : potential C (.stmt _) sc < unit C + 60 := Try.check_field.mpr (fun r _ => by
      simp only [inTyCond, if_true, potential, stmtCost, own, nested, ElabV3.statementCallExprs,
        RawStmt.exprs, direct, charges, RankPotential.charge, hoistCost, weight, binary, BinOp.shortCircuits,
        Bool.false_eq_true, if_false]
      omega) _ ht
    simp only [room]; omega
  | own ht =>
    refine carries (RefinedPotential.transfer_stmt rfl (Try.own_field _ ht)) fun t eq => ?_
    cases eq
    rcases ht with ht | ⟨_, ht⟩ <;> exact extra_child (by simp [RawStmt.blocks]) ht
  | clause ht =>
    refine carries (RefinedPotential.transfer_stmt rfl (Try.clause_field _ ht)) fun t eq => ?_
    cases eq
    rcases ht with ht | ht | ht <;> exact extra_child (by simp [RawStmt.blocks]) ht
  | binder ht =>
    refine carries (RefinedPotential.transfer_stmt rfl (Try.binder_field _ _ _ ht)) fun t eq => ?_
    cases eq
    rw [extra_quiet (by simp [makers, RawStmt.flatMapDeep])]
    exact Nat.zero_le _
end Strict

/-! ## `refined C` alone is not enough at a tie -/

/-- A bare `try this.g(as)` costs what its arguments cost: nothing for simple ones. -/
theorem bare_value (simple : ∀ a ∈ args, SimpleRaw a) :
    value (costs c k p) (.stmt (Try.bare (.env .selfAddress) g args rets)) sc = 0 := by
  have low := simple_free (c := c) (k := k) (p := p) (sc := sc) simple
  have own : ∀ a ∈ RawExpr.env .selfAddress :: args,
      exprPotential (costs c k p sc).w a ≤ 0 := List.forall_mem_cons.mpr
    ⟨by cases p <;> exact Nat.le_refl 0, fun a ha => low ▸ argument_le _ ha⟩
  have weight := DispatchReserve.weight_le (R := costs c k p sc) (n := 0)
    (s := Try.bare (.env .selfAddress) g args rets) |>.mpr
      ⟨own, Nat.zero_le _, by simp [RawStmt.blocks]⟩
  rw [value, Nat.le_zero.mp weight, show stmtCount (Try.bare _ g args rets) = 0 from rfl]
  rfl

/-- **A tie does not rescue `refined C`**, in every contract and scope, at any charges and heads of the
two earlier components `value`:
* at `try this.g() returns (T x) {} catch {}`, whose decode check ties in both;
* at `try this.g(1) {} catch {}`, `g` a declared external function with a free head, whose attempt
  ties in both. The arms are the decode checks and the attempt of `trySelfBodyWith`. -/
theorem refined_fails [FreshNames] {c' k' : ElabScope → String → Nat} {p' : Part} (T : RawTy)
    (x : String) (args) (rets)
    (site : args = [] ∧ rets = [(T, x)] ∨ args = [.num 1] ∧ rets = [] ∧
      sc.funs.any (·.1 == g) = true ∧ fnExternalEntry C g = true ∧ k sc g = 0 ∧ k' sc g = 0) :
    let s := Try.bare (.env .selfAddress) g args rets
    ¬ ∀ i sc', TryRequest C R (.env .selfAddress) g args rets [] [] none [] [] sc i sc' →
      value (costs c k p) i sc' = value (costs c k p) (.stmt s) sc →
      value (costs c' k' p') i sc' = value (costs c' k' p') (.stmt s) sc →
      refined C i sc' < refined C (.stmt s) sc := by
  intro s h
  rcases site with ⟨rfl, rfl⟩ | ⟨rfl, rfl, declared, entry, free, free'⟩
  · refine (Try.check_fails (C := C) (sc := sc) g x T).2.1 (Try.check_field.mp fun t ht => ?_)
    have low := h _ _ (.check ht) (by rw [check_free ht, bare_value (by simp)])
      (by rw [check_free ht, bare_value (by simp)])
    refine Nat.lt_of_lt_of_le ((RefinedPotential.stmt_iff rfl).mp low) (Nat.le_of_eq ?_)
    cases ht <;> rfl
  · have simple : ∀ a ∈ [RawExpr.num 1], SimpleRaw a := by simp [SimpleRaw]
    refine Try.attempt_fails declared entry (Try.attempt_field.mp fun d e raw targets len simp => ?_)
    refine (RefinedPotential.stmt_iff rfl).mp (h _ _ (.attempt targets d e len simp) ?_ ?_)
    · rw [bare_value simple, value, simple_free simp]; cases p <;> exact free
    · rw [bare_value simple, value, simple_free simp]; cases p' <;> exact free'

/-- **`value` alone rises to the attempt** of `try this.g() {} catch {}` where `g` is a declared
external function with a head that is not free: the statement has to pay what is `due`. -/
theorem value_fails [FreshNames] (declared : sc.funs.any (·.1 == g) = true)
    (entry : fnExternalEntry C g = true) (head : 0 < k sc g) :
    ¬ ∀ i sc', TryRequest C R (.env .selfAddress) g [] [] [] [] none [] [] sc i sc' →
      value (costs c k p) i sc' ≤
        value (costs c k p) (.stmt (Try.bare (.env .selfAddress) g [] [])) sc := fun h => by
  have low := h _ _ (.attempt (raw := []) false declared entry rfl (by simp))
  rw [bare_value (by simp), value] at low
  have : (costs c k p sc).head g = k sc g := by cases p <;> rfl
  omega

/-! ## The field `tryCall` -/

/-- The rank: the two earlier components, then `tried C`. -/
abbrev rank (C : Contract) (A B : Call → ElabScope → Nat) : Call → ElabScope → (Nat × Nat) × Nat :=
  StatementLexLift.pair (StatementLexLift.pair A B) (tried C)

/-- The charges of the final rank: `u`, raised to the reserve `r` at the names in `K`. -/
noncomputable abbrev reserved (K : ElabScope → String → Prop) (r : Nat) (u : ElabScope → String → Nat)
    (sc : ElabScope) : String → Nat := charge (K sc) r (u sc)

/-- **The conditions hold at reserved charges**, `K` holding no name that the passes write and not
reading `top`; what hoisting returns stays assumed. -/
theorem reserved_meets {K : ElabScope → String → Prop} {r : Nat} {u : ElabScope → String → Nat}
    (unwritten : ∀ sc f, Written f → ¬ K sc f) (free : ∀ sc f, Written f → u sc f = 0)
    (below : ∀ sc : ElabScope, K {sc with top := false} = K sc ∧ u {sc with top := false} = u sc)
    (outputs : ∀ e a, R e a → exprPotential (costs (reserved K r u) (reserved K r u) p sc).w a ≤
      exprPotential (costs (reserved K r u) (reserved K r u) p sc).w e) :
    Meets R (reserved K r u) (reserved K r u) p sc where
  free f h := (if_neg (unwritten sc f h)).trans (free sc f h)
  below := by simp only [reserved, below, and_self]
  outputs := outputs

section Fields
variable [FreshNames] {A B : Call → ElabScope → Nat} {cA kA cB kB : ElabScope → String → Nat}
  {a b : Part}

/-- **`TryBoundsV2` at the final rank**, below the statement at hand. -/
theorem tryBounds (PA : Pays (costs cA kA a) A) (PB : Pays (costs cB kB b) B)
    (MA : Meets R cA kA a sc) (MB : Meets R cB kB b sc) (sub : ∀ e e', R e e' → Within C e e')
    (kept : ArityKept C sc (.tryCall e g args rets ok err code pnc other))
    (dueA : due C (costs cA kA a sc) sc g ≤ A (.stmt (.tryCall e g args rets ok err code pnc other)) sc)
    (dueB : due C (costs cB kB b sc) sc g ≤ B (.stmt (.tryCall e g args rets ok err code pnc other)) sc) :
    TryBoundsV2 C R (rank C A B) e g args rets ok err code pnc other sc
      (rank C A B (.stmt (.tryCall e g args rets ok err code pnc other)) sc) := by
  have all (i sc') (h : TryRequest C R e g args rets ok err code pnc other sc i sc') :
      WellFoundedRelation.rel (rank C A B i sc') (rank C A B
        (.stmt (.tryCall e g args rets ok err code pnc other)) sc) := by
    refine rel_iff.mpr ?_
    rcases Nat.lt_or_eq_of_le (request_le PA MA (Nat.le_refl _) dueA h) with drop | tie
    · exact .first (rel_iff.mpr (.first drop))
    rcases Nat.lt_or_eq_of_le (request_le PB MB (Nat.le_refl _) dueB h) with drop | same
    · exact .first (rel_iff.mpr (.inr ⟨tie, drop⟩))
    · exact .inr ⟨Prod.ext tie same, last_lt sub kept h⟩
  exact
    { operand := fun s' Γ prep a ha i hi => all i sc (.operand prep ha hi)
      attempt := fun declared entry raw targets len simple =>
        all _ sc (.attempt targets declared entry len simple)
      check := fun t ht => all _ sc (.check ht)
      own := fun t ht => all _ sc (.own ht)
      clause := fun t ht => all _ _ (.clause ht)
      binder := fun T x k hk => all _ _ (.binder hk) }

variable [DecidableRel (WellFoundedRelation.rel (α := (Nat × Nat) × Nat))]

/-- **The field `tryCall` of `StatementCasesV2.StatementFamilies`** at any two paying components. -/
theorem tryCall (PA : Pays (costs cA kA a) A) (PB : Pays (costs cB kB b) B)
    (MA : ∀ sc, Meets R cA kA a sc) (MB : ∀ sc, Meets R cB kB b sc)
    (sub : ∀ e e', R e e' → Within C e e')
    (kept : ∀ sc e g args rets ok err code pnc other,
      ArityKept C sc (.tryCall e g args rets ok err code pnc other))
    (pays : ∀ sc e g args rets ok err code pnc other,
      let s := RawStmt.tryCall e g args rets ok err code pnc other
      due C (costs cA kA a sc) sc g ≤ A (.stmt s) sc ∧ due C (costs cB kB b sc) sc g ≤ B (.stmt s) sc)
    (outputs : OutputsWithin R (knotWith (weightedRank C (rank C A B)) C)) :
    ∀ e g args rets ok err code pnc other, Always C (rank C A B)
      (.tryCall e g args rets ok err code pnc other) :=
  fun e g args rets ok err code pnc other sc st memo =>
    have due := pays sc e g args rets ok err code pnc other
    tryCallV2 (tryBounds PA PB (MA sc) (MB sc) sub (kept sc e g args rets ok err code pnc other)
      due.1 due.2) outputs st memo

/-- The leading scheme of the final rank: charges and heads `leadV2`, reserve 1. -/
noncomputable abbrev leads (K : ElabScope → String → Prop) (sc : ElabScope) : Scheme :=
  costs (reserved K 1 DecodeDeclaredSlice.leadV2) (reserved K 1 DecodeDeclaredSlice.leadV2) .leading sc

/-- The payment scheme of the final rank: charges and heads `sliced hoistWeights.call`, reserve 3. -/
noncomputable abbrev payments (K : ElabScope → String → Prop) (sc : ElabScope) : Scheme :=
  costs (reserved K 3 fun _ => sliced hoistWeights.call)
    (reserved K 3 fun _ => sliced hoistWeights.call) .payment sc

/-- **The field `tryCall` at the charges of the final rank**, where both components pay what is `due`.
`Meets` is discharged but for the outputs; `K` is any set of names with the two conditions shown. -/
theorem final_tryCall {K : ElabScope → String → Prop} (unwritten : ∀ sc f, Written f → ¬ K sc f)
    (below : ∀ sc : ElabScope, K {sc with top := false} = K sc)
    (sub : ∀ e e', R e e' → Within C e e')
    (count : ∀ sc e e', R e e' → exprPotential (leads K sc).w e' ≤ exprPotential (leads K sc).w e)
    (payment : ∀ sc e e', R e e' →
      exprPotential (payments K sc).w e' ≤ exprPotential (payments K sc).w e)
    (kept : ∀ sc e g args rets ok err code pnc other,
      ArityKept C sc (.tryCall e g args rets ok err code pnc other))
    (outputs : OutputsWithin R (knotWith (weightedRank C
      (rank C (paid C (leads K)) (paid C (payments K)))) C)) :
    ∀ e g args rets ok err code pnc other,
      Always C (rank C (paid C (leads K)) (paid C (payments K)))
        (.tryCall e g args rets ok err code pnc other) :=
  tryCall (pays_paid C _) (pays_paid C _)
    (fun sc => reserved_meets unwritten
      (fun sc f h => by
        have out := PassCodings.coding_unwritten h
        rw [DecodeDeclaredSlice.leadV2_other fun m => out (by
          revert m; simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro (rfl | rfl | rfl) <;> decide)]
        exact LeadingCount.lead_other out)
      (fun sc => ⟨below sc, rfl⟩) (count sc))
    (fun sc => reserved_meets unwritten
      (fun _ f h => by
        by_cases lit : f = bytesLitName
        · rw [lit]; exact TryPushPaymentCharges.sliced_literal
        · exact PassPaymentCharges.sliced_free.free f h lit)
      (fun sc => ⟨below sc, rfl⟩) (payment sc))
    sub kept (fun _ _ _ _ _ _ _ _ _ _ => ⟨paid_self, paid_self⟩) outputs

end Fields

/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementTry.request_le' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms request_le
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementTry.refined_fails' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms refined_fails
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementTry.value_fails' depends on
  axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms value_fails
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementTry.arity_kept' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms arity_kept
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementTry.last_lt' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms last_lt
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementTry.tryBounds' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms tryBounds
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementTry.final_tryCall' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms final_tryCall

end Solidity.ElabKnotLaws.RankClosed.EntryStatementTry

import Solidity.Correctness.Elab.KnotStable.RankClosed.DispatchReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementAllGasSendGeneralOrder

/-!
# The all-gas send at the reserved components of the rank

`Sites` lists what the arm of `(x, ) = r.call{value: a}("");` and of its declaration requests, with the
guards and preprocessing of `StatementAllGasSendGeneralOrder.anyValueSendV2`. By `component_le`,
`DispatchReserve.leading` and `DispatchReserve.payment` do not rise there from the send, if hoisted values
cost no more than their sources (`OutputsKeep`, which the bounds on operands and `receive` all assume).
`sites_le` is the same at any charges that meet its premises. Strict drops:

| request | field | strict where |
|---|---|---|
| what hoisting the receiver or the amount asks | `operands` | `strict_drops`: the operand costs less than the send; `power_drops`: in `payment`, below a power that has the operand |
| `receive` on the hoisted amount, at `receiveReader` | `body` | `strict_drops`: the amount costs less than the send |
| the outcome writes, here and in a branch | `write`, `nested` | `strict_drops`: the target costs less than the send; `name_drops`: a name, and the receiver or the amount costs a unit (`callValue_pays`; `encoder_pays` in `leading`) |

* **The two scopes.** `receiveReader` replaces the declaration of `receive` and keeps the declared
  names, so the charges of calls agree (`reader_lead`, `reader_price`). The head `receive` is free at
  these components; at `DispatchReserve.raised` it is not, and that form is not treated.
* **The residual.** A declaration does not pay for its target. Where that is not a name, the write can
  cost more than the send in both components (`odd_rises`), so the premise `write` of `anyValueSendV2`
  fails there at the reserved rank, whatever its last component is (`odd_write_fails`). After the hoists
  the arm requests nothing for these declarations (`refused`), so `Sites` asks for writes only at a `Target`.
* `sendAllGas_at` closes the statement from `Sites` and `WithinV2` in any order; `sendAllGas` is the field
  `StatementCasesV2.StatementFamilies.sendAllGas` at `pair (pair leading payment) q`, from three
  hypotheses: `keep` and `out`, that hoisted values cost no more than their sources and that the outputs
  of the measured knot are within `R`, which `et3r-rank-open-discharge` is to supply; and `tie`, that `q`
  drops where both components tie, which is left to `et3r-rank-closed-stmt`.

**`Solidity.Goals.elabKernelTotal` is not proved here** and stays open.
-/
namespace Solidity.ElabKnotLaws.RankClosed.StatementSendReserve
open Semantics ElabV2 ElabV3 ElabAgree StmtDecreases
open ElabAgree.HoistCallTailDecreases (Requests powerBlock)
open AnyHoistV2 (WithinV2 low_hoistsV2)
open DispatchReserve (Scheme Part scheme value held roots leading payment)
open LoopCodings (most peak)
open OutputCodings (count)
open StatementCasesV2 (Always)
open StatementLexLift (pair)

/-! ## The requests of the arm -/

/-- Where `Sites` asks for the writes: any target of an assignment, a name in a declaration. -/
def Target (T : Option RawTy) (x : RawExpr) : Prop := T = none ∨ ∃ n, x = .name n

/-- **The requests of `.send T x r a true`**, with the guards and the preprocessing of
`StatementAllGasSendGeneralOrder.anyValueSendV2`; `write` and `nested` only at a `Target`. -/
structure Sites [FreshNames] (C : Contract) (R : RawExpr → RawExpr → Prop) (T : Option RawTy)
    (x r a : RawExpr) (sc : ElabScope) (Below : Call → ElabScope → Prop) : Prop where
  operands : ∀ Γ x' r' a', Prepared C sc Γ (.send T x r a true) (.send T x' r' a' true) →
    ∀ e, e = r' ∨ e = a' → ∀ i, Requests C R e i → Below i sc
  body : ∀ Γ x' r' a', Prepared C sc Γ (.send T x r a true) (.send T x' r' a' true) →
    ∀ v, R a' v → ∀ d, sc.funs.find? (·.1 == "receive") = some ("receive", d) →
    (d.params.isEmpty && d.rets.isEmpty && d.mods.isEmpty) = true →
      Below (.callRet "receive" [v] none 256 true false false true) (receiveReader d sc)
  write : ∀ Γ x' r' a', Prepared C sc Γ (.send T x r a true) (.send T x' r' a' true) →
    Target T x' → ∀ b, Below (.stmt (.assign x' (.bool b))) sc
  nested : ∀ Γ x' r' a', Prepared C sc Γ (.send T x r a true) (.send T x' r' a' true) →
    Target T x' → Below (.stmt (.assign x' (.bool false))) {sc with top := false}

/-! ## Any charge of calls, which may read the scope -/

/-- What an expression costs at the charge `u` of calls. -/
abbrev price (u : String → Nat) (p : Part) : RawExpr → Nat := exprPotential (scheme u (fun _ => 0) p).w

/-- What the preprocessing and the hoister ask of a charge. -/
def Passes (u : String → Nat) : Part → Prop
  | .payment => PassPaymentCharges.FreeWrites u ∧ u bytesLitName = 0
  | .leading => TryPushCodings.Conditions (count u)

/-- A hoisted value costs no more than its source. Assumed where it is used;
`et3r-rank-open-discharge` supplies it at the final `R`. -/
abbrev OutputsKeep (R : RawExpr → RawExpr → Prop) (u : ElabScope → String → Nat) (p : Part) : Prop :=
  ∀ sc e v, R e v → price (u sc) p v ≤ price (u sc) p e

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {T : Option RawTy} {x r a x' r' a' : RawExpr}
  {sc sc' : ElabScope} {Γ : ECtx} {p : Part} {u : String → Nat} {c h : ElabScope → String → Nat}
  {q : Call → ElabScope → Nat}

/-- The component at the charges `c` of calls and `h` of heads. -/
abbrev part (c h : ElabScope → String → Nat) (p : Part) : Call → ElabScope → Nat :=
  value fun sc => scheme (c sc) (h sc) p

private theorem part_price (k : String → Nat) : exprPotential (scheme u k p).w = price u p := by
  cases p <;> rfl

/-- The unreserved component at the charge `u`: `SlicePayment.paymentAt` or `TryPushCodings.asked`. -/
private abbrev bare (u : String → Nat) (sc : ElabScope) (i : Call) : Part → Nat
  | .payment => SlicePayment.paymentAt u i sc
  | .leading => TryPushCodings.asked (count u) i

/-- Heads cost nothing in a statement without a call statement. -/
private theorem part_plain {s : RawStmt} (none : s.flatMapDeep roots = []) :
    part c h p (.stmt s) sc = bare (c sc) sc (.stmt s) p := by
  simp only [part, value, Scheme.weight, none, most, Nat.max_zero, part_price]
  cases p
  · exact congrArg _ (Nat.one_mul _)
  · exact congrArg _ (Nat.zero_mul _)

/-- **The send costs its own expressions**; the target is not one of them in a declaration. -/
theorem send_value (g : Bool) : part c h p (.stmt (.send T x r a g)) sc =
    most (price (c sc) p) (RawStmt.send T x r a g).exprs := by
  rw [part_plain (by rw [RawStmt.flatMapDeep_eq]; rfl)]; cases p <;> rfl

/-- A name costs nothing. -/
theorem name_free (n : String) : price u p (.name n) = 0 := by cases p <;> rfl

/-- What the send pays for: receiver, amount and, in an assignment, target. -/
theorem send_covers : price (c sc) p r ≤ part c h p (.stmt (.send T x r a true)) sc ∧
    price (c sc) p a ≤ part c h p (.stmt (.send T x r a true)) sc ∧
    (T = none → price (c sc) p x ≤ part c h p (.stmt (.send T x r a true)) sc) := by
  rw [send_value]
  cases T <;> simp only [RawStmt.exprs, most, reduceCtorEq, false_implies, and_true, forall_const] <;> omega

/-- The passes treat each operand of a send on its own. -/
private theorem prepared_each [FreshNames]
    (prep : Prepared C sc Γ (.send T x r a true) (.send T x' r' a' true)) :
    Prepared C sc Γ (.eval [x]) (.eval [x']) ∧ Prepared C sc Γ (.eval [r]) (.eval [r']) ∧
      Prepared C sc Γ (.eval [a]) (.eval [a']) := by
  have split {f : RawExpr → Except String RawExpr} {x r a s}
      (run : (RawStmt.send T x r a true).mapExprsM f = .ok s) :
      ∃ x' r' a', s = .send T x' r' a' true ∧ f x = .ok x' ∧ f r = .ok r' ∧ f a = .ok a' := by
    obtain ⟨_, hx, run⟩ := bind_ok run
    obtain ⟨_, hr, run⟩ := bind_ok run
    obtain ⟨_, ha, ⟨⟩⟩ := bind_ok run
    exact ⟨_, _, _, rfl, hx, hr, ha⟩
  have one {f : RawExpr → Except String RawExpr} {e e'} (run : f e = .ok e') :
      (RawStmt.eval [e]).mapExprsM f = .ok (.eval [e']) := by
    simp only [RawStmt.mapExprsM, List.mapM_cons, List.mapM_nil, run]; rfl
  obtain ⟨_, _, _, order, fn, bytes, narrow⟩ := prep
  obtain ⟨_, _, _, rfl, ox, or, oa⟩ := split order
  obtain ⟨_, _, _, rfl, fx, fr, fa⟩ := split fn
  obtain ⟨_, mid, eq⟩ := bind_ok bytes
  obtain ⟨_, _, _, rfl, bx, br, ba⟩ := split mid
  cases eq
  obtain ⟨_, _, _, ⟨⟩, nx, nr, na⟩ := split narrow
  have all {e e₁ e₂ e₃ e'} (h₁ : RawExpr.orderNamed sc.funs e = .ok e₁) (h₂ : fnPure C Γ e₁ = .ok e₂)
      (h₃ : bytesPure C Γ e₂ = .ok e₃) (h₄ : narrowPure C sc.unchecked Γ e₃ = .ok e') :
      Prepared C sc Γ (.eval [e]) (.eval [e']) :=
    ⟨_, _, _, one h₁, one h₂, by unfold bytesStmt; rw [one h₃]; rfl, one h₄⟩
  exact ⟨all ox fx bx nx, all or fr br nr, all oa fa ba na⟩

/-- **Preprocessing raises no operand**, nor the target, also where the send does not pay for it. -/
theorem prepared_le [FreshNames] (ok : Passes u p)
    (prep : Prepared C sc Γ (.send T x r a true) (.send T x' r' a' true)) :
    price u p x' ≤ price u p x ∧ price u p r' ≤ price u p r ∧ price u p a' ≤ price u p a := by
  have one {e e'} (run : Prepared C sc Γ (.eval [e]) (.eval [e'])) : price u p e' ≤ price u p e := by
    have : peak (price u p) (.eval [e']) ≤ peak (price u p) (.eval [e]) := by
      cases p <;> first | exact PassPaymentCharges.prepared_peak ok.1 run | exact PassCodings.prepared_peak ok run
    simpa only [peak, RawStmt.exprs, most, Nat.max_zero] using this
  have ⟨hx, hr, ha⟩ := prepared_each prep
  exact ⟨one hx, one hr, one ha⟩

/-- Hoisting an expression requests hoists and statements without a call statement. -/
private theorem request_plain {e : RawExpr} {i : Call} (q : Requests C R e i) :
    (∃ e', i = .hoist e') ∨ ∃ s, i = .stmt s ∧ s.flatMapDeep roots = [] := by
  induction q with
  | call | named => exact .inl ⟨_, rfl⟩
  | operand _ _ ih => exact ih
  | generated g =>
    refine .inr ⟨_, rfl, ?_⟩
    cases g with
    | assign | opAssign => simp [RawStmt.flatMapDeep, roots]
    | power _ _ _ _ _ hs | shortCircuit _ _ _ hs | ternary _ _ _ hs =>
      simp only [powerBlock, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;> simp [RawStmt.flatMapDeep, roots]

/-- **A request of hoisting `e` costs no more than `e`**, whatever the heads cost, given `ok` and `keep`. -/
theorem request_le (ok : Passes (c sc) p) (keep : OutputsKeep R c p) {e : RawExpr} {i : Call}
    (q : Requests C R e i) : part c h p i sc ≤ price (c sc) p e := by
  have same : part c h p i sc = bare (c sc) sc i p := by
    rcases request_plain q with ⟨_, rfl⟩ | ⟨s, rfl, none⟩
    · cases p <;> rfl
    · exact part_plain none
  rw [same]
  cases p with
  | payment =>
    exact StatementLexLift.stays_nat_iff.mp
      (LoopPaymentCharges.requests_stays (sc := sc) ok.2 (keep sc) q)
  | leading => exact TryPushCodings.requests_le ok (keep sc) q

/-- **The receive request, read in another scope `sc'`**: no more than the amount as the statement
reads it, where the head `receive` is free at `sc'` and the amount does not cost more there. -/
theorem receive_le {amount : RawExpr} (free : h sc' "receive" = 0)
    (scopes : price (c sc') p amount ≤ price (c sc) p amount) :
    part c h p (.callRet "receive" [amount] none 256 true false false true) sc' ≤
      price (c sc) p amount := by
  simp only [part, value, DispatchReserve.scheme_call, free, part_price, exprPotentials]
  omega

/-- An outcome write costs its target. -/
theorem write_eq (b : Bool) : part c h p (.stmt (.assign x (.bool b))) sc = price (c sc) p x := by
  rw [part_plain (by rw [RawStmt.flatMapDeep_eq]; rfl)]
  cases p <;> exact Nat.max_zero _

/-- **No request of the arm costs more than the send**, at charges that meet `ok` and `keep`, where the head
`receive` is free and a branch charges alike; `scopes` compares the reader of `receive` with the statement's. -/
theorem sites_le [FreshNames] (ok : Passes (c sc) p) (keep : OutputsKeep R c p)
    (free : ∀ d, h (receiveReader d sc) "receive" = 0)
    (scopes : ∀ d e, price (c (receiveReader d sc)) p e ≤ price (c sc) p e)
    (branch : c {sc with top := false} = c sc) :
    Sites C R T x r a sc fun i sc' => part c h p i sc' ≤ part c h p (.stmt (.send T x r a true)) sc := by
  have ⟨hr, ha, hx⟩ := send_covers (T := T) (x := x) (r := r) (a := a) (c := c) (h := h) (p := p) (sc := sc)
  have target {Γ x' r' a'} (prep : Prepared C sc Γ (.send T x r a true) (.send T x' r' a' true))
      (known : Target T x') : price (c sc) p x' ≤ part c h p (.stmt (.send T x r a true)) sc := by
    rcases known with none | ⟨n, rfl⟩
    · exact Nat.le_trans (prepared_le ok prep).1 (hx none)
    · rw [name_free]; exact Nat.zero_le _
  constructor
  case operands =>
    rintro Γ x' r' a' prep e (rfl | rfl) i q
    · exact Nat.le_trans (request_le ok keep q) (Nat.le_trans (prepared_le ok prep).2.1 hr)
    · exact Nat.le_trans (request_le ok keep q) (Nat.le_trans (prepared_le ok prep).2.2 ha)
  case body =>
    intro Γ x' r' a' prep v out d _ _
    exact Nat.le_trans (receive_le (free d) (scopes d v))
      (Nat.le_trans (keep sc a' v out) (Nat.le_trans (prepared_le ok prep).2.2 ha))
  case write => intro Γ x' r' a' prep known b; rw [write_eq]; exact target prep known
  case nested => intro Γ x' r' a' prep known; rw [write_eq, branch]; exact target prep known

/-! ## The two reserved components -/

/-- **The two scopes charge the same calls**: the reader of `receive` replaces the declaration of
`receive` but keeps every name, and `lead` asks a scope only which names it declares. -/
theorem reader_lead (d : FunDecl) (sc : ElabScope) :
    LeadingCount.lead (receiveReader d sc) = LeadingCount.lead sc := by
  have same : CallCodings.coding (receiveReader d sc) = CallCodings.coding sc := by
    funext f
    simp only [CallCodings.coding, receiveReader, List.all_map]
    congr 2; funext ⟨n, e⟩
    simp only [Function.comp]; split <;> rfl
  funext f; simp only [LeadingCount.lead, LeadingCount.counted, same]

/-- The unreserved charges and the reserves of `DispatchReserve.leading` and `DispatchReserve.payment`. -/
abbrev unit : Part → Nat | .leading => 1 | .payment => 3
@[inherit_doc unit] abbrev plain : Part → ElabScope → String → Nat
  | .leading => LeadingCount.lead
  | .payment => fun _ => SlicePayment.sliced LoopPayment.hoistWeights.call

/-- The charge of calls with the reserve at `#callValue`. -/
noncomputable abbrev reserved (p : Part) (sc : ElabScope) : String → Nat :=
  DispatchReserve.charge (· = callValueName) (unit p) (plain p sc)

/-- The charge of heads: that of `#callValue`, every other head being free. -/
noncomputable abbrev heads (p : Part) (sc : ElabScope) (f : String) : Nat :=
  if f = callValueName then max (plain p sc f) (unit p) else 0

/-- `DispatchReserve.leading` or `DispatchReserve.payment`, as the example checks. -/
noncomputable abbrev component (p : Part) : ElabScope → Scheme := held (unit p) (plain p) p

example : component .leading = leading ∧ component .payment = payment := ⟨rfl, rfl⟩

/-- The reserved charges meet the conditions of the passes and of the hoister. -/
theorem reserved_ok (p : Part) (sc : ElabScope) : Passes (reserved p sc) p := by
  have both := DispatchReserve.reserved_passes (K := (· = callValueName))
    (fun f w eq => DispatchReserve.callable_written f w (.inl eq)) sc
  cases p with
  | leading => exact both.2
  | payment => exact ⟨both.1, (if_neg (by decide)).trans
    (show SlicePayment.sliced LoopPayment.hoistWeights.call bytesLitName = 0 by decide)⟩

/-- **An expression costs the same at the reader of `receive`** as at that of the statement. -/
theorem reader_price (p : Part) (d : FunDecl) (sc : ElabScope) :
    price (reserved p (receiveReader d sc)) p = price (reserved p sc) p := by
  cases p with
  | leading => simp only [reserved, plain, reader_lead]
  | payment => rfl

/-- **An outcome write to a name drops** where the receiver or the amount costs a unit. -/
theorem name_drops (p : Part) (n : String) (top b : Bool)
    (paid : 0 < price (reserved p sc) p r ∨ 0 < price (reserved p sc) p a) :
    value (component p) (.stmt (.assign (.name n) (.bool b))) {sc with top} <
      value (component p) (.stmt (.send T x r a true)) sc := by
  have covers := send_covers (T := T) (x := x) (r := r) (a := a) (c := reserved p) (h := heads p)
    (p := p) (sc := sc)
  change part (reserved p) (heads p) p _ _ < part (reserved p) (heads p) p _ _
  rw [write_eq, name_free]
  omega

/-- **A loop unit**: what hoisting an operand of a power requests drops below the power, given `keep`. -/
theorem power_drops (keep : OutputsKeep R (reserved .payment) .payment) {b e o : RawExpr} {i : Call}
    (operand : o = b ∨ o = e) (q : Requests C R o i) :
    value payment i sc < price (reserved .payment sc) .payment (.binop .pow b e) := by
  have low : value payment i sc ≤ _ := request_le (h := heads .payment) (reserved_ok .payment sc) keep q
  have : price (reserved .payment sc) .payment (.binop .pow b e) =
    1 + max (price (reserved .payment sc) .payment b) (price (reserved .payment sc) .payment e) := rfl
  rcases operand with rfl | rfl <;> omega

/-- A call of `#callValue` costs a unit in both components. -/
theorem callValue_pays (p : Part) (as : List RawExpr) :
    0 < price (reserved p sc) p (.call callValueName as) := by
  have : 0 < reserved p sc callValueName := by
    simp only [reserved, DispatchReserve.charge, if_true]; cases p <;> simp only [unit] <;> omega
  cases p <;> exact Nat.lt_of_lt_of_le this (Nat.le_add_right _ _)

/-- **A coding unit**: an encoder that the scope does not declare. -/
theorem encoder_pays {f : String} (encoder : encodeBuiltin f = true)
    (builtin : sc.funs.all (·.1 != f) = true) (as : List RawExpr) :
    0 < price (reserved .leading sc) .leading (.call f as) :=
  Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_eq Nat.one_pos (LeadingCount.lead_encoder encoder builtin).symm)
    (Nat.le_trans (DispatchReserve.charge_le _ _).1 (Nat.le_add_right (reserved .leading sc f) _))

/-- Two components that do not rise, before one that drops where they tie. -/
private theorem lift {d e : Call → ElabScope → Nat} {i j : Call} (one : d i sc' ≤ d j sc)
    (two : e i sc' ≤ e j sc) (last : d i sc' = d j sc → e i sc' = e j sc → q i sc' < q j sc) :
    WellFoundedRelation.rel (pair (pair d e) q i sc') (pair (pair d e) q j sc) := by
  refine StatementLexLift.rel_iff.mpr ?_
  rcases Nat.lt_or_eq_of_le one with one | one
  · exact .first (StatementLexLift.rel_iff.mpr (.first one))
  rcases Nat.lt_or_eq_of_le two with two | two
  · exact .first (StatementLexLift.rel_iff.mpr (.inr ⟨one, two⟩))
  · exact .inr ⟨Prod.ext one two, last one two⟩

section Reserved
variable [FreshNames]

/-- **No request of the arm raises `DispatchReserve.leading` or `DispatchReserve.payment`**
(see `component`), the receive request at `receiveReader`, if hoisted values keep their cost bound (`keep`). -/
theorem component_le (p : Part) (keep : OutputsKeep R (reserved p) p) :
    Sites C R T x r a sc fun i sc' =>
      value (component p) i sc' ≤ value (component p) (.stmt (.send T x r a true)) sc :=
  sites_le (reserved_ok p sc) keep (fun _ => if_neg (by decide))
    (fun d e => Nat.le_of_eq (congrFun (reader_price p d sc) e)) (by cases p <;> rfl)
/-- **Strict drops** at the prepared operands, given `keep`: an outcome write where the target costs less
than the send, a request of an operand where that operand does, and `receive` where the amount does. -/
theorem strict_drops (p : Part) (keep : OutputsKeep R (reserved p) p)
    (prep : Prepared C sc Γ (.send T x r a true) (.send T x' r' a' true)) :
    let cost := price (reserved p sc) p
    let whole := value (component p) (.stmt (.send T x r a true)) sc
    (cost x < whole → ∀ top b, value (component p) (.stmt (.assign x' (.bool b))) {sc with top} < whole) ∧
    (∀ e i, (e = r' ∧ cost r < whole ∨ e = a' ∧ cost a < whole) → Requests C R e i →
      value (component p) i sc < whole) ∧
    (cost a < whole → ∀ v d, R a' v → value (component p)
      (.callRet "receive" [v] none 256 true false false true) (receiveReader d sc) < whole) := by
  have ⟨hx, hr, ha⟩ := prepared_le (reserved_ok p sc) prep
  refine ⟨fun low top b => ?_, fun e i low q => ?_, fun low v d out => ?_⟩
  · cases p <;> exact Nat.lt_of_le_of_lt (Nat.le_of_eq (write_eq (c := reserved _) (h := heads _) b))
      (Nat.lt_of_le_of_lt hx low)
  · have low' := request_le (h := heads p) (reserved_ok p sc) keep q
    rcases low with ⟨rfl, low⟩ | ⟨rfl, low⟩ <;>
      exact Nat.lt_of_le_of_lt (Nat.le_trans low' ‹_›) low
  · exact Nat.lt_of_le_of_lt (Nat.le_trans (receive_le (c := reserved p) (h := heads p)
      (if_neg (by decide)) (Nat.le_of_eq (congrFun (reader_price p d sc) v)))
      (Nat.le_trans (keep sc a' v out) ha)) low

/-! ## The rank `pair (pair leading payment) q` -/

/-- The reserved rank, before a last component `q`. -/
noncomputable abbrev rank (q : Call → ElabScope → Nat) : Call → ElabScope → (Nat × Nat) × Nat :=
  pair (pair (value leading) (value payment)) q

/-- What is asked of `q`: a drop where both reserved components tie. Left to `et3r-rank-closed-stmt`. -/
abbrev TieDrops (C : Contract) (R : RawExpr → RawExpr → Prop) (q : Call → ElabScope → Nat)
    (T : Option RawTy) (x r a : RawExpr) (sc : ElabScope) : Prop :=
  Sites C R T x r a sc fun i sc' =>
    value leading i sc' = value leading (.stmt (.send T x r a true)) sc →
    value payment i sc' = value payment (.stmt (.send T x r a true)) sc →
    q i sc' < q (.stmt (.send T x r a true)) sc

/-- **Every request of the arm descends at the reserved rank** if `q` drops at the ties, given `keep`. -/
theorem descends (keep : ∀ p, OutputsKeep R (reserved p) p) (tie : TieDrops C R q T x r a sc) :
    Sites C R T x r a sc fun i sc' =>
      WellFoundedRelation.rel (rank q i sc') (rank q (.stmt (.send T x r a true)) sc) := by
  have one := component_le (C := C) (T := T) (x := x) (r := r) (a := a) (sc := sc) .leading (keep _)
  have two := component_le (C := C) (T := T) (x := x) (r := r) (a := a) (sc := sc) .payment (keep _)
  exact ⟨fun _ _ _ _ g e o i q => lift (one.1 _ _ _ _ g e o i q) (two.1 _ _ _ _ g e o i q) (tie.1 _ _ _ _ g e o i q),
    fun _ _ _ _ g v o d l k => lift (one.2 _ _ _ _ g v o d l k) (two.2 _ _ _ _ g v o d l k)
      (tie.2 _ _ _ _ g v o d l k),
    fun _ _ _ _ g k b => lift (one.3 _ _ _ _ g k b) (two.3 _ _ _ _ g k b) (tie.3 _ _ _ _ g k b),
    fun _ _ _ _ g k => lift (one.4 _ _ _ _ g k) (two.4 _ _ _ _ g k) (tie.4 _ _ _ _ g k)⟩

/-! ## The residual: a declaration whose target is not a name -/

/-- `T #callValue() = 0.call{value: 0}("")`, for which the final arm requests nothing (`refused`). -/
def odd (T : RawTy) : RawStmt := .send (some T) (.call callValueName []) (.num 0) (.num 0) true

private theorem odd_prepared (C : Contract) (sc : ElabScope) (Γ : ECtx) (T : RawTy) :
    Prepared C sc Γ (odd T) (odd T) := by
  have width : bytesTy? callValueName = none := by
    unfold bytesTy?
    rw [HoistConditional.prefix_first_ne_export callValueName "bytes" (by decide) (by decide)]; rfl
  have order (e : RawExpr) (plain : e = .call callValueName [] ∨ e = .num 0) :
      e.orderNamed sc.funs = .ok e := by
    obtain ⟨n, fuel⟩ : ∃ n, RawExpr.mapMSlack + e.fuel = n + 1 :=
      ⟨_, (Nat.sub_add_cancel (m := 1) (by unfold RawExpr.mapMSlack; omega)).symm⟩
    unfold RawExpr.orderNamed RawExpr.mapM
    rw [fuel, RawExpr.mapMFuel_succ]
    rcases plain with rfl | rfl <;>
      simp only [show ModOp.ofName? callValueName = none by decide, ite_self] <;> rfl
  have bytes : bytesPure C Γ (.call callValueName []) = .ok (.call callValueName []) := by
    rw [bytesPure_call C Γ _ _ (by decide)]
    simp (decide := true) only [List.mapM_nil, width, if_false]
    rcases lookupBy callValueName C.funs with _ | d
    · rfl
    · cases h : d.params <;> simp [h, pure, Except.pure, bind, Except.bind]
  refine ⟨odd T, odd T, odd T, ?_, ?_, ?_, ?_⟩ <;> unfold odd
  · simp only [RawStmt.mapExprsM, order _ (.inl rfl), order _ (.inr rfl)]; rfl
  · simp only [RawStmt.mapExprsM, (fnPure_other C Γ).1, fnPure_call_nil]; rfl
  · simp only [bytesStmt, RawStmt.mapExprsM, (bytesPure_other C Γ).1, bytes]; rfl
  · simp only [RawStmt.mapExprsM, (narrowPure_other C sc.unchecked Γ).1, narrowPure_call,
      List.mapM_nil]; rfl

/-- **Without `Target` the write comparison is false** at both components, in every contract and scope:
a declaration does not pay for its target, which the write costs. -/
theorem odd_rises (C : Contract) (sc sc' : ElabScope) (Γ : ECtx) (T : RawTy) (b : Bool) :
    Prepared C sc Γ (odd T) (odd T) ∧ ¬ Target (some T) (.call callValueName []) ∧
    value leading (.stmt (odd T)) sc < value leading (.stmt (.assign (.call callValueName []) (.bool b))) sc' ∧
    value payment (.stmt (odd T)) sc < value payment (.stmt (.assign (.call callValueName []) (.bool b))) sc' := by
  have both (p : Part) : value (component p) (.stmt (odd T)) sc <
      value (component p) (.stmt (.assign (.call callValueName []) (.bool b))) sc' := by
    change part (reserved p) (heads p) p _ _ < part (reserved p) (heads p) p _ _
    rw [odd, send_value, write_eq]
    refine Nat.lt_of_le_of_lt (Nat.le_of_eq ?_) (callValue_pays p [])
    cases p <;> rfl
  exact ⟨odd_prepared C sc Γ T, by simp [Target], both .leading, both .payment⟩

/-- **So the premise `write` of `anyValueSendV2` is false at `odd T` and the reserved rank**, whatever `q` is. -/
theorem odd_write_fails (C : Contract) (sc : ElabScope) (T : RawTy) (q : Call → ElabScope → Nat) :
    ¬ ∀ Γ x' r' a', Prepared C sc Γ (odd T) (.send (some T) x' r' a' true) → ∀ b,
      WellFoundedRelation.rel (rank q (.stmt (.assign x' (.bool b))) sc) (rank q (.stmt (odd T)) sc) := by
  intro all
  have rise := (odd_rises C sc sc [] T true).2.2.1
  have fall := StatementLexLift.rel_iff.mp (all [] _ _ _ (odd_prepared C sc [] T) true)
  rcases fall.stays with fall | same
  · exact Nat.not_lt.mpr (StatementLexLift.stays_nat_iff.mp (StatementLexLift.rel_iff.mp fall).stays) rise
  · exact Nat.ne_of_gt rise (congrArg Prod.fst same)

/-- **After the hoists the arm asks the knot nothing where a declared target is not a name.** -/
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

/-- **The field `sendAllGas` at one entry**, in any order, from the bounds in `Sites`. It asks less
than `anyValueSendV2`: a write only at a `Target`. -/
theorem sendAllGas_at {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))] {m : Call → ElabScope → α}
    (out : WithinV2 C R m) (T : Option RawTy) (x r a : RawExpr) (sc st memo)
    (own : Sites C R T x r a sc fun i sc' =>
      WellFoundedRelation.rel (m i sc') (m (.stmt (.send T x r a true)) sc)) :
    StmtArmConditional.StmtSelectedDecreasesAt C m (.send T x r a true) sc st memo := by
  refine send_route T x r a true sc st memo (fun x' r' a' prep e chosen =>
    low_hoistsV2 out (own.operands _ x' r' a' prep e chosen)) ?_
  intro x' r' a' prep c v ⟨_, _, _, _, _, run⟩ st' memo'
  by_cases known : Target T x'
  · refine gas_final T x' c v sc st' memo' ⟨fun d found plain _ _ => ?_, fun b _ _ =>
      Prod.Lex.right _ (own.write _ x' r' a' prep known b), fun _ _ =>
      V2.under_branch rfl rfl rfl (own.nested _ x' r' a' prep known)⟩
    change Prod.Lex _ _ ((receiveReader d sc).callRank C false, _) (sc.callRank C false, _)
    rw [show (receiveReader d sc).callRank C false = sc.callRank C false by
      simp [ElabScope.callRank, receiveReader, ElabScope.unframedCount]]
    exact Prod.Lex.right _ (own.body _ x' r' a' prep v (out a' sc _ ⟨_, _, _, _, run⟩) d found plain)
  · cases T with
    | none => exact absurd (.inl rfl) known
    | some U => exact refused U (fun n eq => known (.inr ⟨n, eq⟩)) c v sc st' memo'

/-- **The field `StatementFamilies.sendAllGas` at the reserved rank**, from the output relation
(`out`, `keep`) and the last component where both reserved components tie (`tie`). -/
theorem sendAllGas (out : WithinV2 C R (rank q)) (keep : ∀ p, OutputsKeep R (reserved p) p)
    (tie : ∀ T x r a sc, TieDrops C R q T x r a sc) :
    ∀ T x r a, Always C (rank q) (.send T x r a true) := fun T x r a sc st memo =>
  sendAllGas_at out T x r a sc st memo (descends keep (tie T x r a sc))

end Reserved

/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementSendReserve.component_le' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms component_le
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementSendReserve.strict_drops' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms strict_drops
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementSendReserve.name_drops' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms name_drops
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementSendReserve.power_drops' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms power_drops
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementSendReserve.encoder_pays' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms encoder_pays
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementSendReserve.odd_write_fails' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms odd_write_fails
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementSendReserve.sendAllGas' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sendAllGas

end Solidity.ElabKnotLaws.RankClosed.StatementSendReserve

import Solidity.Correctness.Elab.KnotStable.RankClosed.DispatchReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementOpAssignGeneralOrder
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementUncheckedPushGeneralOrder

/-!
# Compound assignments and unchecked push updates at the reserved components

`DispatchReserve.value` at `DispatchReserve.leading` and at `DispatchReserve.payment` is compared from
the statements of `StatementOpAssignGeneralOrder` and `StatementUncheckedPushGeneralOrder` to the
requests that these modules name, at the reader of the statement and after its passes.

* `opAssign`: from `l op= r`, `op` with no compound form, to what the two prepared operands request
  and to the rewritten assignment.
* `push`: from `b.push() op= r`, `b.push()++` and `b.push()--` in an `unchecked` scope to the capture
  and the push that are written. The payment excludes `**`.
* `opAssign_drops`, `power_drops`, `captured_drops`: strict descent where the requested operand costs
  less than the other one; where it is an operand of `**` (the payment); and at the push after a
  capture whose operand costs more than the receiver, at every operator but `**`.
* `opAssign_reserved`, `push_reserved`: the bounds at `leading` and `payment`. `siteComparisons` and
  `push_low` put both before a last component `q`, in the form that the two modules take. That `q`
  drops where both are equal (`Ties`) is a hypothesis here.

The bounds hold for charges of calls and of heads that read the scope, if the names in
`TryPushCodings.Written` are free (`Free`). `reserved_free` gives this for a reserve at any other names,
by `DispatchReserve.reserved_passes`. That a hoisted value costs no more than its source (`Keeps`)
is a hypothesis, to be supplied by `et3r-rank-open-discharge`. The pushes do not need it.

**The payment can rise at `b.push() **= r`**, for which production writes `b.push(0 ** r)`, whose `**`
costs one; `LoopPayment.push_power_raises` has this for the unreserved payment. `power_low` gives the
drop of the rank where the prepared `r` costs less than the statement, and `power_iff` says when the
push costs at most a bound. `power_rises` is a rise by one where the count is equal. So the comparisons
of the push module fail at `**` for these two components before any last one in `Nat` (`power_fails`).
Solidity has no `**=`, but the field `pushOpAssign` of `StatementCasesV2.StatementFamilies` ranges over
every operator. That this field itself fails is not shown. The case is left to `et3r-rank-closed-stmt`.

Pushes in a checked scope are not treated, and `Solidity.Goals.elabKernelTotal` is not proved here.
-/
namespace Solidity.ElabKnotLaws.RankClosed.StatementUpdateReserve
open Semantics ElabV2 ElabAgree StmtDecreases HoistCallTailDecreases DispatchReserve
open ElabV3 (exprPotential)
open ElabLoopMeasure (stmtCount)
open LoopCodings (peak peak_le most)
open LoopPayment (hoistWeights)
open OutputCodings (count callWeights)
open SlicePayment (sliced withCalls)
open StatementLexLift (pair rel_iff stays_nat_iff)
open TryPushCodings (Written)
open StatementOpAssignGeneralOrder (SiteComparisons)

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {S : ElabScope → Scheme} {sc : ElabScope}
  {c h : ElabScope → String → Nat} {p : Part} {n : Nat} {Γ : ECtx} {s s' : RawStmt} {i : Call}

/-! ## The premises -/

/-- **The names that the passes and the generated statements write are free**, in every scope. -/
def Free (c : ElabScope → String → Nat) : Prop := ∀ sc f, Written f → c sc f = 0

/-- **A hoisted value costs no more than its source.** Assumed where it is used, not proved for the
final `R`. -/
def Keeps (S : ElabScope → Scheme) (R : RawExpr → RawExpr → Prop) : Prop :=
  ∀ sc a a', R a a' → value S (.hoist a') sc ≤ value S (.hoist a) sc

/-- A component whose charges of calls and of heads may both read the scope. -/
abbrev at_ (c h : ElabScope → String → Nat) (p : Part) (sc : ElabScope) : Scheme :=
  scheme (c sc) (h sc) p

/-! ## Expressions, passes and requests -/

/-- An expression of a statement costs at most the statement. -/
private theorem own_le (low : peak (exprPotential (S sc).w) s' ≤ peak (exprPotential (S sc).w) s)
    {e : RawExpr} (he : e ∈ s'.exprs) : value S (.hoist e) sc ≤ value S (.stmt s) sc :=
  Nat.le_trans (Nat.le_trans ((peak_le.mp (Nat.le_refl _)).1 e he) low)
    (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_add_right _ _))

/-- A statement without a loop, a block or a call that `roots` charges costs its expressions. -/
private theorem flat (loops : stmtCount s = 0) (none : roots s = []) (blocks : s.blocks = [])
    (all : ∀ e ∈ s.exprs, value S (.hoist e) sc ≤ n) : value S (.stmt s) sc ≤ n :=
  Fits.value ⟨loops, weight_le.mpr ⟨all, none ▸ Nat.zero_le _, blocks ▸ nofun⟩⟩

private theorem free_writes (free : Free c) (sc : ElabScope) :
    PassPaymentCharges.FreeWrites (c sc) := ⟨fun f w _ => free sc f w⟩

private theorem conditions (free : Free c) (sc : ElabScope) :
    TryPushCodings.Conditions (count (c sc)) := TryPushCodings.count_conditions (free sc)

section Passes
variable [FreshNames]

/-- **After the four passes** an expression costs at most the source statement. -/
theorem prepared_le (free : Free c) (prep : StmtDecreases.Prepared C sc Γ s s') {e : RawExpr}
    (he : e ∈ s'.exprs) : value (at_ c h p) (.hoist e) sc ≤ value (at_ c h p) (.stmt s) sc := by
  refine own_le ?_ he
  cases p
  · exact PassPaymentCharges.prepared_peak (free_writes free sc) prep
  · exact PassCodings.prepared_peak (conditions free sc) prep

/-- **After the three passes before the wrapped push.** -/
theorem passed_le (free : Free c) (prep : Passed C sc Γ s s') {e : RawExpr}
    (he : e ∈ s'.exprs) : value (at_ c h p) (.hoist e) sc ≤ value (at_ c h p) (.stmt s) sc := by
  refine own_le ?_ he
  cases p
  · exact PassPaymentCharges.passes_keep (free_writes free sc) sc s s' prep
  · exact PassCodings.passesKeep (conditions free sc) sc s s' prep

end Passes

/-- No statement that hoisting requests makes a call by a call statement, so heads do not matter. -/
private theorem requests_heads {e : RawExpr} (req : Requests C R e i) (c k k' : String → Nat) :
    value (fun _ => scheme c k p) i sc = value (fun _ => scheme c k' p) i sc := by
  induction req with
  | call | named => cases p <;> rfl
  | operand _ _ ih => exact ih
  | generated g =>
    cases g with
    | power _ _ _ _ _ hs | shortCircuit _ _ _ hs | ternary _ _ _ hs =>
      simp only [powerBlock, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;> cases p <;>
        simp [value, Scheme.weight, scheme, RawStmt.flatMapDeep_eq, roots, RawStmt.blocks, most]
    | assign | opAssign =>
      cases p <;> simp [value, Scheme.weight, scheme, RawStmt.flatMapDeep_eq, roots, RawStmt.blocks, most]

/-- **What hoisting an expression requests costs at most the expression.** -/
theorem requests_le (free : Free c) (keep : Keeps (at_ c h p) R) {e : RawExpr}
    (req : Requests C R e i) : value (at_ c h p) i sc ≤ value (at_ c h p) (.hoist e) sc := by
  have here : value (at_ c h p) i sc = value (fun _ => scheme (c sc) (h sc) p) i sc := by
    cases i <;> rfl
  rw [here, requests_heads req (c sc) (h sc) fun _ => 0]
  cases p with
  | payment =>
    rw [value_payment]
    exact stays_nat_iff.mp (LoopPaymentCharges.requests_stays (sc := sc) (sc' := sc)
      (free sc _ (.fixed (by decide))) (keep sc) req)
  | leading =>
    refine Nat.le_trans (Nat.le_of_eq (value_count (fun _ => c sc) i sc)) ?_
    exact TryPushCodings.requests_le (conditions free sc) (keep sc) req

/-! ## Compound assignment -/

/-- **Narrowing one node does not raise the count along a path**, where the written names are free. -/
private theorem narrowNode_count [FreshNames] {u : String → Nat} (free : ∀ f, Written f → u f = 0)
    (unc : Bool) (e : RawExpr) :
    ElabNarrowBounds.Obs (narrowWrapNode C unc Γ e) (count u · ≤ count u e) := by
  have type (q m) : u (tyName q m) = 0 := free _ (.type q m)
  have fixed : u "uint" = 0 ∧ u "int" = 0 := ⟨free _ (.fixed (by decide)), free _ (.fixed (by decide))⟩
  have branch {q : Prop} [Decidable q] {x y : Except String RawExpr} {Q : RawExpr → Prop}
      (yes : ElabNarrowBounds.Obs x Q) (no : ElabNarrowBounds.Obs y Q) :
      ElabNarrowBounds.Obs (if q then x else y) Q := by split <;> assumption
  unfold narrowWrapNode
  dsimp only
  repeat' first
    | cases ‹RawExpr.binop _ _ _ = .binop .shl _ _›
    | with_reducible exact ElabNarrowBounds.obs_pure (Nat.le_refl _)
    | (with_reducible refine ElabNarrowBounds.obs_pure ?_
       (repeat' split) <;> simp only [count, callWeights, exprPotential, ElabV3.exprPotentials, type, fixed] <;>
         omega; done)
    | (intro _ run; cases run; done)
    | rw [pure_bind]
    | with_reducible refine branch ?_ ?_
    | with_reducible refine ElabNarrowBounds.obs_any fun _ => ?_
    | split

/-- A narrowed operation costs at most its operands. -/
private theorem narrowed_le [FreshNames] (free : Free c) {op : BinOp} {l r e : RawExpr} {unc : Bool}
    (power : op ≠ .pow) (run : narrowWrapNode C unc Γ (.binop op l r) = .ok e)
    (left : value (at_ c h p) (.hoist l) sc ≤ n) (right : value (at_ c h p) (.hoist r) sc ≤ n) :
    value (at_ c h p) (.hoist e) sc ≤ n := by
  have node : value (at_ c h p) (.hoist (.binop op l r)) sc ≤ n := by
    simp only [value, exprPotential, (scheme_light (c sc) (h sc) p).binary op power] at *; omega
  refine Nat.le_trans ?_ node
  cases p
  · exact PassPaymentCharges.narrowNode_keep (free_writes free sc) unc _ _ run
  · exact narrowNode_count (free sc) unc _ _ run

/-- **The comparisons of `StatementOpAssignGeneralOrder.SiteComparisons`**, for any relation `P` of a
request at its reader to the statement. -/
structure OpAssignSites [FreshNames] (C : Contract) (R : RawExpr → RawExpr → Prop)
    (P : Call → ElabScope → RawStmt → Prop) : Prop where
  left : ∀ (op : BinOp) l r sc Γ l' r', op.hasCompoundAssign = false →
    StmtDecreases.Prepared C sc Γ (.opAssign op l r) (.opAssign op l' r') →
    ∀ i, Requests C R l' i → P i sc (.opAssign op l r)
  right : ∀ (op : BinOp) l r sc Γ l' r', op.hasCompoundAssign = false →
    StmtDecreases.Prepared C sc Γ (.opAssign op l r) (.opAssign op l' r') →
    ∀ i, Requests C R r' i → P i sc (.opAssign op l r)
  rewritten : ∀ (op : BinOp) l r sc Γ l' r', op.hasCompoundAssign = false → Rewrites op = true →
    StmtDecreases.Prepared C sc Γ (.opAssign op l r) (.opAssign op l' r') →
    ∀ l₂ r₂ Γ' e, R l' l₂ → Output R r' r₂ →
      narrowWrapNode C sc.unchecked Γ' (.binop op l₂ r₂) = .ok e → isCall e = true →
      P (.stmt (.assign l₂ e)) sc (.opAssign op l r)

/-- **No request of a compound assignment costs more than the statement.** -/
theorem opAssign [FreshNames] (free : Free c) (keep : Keeps (at_ c h p) R) :
    OpAssignSites C R fun i sc s => value (at_ c h p) i sc ≤ value (at_ c h p) (.stmt s) sc where
  left _ _ _ _ _ _ _ _ prep _ req :=
    Nat.le_trans (requests_le free keep req) (prepared_le free prep (.head _))
  right _ _ _ _ _ _ _ _ prep _ req :=
    Nat.le_trans (requests_le free keep req) (prepared_le free prep (.tail _ (.head _)))
  rewritten op l r sc Γ l' r' _ rewrites prep l₂ r₂ Γ' e target output run _ := by
    have low : value (at_ c h p) (.hoist l₂) sc ≤ value (at_ c h p) (.stmt (.opAssign op l r)) sc :=
      Nat.le_trans (keep sc _ _ target) (prepared_le free prep (.head _))
    have low' : value (at_ c h p) (.hoist r₂) sc ≤ value (at_ c h p) (.stmt (.opAssign op l r)) sc := by
      rcases output with ⟨x, rfl⟩ | output
      · exact Nat.le_trans (Nat.le_of_eq (scheme_light ..).atom) (Nat.zero_le _)
      · exact Nat.le_trans (keep sc _ _ output) (prepared_le free prep (.tail _ (.head _)))
    refine flat rfl rfl rfl fun x hx => ?_
    simp only [RawStmt.exprs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact low
    · exact narrowed_le free (by rintro rfl; cases rewrites) run low low'

/-! ## Unchecked pushes -/

private theorem push_roots (b v : RawExpr) : roots (.call (.field b "push") [v]) = [] := by
  cases b <;> simp [roots, builtinMember]

/-- A push costs its receiver and its value. -/
theorem push_iff {b v : RawExpr} : value (at_ c h p) (.stmt (.call (.field b "push") [v])) sc ≤ n ↔
    value (at_ c h p) (.hoist b) sc ≤ n ∧ value (at_ c h p) (.hoist v) sc ≤ n := by
  have field : value (at_ c h p) (.hoist (.field b "push")) sc = value (at_ c h p) (.hoist b) sc := by
    cases p <;> exact Nat.zero_add _
  constructor
  · intro low
    have own {e} (he : e ∈ (RawStmt.call (.field b "push") [v]).exprs) :=
      Nat.le_trans (own_le (S := at_ c h p) (sc := sc) (Nat.le_refl _) he) low
    exact ⟨field ▸ own (.head _), own (.tail _ (.head _))⟩
  · rintro ⟨receiver, pushed⟩
    refine flat rfl (push_roots b v) rfl fun x hx => ?_
    simp only [RawStmt.exprs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact field ▸ receiver
    · exact pushed

/-- **The pushed value costs at most the operand**; `0 ** r` costs the payment one more. -/
theorem appended_le (free : Free c) {op : BinOp} {r v : RawExpr} (a : Appended op r v)
    (low : value (at_ c h p) (.hoist r) sc ≤ n)
    (power : p = .payment → op = .pow → value (at_ c h p) (.hoist r) sc < n) :
    value (at_ c h p) (.hoist v) sc ≤ n := by
  have type (q m) : c sc (tyName q m) = 0 := free sc _ (.type q m)
  cases a with
  | num | neg => cases p <;> exact Nat.zero_le _
  | same o | zero o | signed _ o | unsigned _ o =>
    rcases o with ⟨q, m, rfl⟩ | ⟨y, rfl⟩ <;> cases p <;>
      simp only [value, scheme, withCalls, callWeights, hoistWeights, exprPotential,
        ElabV3.exprPotentials, type] at * <;> omega
  | other plain =>
    by_cases pow : op = .pow
    · subst pow
      cases p
      · have := power rfl rfl
        simp only [value, scheme, withCalls, hoistWeights, exprPotential] at *; omega
      · simp only [value, scheme, callWeights, exprPotential] at *; omega
    · have := scheme_light (c sc) (h sc) p
      simp only [value, exprPotential, this.binary op pow, this.atom] at *; omega

/-- **What the wrapped push writes costs at most its operands**, but for `0 ** r` at the payment. -/
theorem pushes_le (free : Free c) {op : BinOp} {b r : RawExpr} {t : RawStmt} (written : Pushes op b r t)
    (receiver : value (at_ c h p) (.hoist b) sc ≤ n) (low : value (at_ c h p) (.hoist r) sc ≤ n)
    (power : p = .payment → op = .pow → value (at_ c h p) (.hoist r) sc < n) :
    value (at_ c h p) (.stmt t) sc ≤ n := by
  cases written with
  | capture q m y => exact flat rfl rfl rfl fun x hx => by cases List.mem_singleton.mp hx; exact low
  | push a => exact Iff.mpr push_iff ⟨receiver, appended_le free a low power⟩

/-- **The comparisons that `StatementUncheckedPushGeneralOrder` takes**, at the operators in `A`, for
any relation `P` of a request at its reader to the statement. -/
structure PushSites [FreshNames] (C : Contract) (A : BinOp → Prop)
    (P : Call → ElabScope → RawStmt → Prop) : Prop where
  compound : ∀ op b r sc, A op → sc.unchecked = true → ∀ Γ b' r',
    Passed C sc Γ (.pushOpAssign op b r) (.pushOpAssign op b' r') →
      ∀ t, Pushes op b' r' t → P (.stmt t) sc (.pushOpAssign op b r)
  step : ∀ step b sc, sc.unchecked = true → ∀ Γ b',
    Passed C sc Γ (.pushIncDec step b) (.pushIncDec step b') →
      ∀ t, Pushes (stepOp step) b' (.num 1) t → P (.stmt t) sc (.pushIncDec step b)

/-- **No request of an unchecked push update costs more than the statement**: the count at every
operator, the payment at every operator but `**`. -/
theorem push [FreshNames] (free : Free c) :
    PushSites C (fun op => p = .payment → op ≠ .pow) fun i sc s =>
      value (at_ c h p) i sc ≤ value (at_ c h p) (.stmt s) sc where
  compound _ _ _ _ other _ _ _ _ prep _ written :=
    pushes_le free written (passed_le free prep (.head _)) (passed_le free prep (.tail _ (.head _)))
      fun pay pow => absurd pow (other pay)
  step step _ _ _ _ _ prep _ written :=
    pushes_le free written (passed_le free prep (.head _))
      (Nat.le_trans (Nat.le_of_eq (scheme_light ..).atom) (Nat.zero_le _))
      fun _ pow => by cases step <;> cases pow

/-! ## Strict descent -/

/-- **An operand of a compound assignment that costs less than the other one** requests strictly less
than the statement, such as a name beside an operand with an encoder or a power. -/
theorem opAssign_drops [FreshNames] (free : Free c) (keep : Keeps (at_ c h p) R) {op : BinOp}
    {l r l' r' : RawExpr}
    (prep : StmtDecreases.Prepared C sc Γ (.opAssign op l r) (.opAssign op l' r')) :
    (value (at_ c h p) (.hoist l') sc < value (at_ c h p) (.hoist r') sc → ∀ i, Requests C R l' i →
      value (at_ c h p) i sc < value (at_ c h p) (.stmt (.opAssign op l r)) sc) ∧
    (value (at_ c h p) (.hoist r') sc < value (at_ c h p) (.hoist l') sc → ∀ i, Requests C R r' i →
      value (at_ c h p) i sc < value (at_ c h p) (.stmt (.opAssign op l r)) sc) :=
  ⟨fun less _ req => Nat.lt_of_le_of_lt (requests_le free keep req)
      (Nat.lt_of_lt_of_le less (prepared_le free prep (.tail _ (.head _)))),
    fun less _ req => Nat.lt_of_le_of_lt (requests_le free keep req)
      (Nat.lt_of_lt_of_le less (prepared_le free prep (.head _)))⟩

/-- **The operands of a power in a prepared statement drop the unit of its loop**, at the payment. -/
theorem power_drops [FreshNames] (free : Free c) (keep : Keeps (at_ c h .payment) R)
    (prep : StmtDecreases.Prepared C sc Γ s s') {a b e : RawExpr} (he : .binop .pow a b ∈ s'.exprs)
    (operand : e = a ∨ e = b) (req : Requests C R e i) :
    value (at_ c h .payment) i sc < value (at_ c h .payment) (.stmt s) sc := by
  refine Nat.lt_of_le_of_lt (requests_le free keep req) (Nat.lt_of_lt_of_le ?_ (prepared_le free prep he))
  rcases operand with rfl | rfl <;>
    simp only [value, scheme, withCalls, hoistWeights, exprPotential] <;> omega

/-- **The push after a capture drops** where the captured operand costs more than the receiver: the
capture has paid its encoders and its powers. -/
theorem captured_drops [FreshNames] (free : Free c) {op : BinOp} {b r b' r' v : RawExpr} {y : String}
    (prep : Passed C sc Γ (.pushOpAssign op b r) (.pushOpAssign op b' r'))
    (written : Appended op (.name y) v) (power : op ≠ .pow)
    (less : value (at_ c h p) (.hoist b') sc < value (at_ c h p) (.hoist r') sc) :
    value (at_ c h p) (.stmt (.call (.field b' "push") [v])) sc <
      value (at_ c h p) (.stmt (.pushOpAssign op b r)) sc :=
  Nat.lt_of_le_of_lt (push_iff.mpr ⟨Nat.le_refl _, appended_le free written
      (Nat.le_trans (Nat.le_of_eq (scheme_light ..).atom) (Nat.zero_le _)) fun _ pow => absurd pow power⟩)
    (Nat.lt_of_lt_of_le less (passed_le free prep (.tail _ (.head _))))

/-! ## At the reserved components -/

/-- **A reserve at names that no pass writes keeps the written names free**, by
`DispatchReserve.reserved_passes`. -/
theorem reserved_free {K : String → Prop} (out : ∀ f, Written f → ¬ K f) :
    Free (fun sc => charge K 1 (LeadingCount.lead sc)) ∧
    Free (fun _ => charge K 3 (sliced hoistWeights.call)) := by
  refine ⟨fun sc f w => ?_, fun sc f w => ?_⟩
  · exact Nat.le_zero.mp ((reserved_passes out sc).2.written f [] w)
  · by_cases literal : f = bytesLitName
    · subst literal; exact (if_neg (out _ w)).trans (by decide)
    · exact (reserved_passes out sc).1.free f w literal

private theorem held_out (f : String) (w : Written f) : f ≠ callValueName :=
  fun eq => callable_written f w (.inl eq)

/-- **`leading` and `payment` do not rise from a compound assignment to a request.** -/
theorem opAssign_reserved [FreshNames] (count : Keeps leading R) (pay : Keeps payment R) :
    OpAssignSites C R (fun i sc s => value leading i sc ≤ value leading (.stmt s) sc) ∧
    OpAssignSites C R (fun i sc s => value payment i sc ≤ value payment (.stmt s) sc) :=
  ⟨opAssign (reserved_free held_out).1 count, opAssign (reserved_free held_out).2 pay⟩

/-- **`leading` does not rise from an unchecked push update to a request**, at every operator, **and
`payment` does not** at every operator but `**`. -/
theorem push_reserved [FreshNames] :
    PushSites C (fun _ => True) (fun i sc s => value leading i sc ≤ value leading (.stmt s) sc) ∧
    PushSites C (· ≠ .pow) (fun i sc s => value payment i sc ≤ value payment (.stmt s) sc) :=
  have count := push (C := C) (p := .leading) (reserved_free held_out).1
    (h := fun sc f => if f = callValueName then max (LeadingCount.lead sc f) 1 else 0)
  have pay := push (C := C) (p := .payment) (reserved_free held_out).2
    (h := fun _ f => if f = callValueName then max (sliced hoistWeights.call f) 3 else 0)
  ⟨⟨fun op b r sc _ => count.compound op b r sc nofun, count.step⟩,
    ⟨fun op b r sc other => pay.compound op b r sc fun _ => other, pay.step⟩⟩

/-! ## Before a last component -/

/-- The two reserved components before a last one. -/
noncomputable abbrev rank (q : Call → ElabScope → Nat) : Call → ElabScope → (Nat × Nat) × Nat :=
  pair (pair (value leading) (value payment)) q

/-- What is left to a last component `q`: a drop where both reserved components are equal. -/
def Ties (q : Call → ElabScope → Nat) (i : Call) (sc : ElabScope) (s : RawStmt) : Prop :=
  value leading i sc = value leading (.stmt s) sc → value payment i sc = value payment (.stmt s) sc →
    q i sc < q (.stmt s) sc

variable {q : Call → ElabScope → Nat}

private theorem falls (count : value leading i sc ≤ value leading (.stmt s) sc)
    (pay : value payment i sc ≤ value payment (.stmt s) sc) (last : Ties q i sc s) :
    WellFoundedRelation.rel (rank q i sc) (rank q (.stmt s) sc) := by
  refine rel_iff.mpr ?_
  rcases Nat.lt_or_eq_of_le count with less | same
  · exact .inl (rel_iff.mpr (.inl less))
  rcases Nat.lt_or_eq_of_le pay with less | same'
  · exact .inl (rel_iff.mpr (.inr ⟨same, less⟩))
  · exact .inr ⟨Prod.ext same same', last same same'⟩

/-- **The inputs of `StatementOpAssignGeneralOrder.opAssignOther`**, from a drop of `q` at the ties. -/
theorem siteComparisons [FreshNames] (count : Keeps leading R) (pay : Keeps payment R)
    (last : OpAssignSites C R (Ties q)) : SiteComparisons C R (rank q) :=
  have ⟨a, b⟩ := opAssign_reserved (C := C) count pay
  { left := fun _ _ _ _ _ _ _ other prep _ req => falls (a.left _ _ _ _ _ _ _ other prep _ req)
      (b.left _ _ _ _ _ _ _ other prep _ req) (last.left _ _ _ _ _ _ _ other prep _ req)
    right := fun _ _ _ _ _ _ _ other prep _ req => falls (a.right _ _ _ _ _ _ _ other prep _ req)
      (b.right _ _ _ _ _ _ _ other prep _ req) (last.right _ _ _ _ _ _ _ other prep _ req)
    rewritten := fun _ _ _ _ _ _ _ other rw prep _ _ _ _ x y run call =>
      falls (a.rewritten _ _ _ _ _ _ _ other rw prep _ _ _ _ x y run call)
        (b.rewritten _ _ _ _ _ _ _ other rw prep _ _ _ _ x y run call)
        (last.rewritten _ _ _ _ _ _ _ other rw prep _ _ _ _ x y run call) }

/-- **The inputs `low` of `StatementUncheckedPushGeneralOrder`** at every operator but `**`, from a drop
of `q` at the ties. -/
theorem push_low [FreshNames] (last : PushSites C (· ≠ .pow) (Ties q)) :
    PushSites C (· ≠ .pow) fun i sc s => WellFoundedRelation.rel (rank q i sc) (rank q (.stmt s) sc) :=
  have ⟨a, b⟩ := push_reserved (C := C)
  ⟨fun _ _ _ _ other wraps _ _ _ prep _ w => falls (a.compound _ _ _ _ trivial wraps _ _ _ prep _ w)
      (b.compound _ _ _ _ other wraps _ _ _ prep _ w) (last.compound _ _ _ _ other wraps _ _ _ prep _ w),
    fun _ _ _ wraps _ _ prep _ w => falls (a.step _ _ _ wraps _ _ prep _ w)
      (b.step _ _ _ wraps _ _ prep _ w) (last.step _ _ _ wraps _ _ prep _ w)⟩

/-! ## The residual: `b.push() **= r` -/

/-- **The push of `0 ** r` costs the payment at most `n`** exactly where the receiver does and the
exponent costs less than `n`. -/
theorem power_iff {b r : RawExpr} :
    value (at_ c h .payment) (.stmt (.call (.field b "push") [.binop .pow (.num 0) r])) sc ≤ n ↔
      value (at_ c h .payment) (.hoist b) sc ≤ n ∧ value (at_ c h .payment) (.hoist r) sc < n := by
  rw [push_iff]
  refine and_congr_right' ?_
  simp only [value, scheme, withCalls, hoistWeights, exprPotential]; omega

/-- **At `**` the rank drops where the prepared exponent costs less than the statement**, from a drop of
`q` at the ties. -/
theorem power_low [FreshNames] {b r b' r' : RawExpr} {t : RawStmt}
    (prep : Passed C sc Γ (.pushOpAssign .pow b r) (.pushOpAssign .pow b' r'))
    (written : Pushes .pow b' r' t)
    (less : value payment (.hoist r') sc < value payment (.stmt (.pushOpAssign .pow b r)) sc)
    (last : Ties q (.stmt t) sc (.pushOpAssign .pow b r)) :
    WellFoundedRelation.rel (rank q (.stmt t) sc) (rank q (.stmt (.pushOpAssign .pow b r)) sc) :=
  have ⟨count, pay⟩ := reserved_free held_out
  falls (pushes_le count written (passed_le count prep (.head _)) (passed_le count prep (.tail _ (.head _)))
    nofun) (pushes_le pay written (passed_le pay prep (.head _)) (Nat.le_of_lt less) fun _ _ => less) last

/-- **The payment rises by one from `x.push() **= m` to the push `x.push(0 ** m)`** that `Pushes` admits,
where the count is equal. The run below shows that production requests such a push. -/
theorem power_rises [FreshNames] (C : Contract) (sc : ElabScope) (Γ : ECtx) (x : String) (m : Nat) :
    let s : RawStmt := .pushOpAssign .pow (.name x) (.num m)
    let t : RawStmt := .call (.field (.name x) "push") [.binop .pow (.num 0) (.num m)]
    Passed C sc Γ s s ∧ Pushes .pow (.name x) (.num m) t ∧
      value leading (.stmt t) sc = value leading (.stmt s) sc ∧
      value payment (.stmt t) sc = 1 ∧ value payment (.stmt s) sc = 0 := by
  have passed : Passed C sc Γ (.pushOpAssign .pow (.name x) (.num m))
      (.pushOpAssign .pow (.name x) (.num m)) := by
    refine ⟨.pushOpAssign .pow (.name x) (.num m), .pushOpAssign .pow (.name x) (.num m), ?_, ?_, ?_⟩
    · simp only [RawStmt.mapExprsM, (orderNamed_leaves sc.funs).1,
        (orderNamed_leaves sc.funs).2.1]; rfl
    · simp only [RawStmt.mapExprsM, (fnPure_other C Γ).1, (fnPure_other C Γ).2.1]; rfl
    · simp only [bytesStmt, RawStmt.mapExprsM, (bytesPure_other C Γ).1, (bytesPure_other C Γ).2.1]; rfl
  have written : Pushes .pow (.name x) (.num m)
      (.call (.field (.name x) "push") [.binop .pow (.num 0) (.num m)]) := .push (.other (by decide))
  have own (S : ElabScope → Scheme) (light : Light (S sc)) :
      value S (.stmt (.pushOpAssign .pow (.name x) (.num m))) sc = 0 :=
    Nat.le_zero.mp <| flat rfl rfl rfl fun e he => by
      simp only [RawStmt.exprs, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> exact Nat.le_of_eq light.atom
  have free := reserved_free held_out
  refine ⟨passed, written, (Nat.le_zero.mp ?_).trans (own _ (scheme_light ..)).symm,
    Nat.le_antisymm (Iff.mpr power_iff ⟨Nat.zero_le _, Nat.one_pos⟩)
      (Nat.lt_of_not_le fun low => Nat.not_lt_zero _ (power_iff.mp low).2), own _ (scheme_light ..)⟩
  exact pushes_le free.1 written (Nat.le_refl 0) (Nat.le_refl 0) nofun

/-- **So the inputs of `pushOpAssignUnchecked` fail at `**`** for `rank q`, at any `q` in `Nat`. -/
theorem power_fails [FreshNames] (C : Contract) (q : Call → ElabScope → Nat) :
    ¬ PushSites C (· = .pow) fun i sc s =>
      WellFoundedRelation.rel (rank q i sc) (rank q (.stmt s) sc) := fun sites => by
  let sc : ElabScope := { funs := [], unchecked := true }
  obtain ⟨passed, written, count, one, zero⟩ := power_rises C sc [] "x" 1
  rcases rel_iff.mp (sites.compound _ _ _ sc rfl rfl _ _ _ passed _ written) with low | ⟨same, _⟩
  · rcases rel_iff.mp low with low | ⟨_, low⟩
    · exact Nat.ne_of_lt low count
    · rw [one, zero] at low; cases low
  · exact absurd (one.symm.trans ((congrArg Prod.snd same).trans zero)) Nat.one_ne_zero

-- Production makes that request: in an `unchecked` scope, at a storage array of `uint`, the arm of
-- `xs.push() **= 3` hands `xs.push(0 ** 3)` to the knot.
#guard
  let C : Contract := { vars := [("xs", .ref (.array (.prim .uint)))] }
  let asks : ElabRec C := { elabRec C () with elabStmtsP := fun ss => throw (reprStr ss) }
  let sent : List RawStmt := [.call (.field (.name "xs") "push") [.binop .pow (.num 0) (.num 3)]]
  match (elabStmtPWith C asks (.pushOpAssign .pow (.name "xs") (.num 3))).runFrom'
      { funs := [], unchecked := true } ([], 0) with
  | .error e => e == reprStr sent
  | .ok _ => false

/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementUpdateReserve.siteComparisons' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms siteComparisons
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementUpdateReserve.push_low' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms push_low
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementUpdateReserve.power_low' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms power_low
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementUpdateReserve.power_fails' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms power_fails
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementUpdateReserve.opAssign_drops' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms opAssign_drops
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementUpdateReserve.power_drops' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms power_drops
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementUpdateReserve.captured_drops' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms captured_drops

end Solidity.ElabKnotLaws.RankClosed.StatementUpdateReserve

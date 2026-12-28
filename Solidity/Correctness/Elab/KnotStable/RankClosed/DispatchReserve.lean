import Solidity.FreshNames
import Solidity.Correctness.Elab.KnotStable.RankClosed.LoopPaymentCharges
import Solidity.Correctness.Elab.KnotStable.RankClosed.FreshCallValuePayment
import Solidity.Correctness.Elab.KnotStable.RankClosed.DeclaredCallValueCodings
import Solidity.Correctness.Elab.KnotStable.RankClosed.OutsideOrdinary
import Solidity.Correctness.Elab.KnotStable.RankClosed.TryPushCodings
import Solidity.Correctness.Elab.KnotStable.RankClosed.LoopPreparationPeak

/-!
# Two rank components that charge the heads a function-value dispatch writes

A dispatch replaces a call of `#callValue`, or of a name of function type, by calls whose heads are
functions in scope or fresh names. Those names may be any strings, so the loop payment
`SlicePayment.paymentAt` and the leading count `TryPushCodings.asked` can charge them, while the call
that is replaced pays only for its arguments. `value` is a component that also charges the head of a
`.callRet` and of a call statement; with free heads it is the component in use (`value_payment`,
`value_count`). `Pays` says that the head of the parent covers what the dispatch writes. The parents,
read off `callValueWith`, `elabCallRetWith`, `hoist`, `elabMemCallWith` and `fnTupleDispatchWith`:

| parent | what is written | bound |
|---|---|---|
| `.callRet` of `#callValue`, any scope | the call of a named callee; the captured call `se(…)`; a member call; a memory chain | `callValue_noRise`, `callValue_stays` |
| the same, `#callValue` undeclared and the fresh name `se` equal to it | the captured call | `captured_stays` |
| `.callRet` of a name of function type | a chain of candidates or of selectors; a memory chain | `dispatch_noRise` |
| `.hoist` of `#callValue(g, …)`, `g` declared | the hoist of `g(…)` | `declared_hoist` |
| `.hoist` of either call, memory result | a memory chain | `memoryChain_le` |
| `.hoist` of either call, scalar result | its `.callRet` | `hoist_callRet_iff` |
| a call statement | its rewriting to `#callValue`; its hoist; its `.callRet` | `rewrite_eq`, `statement_hoist`, `statement_callRet` |
| `m = f(…)` or `T memory m = f(…)` | captures; a memory chain | `capture_le`, `memoryChain_le` with `statement_call` |
| an assignment to a tuple | a chain of tuple assignments | `tupleChain_le` with `statement_call` |

By `candidate_value` a candidate call with a result costs the charge of its head and its arguments.
With free heads the captured call `se(…)`, which has the arguments of its parent, thus rises by the
charge of `se` where the callee costs no more than they do; a candidate on captured names rises where
its charge exceeds the arguments of the parent. Without a result the head is that of a call statement,
which is free there.

No bound asks how fresh names are spelled. The premises differ:

* `callValue_noRise`, `callValue_stays` and `dispatch_noRise` need `Pays`. No charge that meets it is
  given here.
* Three steps need an inequality that `Pays` does not give in general: `declared_hoist`, that `g`
  costs no more than `#callValue` in an expression; `captured_stays` and `statement_hoist`, that the
  call costs no more in an expression than its head. `hoist_callRet_iff` holds exactly
  under the opposite inequality.
* `memoryChain_le` and `tupleChain_le` need a bound on the calls and operands that the chain writes.

et3r-rank-closed-builtin-routes, et3r-rank-closed-stmt and et3r-rank-open-discharge are to use these
components in place of the unreserved ones.
**`Solidity.Goals.elabKernelTotal` is not proved here** and stays open.
-/
namespace Solidity.ElabKnotLaws.RankClosed.DispatchReserve
open Semantics ElabV2 ElabV3 ElabAgree ElabAgree.CallDispatchConditional CallArm
open LoopCodings (most peak peaks most_le peaks_le peak_le calls callsList)
open ElabLoopMeasure (stmtCount listCount)
open StatementLexLift (pair Stays stays_nat_iff)
open RankPotential.LexLift (CallValueNoRise)
open OutputCodings (callWeights count codingCost codings)
open LoopPayment (hoistWeights)
open SlicePayment (withCalls cost paymentAt sliced)

/-! ## The component -/

/-- What a component charges: `w` for expressions, `head f` for a call of `f` at a `.callRet` and at
a call statement, `unit` for a source loop. -/
structure Scheme where
  w : ExprWeights
  head : String → Nat
  unit : Nat

/-- The charge of a call as a parent of its own: its head and its costliest argument. -/
def Scheme.root (R : Scheme) : RawExpr → Nat
  | .call f as => R.head f + exprPotentials R.w as
  | _ => 0

/-- **The call that a call statement makes**, as the `Stmt` arm reads it: a callee that is not a
name becomes `#callValue`, except a built-in member and the receivers' own three members. -/
def roots : RawStmt → List RawExpr
  | .call (.name f) as => [.call f as]
  | .call (.field (.name n) m) as =>
    if builtinMember n m then [.call (n ++ "." ++ m) as]
    else if ["push", "pop", "transfer"].contains m then []
    else [.call callValueName (.field (.name n) m :: as)]
  | .call (.field e m) as =>
    if ["push", "pop", "transfer"].contains m then [] else [.call callValueName (.field e m :: as)]
  | .call e as => [.call callValueName (e :: as)]
  | _ => []

/-- The largest charge in a statement: of an expression, or of a call that a statement makes. -/
def Scheme.weight (R : Scheme) (s : RawStmt) : Nat :=
  max (peak (exprPotential R.w) s) (most R.root (s.flatMapDeep roots))

/-- **The component of a scheme**, which may read the scope. -/
def value (R : ElabScope → Scheme) : Call → ElabScope → Nat
  | .hoist e, sc => exprPotential (R sc).w e
  | .callRet f as .., sc => (R sc).head f + exprPotentials (R sc).w as
  | .stmt s, sc => (R sc).weight s + (R sc).unit * stmtCount s

/-- The two components of the rank that are repaired: the payment and the leading count. -/
inductive Part | payment | leading

/-- The scheme of a component with charges `c` of calls and `h` of heads. -/
def scheme (c h : String → Nat) : Part → Scheme
  | .payment => ⟨withCalls c, h, 1⟩
  | .leading => ⟨callWeights c, h, 0⟩

/-- Atoms and the operators that a dispatch writes are free. -/
structure Light (R : Scheme) : Prop where
  atom : R.w.atom = 0
  binary : ∀ op, op ≠ .pow → R.w.binary op = 0

theorem scheme_light (c h : String → Nat) (p : Part) : Light (scheme c h p) := by
  cases p <;> exact ⟨rfl, fun op _ => by cases op <;> first | rfl | contradiction⟩

variable {R : Scheme} {S : ElabScope → Scheme} {n : Nat}

private theorem most_append {g : RawExpr → Nat} {xs ys : List RawExpr} :
    most g (xs ++ ys) ≤ n ↔ most g xs ≤ n ∧ most g ys ≤ n := by
  simp only [most_le, List.forall_mem_append]

private theorem args_most (w : ExprWeights) (es : List RawExpr) :
    exprPotentials w es = most (exprPotential w) es := by
  induction es <;> simp_all [exprPotentials, most]

/-- **`weight` read off one statement**: its expressions, its own call and its blocks. -/
theorem weight_le {s : RawStmt} : R.weight s ≤ n ↔ (∀ e ∈ s.exprs, exprPotential R.w e ≤ n) ∧
    most R.root (roots s) ≤ n ∧ ∀ b ∈ s.blocks, ∀ t ∈ b, R.weight t ≤ n := by
  rw [Scheme.weight, Nat.max_le, peak_le, RawStmt.flatMapDeep_eq, most_append]
  simp only [Scheme.weight, Nat.max_le, peaks_le, most_le, List.mem_flatMap]
  constructor
  · rintro ⟨⟨own, blocks⟩, root, deep⟩
    exact ⟨own, root, fun b hb t ht => ⟨blocks b hb t ht, fun e he => deep e ⟨b, hb, t, ht, he⟩⟩⟩
  · rintro ⟨own, root, all⟩
    exact ⟨⟨own, fun b hb t ht => (all b hb t ht).1⟩, root,
      fun e ⟨b, hb, t, ht, he⟩ => (all b hb t ht).2 e he⟩

/-- A statement without a loop, a call statement of its own or a block costs its expressions. -/
private theorem flat_le {s : RawStmt} (count : stmtCount s = 0) (none : roots s = [])
    (blocks : s.blocks = []) (sc : ElabScope) (all : ∀ e ∈ s.exprs, exprPotential (S sc).w e ≤ n) :
    value S (.stmt s) sc ≤ n := by
  rw [value, count, Nat.mul_zero, Nat.add_zero, weight_le, none, blocks]
  exact ⟨all, Nat.zero_le _, nofun⟩

/-! ## Heads that cost nothing: the components in use -/

private theorem root_free (free : ∀ f, R.head f = 0) (s : RawStmt) :
    most R.root (roots s) ≤ most (exprPotential R.w) s.exprs := by
  have call (f : String) (as : List RawExpr) :
      R.root (.call f as) = most (exprPotential R.w) as := by
    simp only [Scheme.root, free, Nat.zero_add, args_most]
  unfold roots
  repeat' split
  all_goals simp only [most, call, RawStmt.exprs]; omega

private theorem weight_free (free : ∀ f, R.head f = 0) (s : RawStmt) :
    R.weight s = peak (exprPotential R.w) s := by
  refine Nat.le_antisymm ?_ (Nat.le_max_left _ _)
  generalize hn : CalleeKernel.stmtWeight s = k
  induction k using Nat.strongRecOn generalizing s with
  | ind k ih =>
    obtain ⟨own, blocks⟩ := peak_le.mp (Nat.le_refl (peak (exprPotential R.w) s))
    refine weight_le.mpr ⟨own, Nat.le_trans (root_free free s) (most_le.mpr own),
      fun b hb t ht => Nat.le_trans (ih _ ?_ t rfl) (peaks_le.mp (blocks b hb) t ht)⟩
    have := (mem_le ht).2.2
    have := (block_le hb).2.2
    omega

/-- **With free heads this is the payment `paymentAt c`.** -/
theorem value_payment (c : String → Nat) :
    value (fun _ => scheme c (fun _ => 0) .payment) = paymentAt c := by
  funext i sc
  cases i with
  | hoist e => rfl
  | callRet f as => exact Nat.zero_add _
  | stmt s =>
    change Scheme.weight (scheme c (fun _ => 0) .payment) s + 1 * stmtCount s = _
    rw [weight_free fun _ => rfl, Nat.one_mul]; rfl

/-- **With free heads this is the leading count `asked`** of `TryPushCodings`, at the charge `c`. -/
theorem value_count (c : ElabScope → String → Nat) (i : Call) (sc : ElabScope) :
    value (fun sc => scheme (c sc) (fun _ => 0) .leading) i sc =
      TryPushCodings.asked (count (c sc)) i := by
  cases i with
  | hoist e => rfl
  | callRet f as => exact (Nat.zero_add _).trans (args_most _ _)
  | stmt s =>
    change Scheme.weight (scheme (c sc) (fun _ => 0) .leading) s + 0 * stmtCount s = _
    rw [weight_free fun _ => rfl, Nat.zero_mul]; rfl

/-! ## Steps between a statement, its call and its blocks -/

/-- **To a statement of a block**, at any scheme. -/
theorem nested_le {s t : RawStmt} {b : List RawStmt} (hb : b ∈ s.blocks) (ht : t ∈ b)
    {sc sc' : ElabScope} (same : S sc' = S sc) : value S (.stmt t) sc' ≤ value S (.stmt s) sc := by
  rw [value, value, same]
  exact Nat.add_le_add ((weight_le.mp (Nat.le_refl _)).2.2 b hb t ht)
    (Nat.mul_le_mul_left _ (Nat.le_trans (mem_le ht).1 (block_le hb).1))

variable {sc : ElabScope} {s : RawStmt} {f : String} {as : List RawExpr}
  {res : Option (Var × PrimTy)} {w : Nat} {t c₀ rn sf : Bool}

/-- A call statement costs its call: head and arguments. -/
theorem call_statement : value S (.stmt (.call (.name f) as)) sc =
    max (S sc).w.atom ((S sc).head f + exprPotentials (S sc).w as) := by
  rw [value, show stmtCount (.call (.name f) as) = 0 from rfl, Nat.mul_zero, Nat.add_zero,
    Scheme.weight, RawStmt.flatMapDeep_eq]
  simp only [peak, RawStmt.exprs, roots, RawStmt.blocks, List.flatMap_nil, List.append_nil, most,
    Scheme.root, args_most, exprPotential]
  omega

/-- **From a call statement to its call**, at any scheme. -/
theorem statement_callRet : value S (.callRet f as res w t c₀ rn sf) sc ≤
    value S (.stmt (.call (.name f) as)) sc := by
  rw [call_statement]; exact Nat.le_max_right _ _

/-- A statement costs each call in it: the `n` of `memoryChain_le` and `tupleChain_le` there. -/
theorem statement_call (h : .call f as ∈ s.exprs) :
    (S sc).w.call f + exprPotentials (S sc).w as ≤ value S (.stmt s) sc :=
  Nat.le_trans ((weight_le.mp (Nat.le_refl ((S sc).weight s))).1 _ h) (Nat.le_add_right _ _)

/-- From a call statement to the hoist of its call: the head must cost what the call does. -/
theorem statement_hoist (enter : (S sc).w.call f ≤ (S sc).head f) :
    value S (.hoist (.call f as)) sc ≤ value S (.stmt (.call (.name f) as)) sc := by
  rw [call_statement]
  exact Nat.le_trans (Nat.add_le_add_right enter _) (Nat.le_max_right _ _)

/-- **From the hoist of a call to its call**: exactly when the head costs no more than the call. -/
theorem hoist_callRet_iff : value S (.callRet f as res w t c₀ rn sf) sc ≤
    value S (.hoist (.call f as)) sc ↔ (S sc).head f ≤ (S sc).w.call f := by
  simp only [value, exprPotential]; omega

/-- **The rewriting of a callee that is not a name to `#callValue` changes nothing.** -/
theorem rewrite_eq (L : Light (S sc)) {e : RawExpr} (name : ∀ x, e ≠ .name x)
    (kept : ∀ b m, e = .field b m → ["push", "pop", "transfer"].contains m = false)
    (member : ∀ n m, e = .field (.name n) m → builtinMember n m = false) :
    value S (.stmt (.call (.name callValueName) (e :: as))) sc = value S (.stmt (.call e as)) sc := by
  have shape : roots (.call e as) = [.call callValueName (e :: as)] := by unfold roots; split <;> simp_all
  rw [call_statement, L.atom, value, show stmtCount (.call e as) = 0 from rfl, Nat.mul_zero,
    Nat.add_zero, Scheme.weight, RawStmt.flatMapDeep_eq, shape]
  simp only [peak, RawStmt.exprs, RawStmt.blocks, List.flatMap_nil, List.append_nil, most,
    Scheme.root, args_most]
  omega

/-! ## What a dispatch writes, below one bound -/

/-- Without a source loop, and charged at most `n`. -/
def Fits (R : Scheme) (n : Nat) (s : RawStmt) : Prop := stmtCount s = 0 ∧ R.weight s ≤ n

theorem Fits.value (h : Fits (S sc) n s) : value S (.stmt s) sc ≤ n := by
  rw [DispatchReserve.value, h.1]; exact h.2

/-- The statements in the blocks at hand. -/
local macro "nested" : tactic => `(tactic| simp only [List.foldr_cons, RawStmt.blocks,
  List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true])

/-- The heads that a dispatch writes itself: a fresh name, a function in scope, the literal of a
panic and the cast of a receiver. -/
def Head (sc : ElabScope) [FreshNames] (g : String) : Prop :=
  (∃ k, g = seName k) ∨ sc.funs.any (·.1 == g) = true ∨ g = bytesLitName ∨ g = "address"

/-- **The parent `f` pays**: its head costs what each call and head that its dispatch writes does. -/
structure Pays [FreshNames] (R : Scheme) (sc : ElabScope) (f : String) : Prop where
  light : Light R
  call : ∀ g, Head sc g → R.w.call g ≤ R.head f
  head : ∀ g, R.head g ≤ R.head f

section Sites
variable (L : Light (S sc)) {args : List RawExpr}
include L

private theorem operand_le {e : RawExpr} (h : Operand args e) :
    exprPotential (S sc).w e ≤ exprPotentials (S sc).w args := by
  rcases h with h | ⟨z, rfl⟩
  · exact argument_le _ h
  · rw [exprPotential, L.atom]; exact Nat.zero_le _

private theorem names_free (h : DispatchNames as) : exprPotentials (S sc).w as = 0 :=
  Nat.le_zero.mp <| potentials_le _ _ _ fun e he => by
    obtain ⟨_, rfl⟩ := h e he; exact Nat.le_of_eq L.atom

/-- A capture costs its operand. -/
theorem capture_le {s : RawStmt} (h : Capture (Operand args) s) :
    value S (.stmt s) sc ≤ exprPotentials (S sc).w args := by
  obtain ⟨e, T, y, he, rfl | rfl | rfl⟩ := h <;>
    exact flat_le rfl rfl rfl sc fun x hx => by
      cases List.mem_singleton.mp hx; exact operand_le L he

/-- **A candidate call**: with a result it costs what the call does in an expression; without one
its head is paid as a head. -/
theorem candidate_value [FreshNames] (g : String) : value S (.stmt (candidateCall res as g)) sc =
    (if res.isSome then (S sc).w.call g else (S sc).head g) + exprPotentials (S sc).w as := by
  rcases res with _ | ⟨x, p⟩
  · refine (call_statement ..).trans ?_
    simp [L.atom]
  · refine Nat.le_antisymm (flat_le rfl rfl rfl sc ?_) ?_
    · simp [candidateCall, RawStmt.exprs, exprPotential, L.atom]
    · refine Nat.le_trans ?_ (Nat.le_add_right _ _)
      have := (weight_le.mp (Nat.le_refl ((S sc).weight (candidateCall (some (x, p)) as g)))).1
      exact this (.call g as) (.tail _ (.head _))

/-- **A chain of tests** costs no more than its tag, the statements it guards and its end. -/
theorem chain_le {tag : RawExpr} {fail : RawStmt} {body : String → RawStmt}
    (htag : exprPotential (S sc).w tag ≤ n) (cands : List (String × Nat))
    (hbody : ∀ c ∈ cands, Fits (S sc) n (body c.1)) (hfail : Fits (S sc) n fail) :
    value S (.stmt (cands.foldr (fun (g, t) rest =>
      .ite (.binop .eqB tag (.num t)) [body g] [rest]) fail)) sc ≤ n := by
  refine Fits.value ?_
  induction cands with
  | nil => exact hfail
  | cons c cs ih =>
    obtain ⟨count, low⟩ := ih fun c hc => hbody c (.tail _ hc)
    obtain ⟨count', low'⟩ := hbody c (.head _)
    refine ⟨by simp only [List.foldr_cons, stmtCount, listCount, count, count'],
      weight_le.mpr ⟨?_, Nat.zero_le _, ?_⟩⟩
    · intro e he
      cases List.mem_singleton.mp he
      simp only [exprPotential, L.binary .eqB nofun, L.atom]; omega
    · nested; exact ⟨low', low⟩

/-- The end of a chain. -/
theorem fail_le {fail : RawStmt} (lit : (S sc).w.call bytesLitName ≤ n)
    (h : fail = .revert ∨ fail = panicRevert) : Fits (S sc) n fail := by
  rcases h with rfl | rfl
  · exact ⟨rfl, weight_le.mpr ⟨nofun, Nat.zero_le _, nofun⟩⟩
  · refine ⟨rfl, weight_le.mpr ⟨fun e he => ?_, Nat.zero_le _, nofun⟩⟩
    cases List.mem_singleton.mp he
    have := bytesLit_potential_le (S sc).w ((encodePanic 0x51).map UInt8.toNat)
    have := L.atom
    omega

/-- **The chain of a memory dispatch**, also when the hoist of the call writes it. -/
theorem memoryChain_le [FreshNames] {tag : RawExpr} {dst : String} {fail : RawStmt}
    {cands : List (String × Nat)} (htag : exprPotential (S sc).w tag ≤ n) (names : DispatchNames as)
    (call : ∀ g, Head sc g → (S sc).w.call g ≤ n)
    (scope : ∀ c ∈ cands, sc.funs.any (·.1 == c.1) = true)
    (h : fail = .revert ∨ fail = panicRevert) :
    value S (.stmt (CallArm.memoryChain tag dst as fail cands)) sc ≤ n :=
  chain_le L (body := fun g => .assign (.name dst) (.call g as)) htag cands
    (fun c hc => ⟨rfl, weight_le.mpr ⟨by
      have := call c.1 (.inr (.inl (scope c hc)))
      simpa [RawStmt.exprs, exprPotential, L.atom, names_free L names] using this,
      Nat.zero_le _, nofun⟩⟩)
    (fail_le L (call _ (.inr (.inr (.inl rfl)))) h)

/-- **The chain of a tuple dispatch**, which writes a candidate into the targets `ts`. -/
theorem tupleChain_le [FreshNames] {tag : RawExpr} {ts : List (Option RawExpr)} {fail : RawStmt}
    {cands : List (String × Nat)} (htag : exprPotential (S sc).w tag ≤ n) (names : DispatchNames as)
    (targets : ∀ e ∈ ts.filterMap id, exprPotential (S sc).w e ≤ n)
    (call : ∀ g, Head sc g → (S sc).w.call g ≤ n)
    (scope : ∀ c ∈ cands, sc.funs.any (·.1 == c.1) = true)
    (h : fail = .revert ∨ fail = panicRevert) :
    value S (.stmt (cands.foldr (fun (g, t) rest => .ite (.binop .eqB tag (.num t))
      [.tupleAssign ts (.call g as)] [rest]) fail)) sc ≤ n :=
  chain_le L (body := fun g => .tupleAssign ts (.call g as)) htag cands
    (fun c hc => ⟨rfl, weight_le.mpr ⟨fun e he => by
      rcases List.mem_append.mp he with he | he
      · exact targets e he
      · cases List.mem_singleton.mp he
        have := call c.1 (.inr (.inl (scope c hc)))
        simpa only [exprPotential, names_free L names] using this, Nat.zero_le _, nofun⟩⟩)
    (fail_le L (call _ (.inr (.inr (.inl rfl)))) h)

/-- An external call costs its receiver and its arguments. -/
theorem external_le {r : RawExpr} {g : String} {s : RawStmt} (h : GeneratedExtCall r g as s)
    (hr : exprPotential (S sc).w r ≤ n) (ha : exprPotentials (S sc).w as ≤ n) : Fits (S sc) n s := by
  have own : ∀ e ∈ r :: as, exprPotential (S sc).w e ≤ n := List.forall_mem_cons.mpr
    ⟨hr, fun e he => Nat.le_trans (argument_le _ he) ha⟩
  have stop : (S sc).weight .revert ≤ n := weight_le.mpr ⟨nofun, Nat.zero_le _, nofun⟩
  cases h <;> refine ⟨rfl, weight_le.mpr ⟨own, Nat.zero_le _, ?_⟩⟩ <;> nested <;>
    simp only [stop, and_true]
  refine weight_le.mpr ⟨?_, Nat.zero_le _, nofun⟩
  simp [RawStmt.exprs, exprPotential, L.atom]

theorem selectorChain_le {r sl : String} {k : Nat} {s : RawStmt} (h : SelectorChain r sl as k s)
    (ha : exprPotentials (S sc).w as ≤ n) : Fits (S sc) n s := by
  have name (z : String) : exprPotential (S sc).w (.name z) ≤ n := by
    simp only [exprPotential, L.atom, Nat.zero_le]
  induction h with
  | other e => exact external_le L e (name r) (Nat.max_le.mpr ⟨name sl, ha⟩)
  | test g sel _ e ih =>
    obtain ⟨count, low⟩ := external_le L e (name r) ha
    refine ⟨by simp only [stmtCount, listCount, count, ih.1], weight_le.mpr ⟨?_, Nat.zero_le _, ?_⟩⟩
    · simp [RawStmt.exprs, exprPotential, L.binary .eqB nofun, L.atom]
    · nested; exact ⟨low, ih.2⟩

end Sites

variable [FreshNames] {C : Contract} {h : RawExpr} {rest args : List RawExpr}

/-- **Every site of `CallValueBounds` stays below a parent that pays**, `m` being its value. -/
theorem callValue_noRise (P : Pays (S sc) sc callValueName) {m : Nat}
    (parent : (S sc).head callValueName + exprPotentials (S sc).w (h :: rest) ≤ m) :
    CallValueNoRise C (value S) sc h rest res w rn m := by
  have L := P.light
  have tail : exprPotentials (S sc).w rest ≤ exprPotentials (S sc).w (h :: rest) :=
    Nat.le_max_right _ _
  have first : exprPotential (S sc).w h ≤ exprPotentials (S sc).w (h :: rest) :=
    Nat.le_max_left _ _
  have call (g) (hg : Head sc g) := P.call g hg
  have low {a : Nat} (h : a ≤ m) : WellFoundedRelation.rel a (m + 1) := Nat.lt_succ_of_le h
  constructor
  case named => intro g _; have := P.head g; exact low (by simp only [value]; omega)
  case callee =>
    intro ty y
    have := capture_le (S := S) L (args := h :: rest) ⟨h, .named ty, y, .inl (.head _), .inl rfl⟩
    exact low (by omega)
  case captured =>
    intro k
    have := P.head (seName k)
    have := call _ (.inl ⟨k, rfl⟩)
    refine low ?_
    rw [candidate_value L]
    split <;> omega
  case member =>
    rintro r r' g s rfl hr hs
    have own : exprPotential (S sc).w r' ≤ exprPotential (S sc).w (.field r g) := by
      rcases hr with rfl | rfl <;> simp only [exprPotential, L.atom] <;> omega
    exact low (external_le (n := m) L hs (by omega) (by omega)).value
  case capture => intro _ s hs; have := capture_le (S := S) L hs; exact low (by omega)
  case destination => exact fun _ T y => low (flat_le rfl rfl rfl sc nofun)
  case memoryChain =>
    intro _ tag dst as cands fail ht names _ _ scope hf
    have := operand_le (S := S) L ht
    exact low (memoryChain_le L (by omega) names
      (fun g hg => Nat.le_trans (call g hg) (by omega)) scope hf)

/-- **At the call itself.** -/
theorem callValue_stays (P : Pays (S sc) sc callValueName) : CallValueNoRise C (value S) sc h rest
    res w rn (value S (.callRet callValueName (h :: rest) res w false false rn sf) sc) :=
  callValue_noRise P (Nat.le_refl _)

/-- **The captured call of an undeclared `#callValue`**, where the fresh name spells `#callValue`. -/
theorem captured_stays (L : ∀ sc, Light (S sc))
    (enter : ∀ sc, (S sc).w.call callValueName ≤ (S sc).head callValueName) :
    FreshCallValuePayment.CaptureStays C (value S) := by
  intro sc e as res w rn sf _ _ _
  refine stays_nat_iff.mpr ?_
  have := enter sc
  rw [candidate_value (L sc)]
  simp only [value, exprPotentials]
  split <;> omega

omit [FreshNames] in
/-- **The hoist of `#callValue(g, …)` at a declared `g`** becomes the hoist of `g(…)`. -/
theorem declared_hoist {g : String} (low : (S sc).w.call g ≤ (S sc).w.call callValueName) :
    value S (.hoist (.call g rest)) sc ≤
      value S (.hoist (.call callValueName (.name g :: rest))) sc := by
  simp only [value, exprPotential, exprPotentials]; omega

/-- **Every site of a dispatch through a name `f` of function type** stays below a parent that pays. -/
theorem dispatch_noRise (P : Pays (S sc) sc f) : OutsideOrdinary.LeadingBounds C (value S) sc f args
    res (value S (.callRet f args res w t false rn sf) sc) := by
  have L := P.light
  constructor
  case capture => exact fun s hs => Nat.le_trans (capture_le L hs) (Nat.le_add_left _ _)
  case destination => exact fun T y => flat_le rfl rfl rfl sc nofun
  case memoryChain =>
    intro tag dst as cands ht names _ hc
    refine memoryChain_le L (Nat.le_trans (operand_le L ht) (Nat.le_add_left _ _)) names
      (fun g hg => Nat.le_trans (P.call g hg) (Nat.le_add_right _ _)) hc.2 ?_
    unfold memoryFail; split <;> simp
  case candidate =>
    intro _ g as hg names _
    have := P.head g
    have := P.call g (.inr (.inl hg))
    rw [candidate_value L, names_free L names]
    simp only [value]
    split <;> omega
  case selectorChain =>
    intro _ r sl as k s ha _ _ chain
    exact (selectorChain_le (S := S) L chain (Nat.le_trans (potentials_le _ _ _ fun e he =>
      operand_le L (ha e he)) (Nat.le_add_left _ _))).value
  all_goals
    intros
    refine flat_le rfl rfl rfl sc fun e he => ?_
    cases List.mem_singleton.mp he
    have := P.call "address" (.inr (.inr (.inr rfl)))
    simp only [exprPotential, exprPotentials, L.atom, L.binary .div nofun, L.binary .sub nofun,
      L.binary .mul nofun, value]
    omega

/-- info: 'Solidity.ElabKnotLaws.RankClosed.DispatchReserve.callValue_stays' depends on
  axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms callValue_stays
/-- info: 'Solidity.ElabKnotLaws.RankClosed.DispatchReserve.captured_stays' depends on
  axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms captured_stays
/-- info: 'Solidity.ElabKnotLaws.RankClosed.DispatchReserve.dispatch_noRise' depends on
  axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms dispatch_noRise
/-- info: 'Solidity.ElabKnotLaws.RankClosed.DispatchReserve.rewrite_eq' depends on
  axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rewrite_eq

end Solidity.ElabKnotLaws.RankClosed.DispatchReserve

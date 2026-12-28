import Solidity.FreshNames
import Solidity.Correctness.Elab.KnotStable.RankClosed.LoopPaymentCharges
import Solidity.Correctness.Elab.KnotStable.RankClosed.FreshCallValuePayment
import Solidity.Correctness.Elab.KnotStable.RankClosed.DeclaredCallValueCodings
import Solidity.Correctness.Elab.KnotStable.RankClosed.OutsideOrdinary
import Solidity.Correctness.Elab.KnotStable.RankClosed.TryPushCodings
import Solidity.Correctness.Elab.KnotStable.RankClosed.LoopPreparationPeak

/-!
# Two rank components that pay for the heads a function-value dispatch writes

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

No bound asks how fresh names are spelled. et3r-rank-closed-builtin-routes, et3r-rank-closed-stmt and
et3r-rank-open-discharge use these components in place of the unreserved ones.
**`Solidity.Goals.elabKernelTotal` is not proved here** and stays open.

## Two reserved forms

`held r u` charges `#callValue` at least `r`, and all else as `u` does: `#callValue` pays if `r`
bounds `u` at the heads written (`held_pays`). `raised K r u` charges every head at least `r`, and the
calls of names in `K`: there every name pays at its `.callRet` and call statement (`raised_pays`). `leading` and `payment` are the first
form at the two charges of the final rank, with reserves 1 and 3 (`final_pays`), and `pair_callValue`
puts them before any last component that meets `CallValueBounds`.

What the unreserved component keeps or lowers carries over to `held` if the child makes no call of
`#callValue` (`transfer`) or the parent pays the same reserve (`transfer_reserve`, `parent_pays`).
Payment results at every charge, such as those of `LoopPaymentCharges`, apply to `held` at the charge
that holds the reserve (`general`). They bound the expressions of a statement but not its call statements, so by
`statement_le_iff` these inequalities are left where the child is a statement `t`:

* `LoopPaymentCharges.loop_drops` and `unchecked_stays`: `most root (t.flatMapDeep roots)` plus the
  source loops of `t` is less than the value of the loop, or at most that of the block.
* A discarded built-in call `f(as);` becomes `.eval [f(as)]` in the `Stmt` arm: `u f` plus the
  arguments is at most the value of the call statement, whose head is free at `held` when `f` is not
  `#callValue`. At `raised` it holds (`raised_enter`).
* From an expression or its hoist to the `.callRet` of `f` at `raised`, for `f` outside `K`:
  `max (u f) r ≤ u f` (`hoist_callRet_iff`). It holds in `K` (`raised_enter`). The memory and tuple
  chains that a hoist or a statement writes itself ask `u g ≤ n` of its candidates `g`, where `n`
  is the value of that parent; the charge of `f` in it reaches `r` only for `f` in `K`.
* `try this.g(…)` runs `g` by a `.callRet` (`trySelfBodyWith`), and a call that sends value to the
  contract itself runs `receive` (`receiveSelfBodyWith`). The statement does not charge these heads:
  `max (u g) r` plus the arguments is at most its value. At `held` this asks nothing new, as
  neither head is `#callValue`, unless a contract function has that name.

## Names of function type

At a name other than `#callValue` the form `held` fails, whatever the reserve is: with a result, a
candidate `g` in scope stays below a call on names exactly if `u g` is at most the head's charge
(`dispatch_iff`), so the interface `LeadingBounds` fails (`held_dispatch_rises`). A contract function named `#sliceCopy` is such a candidate for the payment;
a run below selects it. `raised` pays there. With a reserve at names that the passes do not write,
`Callable` among them, ordering named arguments, `fnPure` and `bytesStmt` raise the charge of no
expression of a statement (`reserved_passes`), and the loop and slice conditions still hold
(`callable_charges`). Left open at `raised`:

* the same for narrowing (`narrowPure`), for the payment, and for the call statements in a statement;
* `require(c, f(as))` read as `.requireErr c f as`, whose expressions leave out `f`: it becomes
  `.requireReason c (.call f as)`, so `u f`, at least `r` in `K`, plus the arguments is at most its value;
* that a fresh name used as a head is in `K`: an arbitrary `FreshNames` need not make it `Callable`,
  which also leaves out names that the passes write, such as `keccak256`.

The count in use does rise at `#callValue`: `fresh_count_rises` has fresh names that spell
`abi.encode` in a scope that does not declare it.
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

/-! ## The two charges -/

open Classical in
/-- The charges `u`, raised to `r` at the names in `K`. -/
noncomputable def charge (K : String → Prop) (r : Nat) (u : String → Nat) (f : String) : Nat :=
  if K f then max (u f) r else u f

/-- **The reserved form**: `#callValue` costs at least `r`, as a call and as a head; no other head
costs anything, and every other call costs what `u` says. -/
noncomputable def held (r : Nat) (u : ElabScope → String → Nat) (p : Part) (sc : ElabScope) : Scheme :=
  scheme (charge (· = callValueName) r (u sc))
    (fun f => if f = callValueName then max (u sc f) r else 0) p

/-- **The form that also pays at names of function type**: every head costs at least `r`, and so does
a call of a name in `K`. -/
noncomputable def raised (K : String → Prop) (r : Nat) (u : ElabScope → String → Nat) (p : Part)
    (sc : ElabScope) : Scheme := scheme (charge K r (u sc)) (fun f => max (u sc f) r) p

/-- The component in use, without a reserve: see `value_payment` and `value_count`. -/
abbrev base (u : ElabScope → String → Nat) (p : Part) : Call → ElabScope → Nat :=
  value fun sc => scheme (u sc) (fun _ => 0) p

variable {K : String → Prop} {r : Nat} {u : ElabScope → String → Nat} {p : Part} {i j : Call}
  {sc' : ElabScope} {c c' h' k k' : String → Nat} {q : String → Bool}
omit [FreshNames]

theorem scheme_call (g : String) : (scheme c k p).w.call g = c g ∧ (scheme c k p).head g = k g := by
  cases p <;> exact ⟨rfl, rfl⟩

theorem charge_le (c : String → Nat) (g : String) :
    c g ≤ charge K r c g ∧ charge K r c g ≤ max (c g) r := by unfold charge; split <;> omega

/-- **`#callValue` pays at the reserved form**, where `r` bounds the charge of what a dispatch
writes. -/
theorem held_pays [FreshNames] (low : ∀ g, Head sc g → u sc g ≤ r) :
    Pays (held r u p sc) sc callValueName where
  light := scheme_light ..
  call g hg := by
    have := low g hg
    have := (charge_le (K := (· = callValueName)) (r := r) (u sc) g).2
    simp only [held, scheme_call, if_true]; omega
  head g := by simp only [held, scheme_call]; split <;> simp_all

/-- The call and the head of `#callValue` cost the same: `statement_hoist` and `hoist_callRet_iff`
apply to it. -/
theorem held_enter : (held r u p sc).w.call callValueName = (held r u p sc).head callValueName := by
  simp only [held, scheme_call, charge, if_true]

/-- **Every name `f` pays at the raised form**, where `r` bounds every charge. -/
theorem raised_pays [FreshNames] (low : ∀ g, u sc g ≤ r) (f : String) :
    Pays (raised K r u p sc) sc f where
  light := scheme_light ..
  call g _ := by
    have := low g; have := (charge_le (K := K) (r := r) (u sc) g).2
    simp only [raised, scheme_call]; omega
  head g := by have := low g; simp only [raised, scheme_call]; omega

/-- **Entering a call at the raised form**: a call costs no more than its head, and as much in `K`. -/
theorem raised_enter (f : String) : (raised K r u p sc).w.call f ≤ (raised K r u p sc).head f ∧
    (K f → (raised K r u p sc).head f ≤ (raised K r u p sc).w.call f) := by
  simp only [raised, scheme_call]
  exact ⟨(charge_le _ _).2, fun h => by simp [charge, h]⟩

/-! ## Transfer from the components in use -/

mutual
private theorem cost_le (le : ∀ f, q f = false → c f ≤ c' f) (wt : ExprWeights) (e : RawExpr)
    (h : calls q e = 0) :
    exprPotential { wt with call := c } e ≤ exprPotential { wt with call := c' } e := by
  cases e <;> simp only [calls, Nat.add_eq_zero_iff] at h <;> simp only [exprPotential, Nat.le_refl]
  case field a _ | unop a | incDec a | newArr a => have := cost_le le wt a h; omega
  case index a b | binop a b | assign a b | opAssign a b =>
    have := cost_le le wt a h.1; have := cost_le le wt b h.2; omega
  case ternary a b d | modular a b d =>
    have := cost_le le wt a h.1.1; have := cost_le le wt b h.1.2; have := cost_le le wt d h.2; omega
  case tuple as => have := costs_le le wt as h; omega
  case call f as | named f _ as =>
    have := le f (by revert h; cases q f <;> simp); have := costs_le le wt as h.2; omega
private theorem costs_le (le : ∀ f, q f = false → c f ≤ c' f) (wt : ExprWeights) (es : List RawExpr)
    (h : callsList q es = 0) :
    exprPotentials { wt with call := c } es ≤ exprPotentials { wt with call := c' } es := by
  cases es <;> simp only [callsList, Nat.add_eq_zero_iff] at h <;>
    simp only [exprPotentials, Nat.le_refl]
  case cons a as => have := cost_le le wt a h.1; have := costs_le le wt as h.2; omega
end

mutual
private theorem calls_none (e : RawExpr) : calls (fun _ => false) e = 0 := by
  cases e <;> simp only [calls, calls_none, callsList_none, Bool.false_eq_true, if_false]
private theorem callsList_none (es : List RawExpr) : callsList (fun _ => false) es = 0 := by
  cases es <;> simp only [callsList, calls_none, callsList_none]
end

/-- The expressions that an entry charges, with the calls that it or its statements make. -/
def charged : Call → List RawExpr
  | .hoist e => [e]
  | .callRet f as .. => [.call f as]
  | .stmt s => s.flatMapDeep fun s => s.exprs ++ roots s

private theorem weight_mono {R R' : Scheme} {P : RawExpr → Prop} (le : ∀ e, P e →
      exprPotential R.w e ≤ exprPotential R'.w e ∧ R.root e ≤ R'.root e)
    (s : RawStmt) (all : ∀ e ∈ charged (.stmt s), P e) : R.weight s ≤ R'.weight s := by
  generalize hn : CalleeKernel.stmtWeight s = k
  induction k using Nat.strongRecOn generalizing s with
  | ind k ih =>
    simp only [charged] at all
    rw [RawStmt.flatMapDeep_eq] at all
    simp only [List.mem_append, List.mem_flatMap] at all
    obtain ⟨own, root, blocks⟩ := weight_le.mp (Nat.le_refl (R'.weight s))
    refine weight_le.mpr ⟨fun e he => Nat.le_trans (le e (all e (.inl (.inl he)))).1 (own e he),
      most_le.mpr fun e he => Nat.le_trans (le e (all e (.inl (.inr he)))).2 (most_le.mp root e he),
      fun b hb t ht => Nat.le_trans (ih _ ?_ t (fun e he => all e (.inr ⟨b, hb, t, ht, he⟩)) rfl)
        (blocks b hb t ht)⟩
    have := (mem_le ht).2.2
    have := (block_le hb).2.2
    omega

/-- Charges compare at an entry whose calls they compare at. -/
theorem value_mono (le : ∀ f, q f = false → c f ≤ c' f ∧ k f ≤ k' f) (i : Call) (sc : ElabScope)
    (free : ∀ e ∈ charged i, calls q e = 0) :
    value (fun _ => scheme c k p) i sc ≤ value (fun _ => scheme c' k' p) i sc := by
  have main (e) (he : calls q e = 0) :
      exprPotential (scheme c k p).w e ≤ exprPotential (scheme c' k' p).w e ∧
      (scheme c k p).root e ≤ (scheme c' k' p).root e := by
    have low := cost_le (fun f hf => (le f hf).1) (scheme c k p).w e he
    refine ⟨by cases p <;> exact low, ?_⟩
    cases e <;> try exact Nat.le_refl 0
    case call f as =>
      simp only [calls, Nat.add_eq_zero_iff] at he
      have := (le f (by revert he; cases q f <;> simp)).2
      have : exprPotentials (scheme c k p).w as ≤ exprPotentials (scheme c' k' p).w as := by
        have low := costs_le (fun f hf => (le f hf).1) (scheme c k p).w as he.2
        cases p <;> exact low
      simp only [Scheme.root, scheme_call]; omega
  cases i with
  | hoist e => exact (main e (free e (.head _))).1
  | callRet f as => exact (main (.call f as) (free _ (.head _))).2
  | stmt s =>
    refine Nat.add_le_add (weight_mono main s free) ?_
    cases p <;> exact Nat.le_refl _

/-- The entry makes no call of `#callValue`. -/
def Unreserved (i : Call) : Prop := ∀ e ∈ charged i, calls (· == callValueName) e = 0

/-- The reserve is added: it never makes a charge smaller. -/
theorem base_le (i : Call) (sc : ElabScope) : base u p i sc ≤ value (held r u p) i sc := by
  have := value_mono (q := fun _ => false) (p := p) (c := u sc) (k := fun _ => 0)
    (c' := charge (· = callValueName) r (u sc)) (k' := (held r u p sc).head)
    (fun f _ => ⟨(charge_le _ _).1, Nat.zero_le _⟩) i sc fun e _ => calls_none e
  cases i <;> cases p <;> exact this

/-- **An entry without a call of `#callValue` costs what it did.** -/
theorem unreserved_eq (free : Unreserved i) (sc : ElabScope) :
    value (held r u p) i sc = base u p i sc := by
  have := value_mono (p := p) (c' := u sc) (k' := fun _ => 0)
    (c := charge (· = callValueName) r (u sc))
    (k := fun f => if f = callValueName then max (u sc f) r else 0) (fun f hf => by
      have : f ≠ callValueName := by simpa using hf
      simp [charge, this]) i sc free
  exact Nat.le_antisymm (by cases i <;> cases p <;> exact this) (base_le i sc)

/-- **Transfer to a child that is not reserved**: what the component in use keeps or lowers, the
reserved form does too, whatever the parent is. -/
theorem transfer (free : Unreserved i) :
    (base u p i sc' ≤ base u p j sc → value (held r u p) i sc' ≤ value (held r u p) j sc) ∧
    (base u p i sc' < base u p j sc → value (held r u p) i sc' < value (held r u p) j sc) := by
  have := base_le (r := r) (u := u) (p := p) j sc
  rw [unreserved_eq free]
  exact ⟨fun h => Nat.le_trans h this, fun h => Nat.lt_of_lt_of_le h this⟩

/-- **Transfer where the parent pays the reserve** that the child adds. -/
theorem transfer_reserve (child : value (held r u p) i sc' ≤ base u p i sc' + r)
    (parent : base u p j sc + r ≤ value (held r u p) j sc) :
    (base u p i sc' ≤ base u p j sc → value (held r u p) i sc' ≤ value (held r u p) j sc) ∧
    (base u p i sc' < base u p j sc → value (held r u p) i sc' < value (held r u p) j sc) := by
  constructor <;> omega

/-- `#callValue` pays the reserve at a `.callRet`; `statement_callRet` carries it to the statement. -/
theorem parent_pays : base u p (.callRet callValueName as res w t c₀ rn sf) sc + r ≤
    value (held r u p) (.callRet callValueName as res w t c₀ rn sf) sc := by
  have := base_le (r := r) (u := u) (p := p) (.callRet "" as res w t c₀ rn sf) sc
  simp only [value, held, scheme_call, if_true, show ("" = callValueName) = False by decide,
    if_false] at this ⊢
  omega

/-- Reading off a statement: the largest charge of an expression and that of a call statement in it,
each beside the source loops. **Landed bounds treat the first; the second is the residual.** -/
theorem statement_le_iff : value S (.stmt s) sc ≤ n ↔
    peak (exprPotential (S sc).w) s + (S sc).unit * stmtCount s ≤ n ∧
      most (S sc).root (s.flatMapDeep roots) + (S sc).unit * stmtCount s ≤ n := by
  simp only [value, Scheme.weight]; omega

/-- **A result about `paymentAt` at every charge applies to the reserved form**, at the charge that
holds the reserve: a parent costs no less, and a hoist or a statement without a call statement in it
costs the same. -/
theorem general (v : String → Nat) (i : Call) (sc : ElabScope) :
    paymentAt (charge (· = callValueName) r v) i sc ≤ value (held r (fun _ => v) .payment) i sc ∧
    ((∃ e, i = .hoist e) ∨ (∃ s, i = .stmt s ∧ s.flatMapDeep roots = []) →
      value (held r (fun _ => v) .payment) i sc = paymentAt (charge (· = callValueName) r v) i sc) := by
  cases i with
  | hoist e => exact ⟨Nat.le_refl _, fun _ => rfl⟩
  | callRet f as => exact ⟨Nat.le_add_left _ _, by simp⟩
  | stmt s =>
    have := (statement_le_iff (S := held r (fun _ => v) .payment) (s := s) (sc := sc)).mp
      (Nat.le_refl _)
    simp only [held, scheme, Nat.one_mul] at this
    refine ⟨this.1, fun h => ?_⟩
    have none : s.flatMapDeep roots = [] := by simpa using h
    simp [value, Scheme.weight, none, most, held, scheme, SlicePayment.paymentAt, SlicePayment.stmtCost]

/-! ## At the charges of the final rank -/

/-- The leading count and the payment, with a reserve at `#callValue`. -/
noncomputable abbrev leading : ElabScope → Scheme := held 1 codingCost .leading
@[inherit_doc leading]
noncomputable abbrev payment : ElabScope → Scheme := held 3 (fun _ => sliced hoistWeights.call) .payment

/-- **The bounds of the charges in use**: one for the count and three for the payment. -/
theorem charges_low (f : String) : codingCost sc f ≤ 1 ∧ sliced hoistWeights.call f ≤ 3 := by
  constructor
  · unfold codingCost; split <;> omega
  · simp only [sliced, hoistWeights]; (repeat' split) <;> omega

/-- Two components that do not rise make a pair that stays. -/
theorem pair_stays {d q : Call → ElabScope → Nat} {m n : Nat} (first : d i sc ≤ m) (second : q i sc ≤ n) :
    Stays (pair d q) i sc (m, n) := by
  rcases Nat.lt_or_eq_of_le second with less | same
  · exact .inl (StatementLexLift.rel_iff.mpr (.of_le first less))
  · exact (stays_nat_iff.mpr first).imp (fun less => StatementLexLift.rel_iff.mpr (.first less))
      fun same' => by simp only [pair, same, same']

/-- **`#callValue` at the final rank**: behind two components that pay there, the bounds of a last
component `q` are enough. -/
theorem pair_callValue [FreshNames] {A B : ElabScope → Scheme} {q : Call → ElabScope → Nat}
    (a : Pays (A sc) sc callValueName) (b : Pays (B sc) sc callValueName)
    (Q : CallValueBounds C q sc h rest res w rn n) :
    CallValueBounds C (pair (pair (value A) (value B)) q) sc h rest res w rn
      (pair (value A) (value B) (.callRet callValueName (h :: rest) res w false false rn sf) sc, n) := by
  have a := callValue_stays (C := C) (h := h) (rest := rest) (res := res) (w := w) (rn := rn) (sf := sf) a
  have b := callValue_stays (C := C) (h := h) (rest := rest) (res := res) (w := w) (rn := rn) (sf := sf) b
  have join {i m₁ m₂} (h₁ : WellFoundedRelation.rel (value A i sc) (m₁ + 1))
      (h₂ : WellFoundedRelation.rel (value B i sc) (m₂ + 1)) (h₃ : WellFoundedRelation.rel (q i sc) n) :
      WellFoundedRelation.rel (pair (pair (value A) (value B)) q i sc) ((m₁, m₂), n) :=
    StatementLexLift.rel_iff.mpr
      (.of_stays (pair_stays (Nat.le_of_lt_succ h₁) (Nat.le_of_lt_succ h₂)) h₃)
  exact {
    named := fun g e => join (a.named g e) (b.named g e) (Q.named g e)
    callee := fun ty y => join (a.callee ty y) (b.callee ty y) (Q.callee ty y)
    captured := fun k => join (a.captured k) (b.captured k) (Q.captured k)
    member := fun r r' g s e o x =>
      join (a.member r r' g s e o x) (b.member r r' g s e o x) (Q.member r r' g s e o x)
    capture := fun e s c => join (a.capture e s c) (b.capture e s c) (Q.capture e s c)
    destination := fun e T y => join (a.destination e T y) (b.destination e T y) (Q.destination e T y)
    memoryChain := fun e tag dst as cs fail o ns l len fs hf =>
      join (a.memoryChain e tag dst as cs fail o ns l len fs hf)
        (b.memoryChain e tag dst as cs fail o ns l len fs hf)
        (Q.memoryChain e tag dst as cs fail o ns l len fs hf) }

/-- **At the charges of the final rank `#callValue` pays**, for every contract, scope and spelling of
fresh names, and every name of function type does at the raised form. -/
theorem final_pays [FreshNames] (sc : ElabScope) (f : String) :
    (Pays (leading sc) sc callValueName ∧ Pays (payment sc) sc callValueName) ∧
    Pays (raised K 1 codingCost .leading sc) sc f ∧
    Pays (raised K 3 (fun _ => sliced hoistWeights.call) .payment sc) sc f :=
  ⟨⟨held_pays fun g _ => (charges_low g).1, held_pays fun g _ => (charges_low (sc := sc) g).2⟩,
    raised_pays (fun g => (charges_low g).1) f, raised_pays (fun g => (charges_low (sc := sc) g).2) f⟩


/-! ## The preprocessing passes at the raised form -/

/-- The passes write none of the three names that the charges below single out. -/
theorem written_markers {f : String} (h : TryPushCodings.Written f) :
    f ∉ ["#slice", "#sliceCopy", callValueName] := fun mem => by
  have hash : f.get 0 = '#' ∧ f.data.take 5 ∉ ["#abiB".data, "#byte".data] ∧
      f ∉ TryPushCodings.fixedNames ∧ f ≠ "bool" ∧ f ≠ "address" := by clear h; revert f; decide
  obtain ⟨first, mark, fixed, bool, address⟩ := hash
  have ne (s : String) (hs : 0 < s.endPos.byteIdx) (n : '#' ≠ s.get 0) : f.startsWith s = false :=
    HoistConditional.prefix_first_ne_export f s hs (first ▸ n)
  have narrow : narrowTy? f = none := by
    unfold narrowTy?; rw [ne "uint" (by decide) (by decide), ne "int" (by decide) (by decide)]; rfl
  cases h with
  | type p n =>
    have : (tyName p n).data.head? = some '#' := by
      rw [show (tyName p n).get 0 = (tyName p n).data.headD default by
        cases h : (tyName p n).data <;> simp [String.get, String.utf8GetAux, h]] at first
      cases h : (tyName p n).data <;> simp_all
    unfold tyName at this; split at this <;> cases p <;> simp [PrimTy.toStr, toString] at this
  | fixed h => exact fixed h
  | bytePrefix n => simp at mark
  | mark n => simp [abiBytesMark, toString] at mark
  | primitive h =>
    have cast : castTy? f = none := by
      unfold castTy?; rw [narrow]; dsimp only
      split <;> first | rfl | exact absurd first (by decide)
    have bytes : bytesTy? f = none := by
      unfold bytesTy?; rw [ne "bytes" (by decide) (by decide)]; rfl
    simp [cast, bytes, bool, address] at h

/-- **The passes before loop lowering do not raise the payment** at charges that leave the names they
write free. The count needs no more than the landed `TryPushCodings.count_conditions`. -/
theorem passes_keep [FreshNames] {v : String → Nat} (free : ∀ f, TryPushCodings.Written f → v f = 0)
    {Γ : ECtx} (sc : ElabScope) (s : RawStmt) : LoopCodings.PassesKeep C (cost v) sc Γ s := by
  have ty (p n) := free _ (.type p n)
  have pre (n) := free _ (.bytePrefix n)
  have mark (n) := free _ (.mark n)
  have fixed (f) (h : f ∈ TryPushCodings.fixedNames) := free f (.fixed h)
  simp only [TryPushCodings.fixedNames, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true] at fixed
  have args {as bs} (le : LoopPreparationPeak.ArgsLE (cost v) bs as) :
      exprPotentials (withCalls v) bs ≤ exprPotentials (withCalls v) as := by
    induction le <;> simp only [cost, exprPotentials] at * <;> omega
  have widen (m n e) : cost v (widenBytes m n e) ≤ cost v e := by
    unfold widenBytes
    simp only [cost, exprPotential, exprPotentials, withCalls, hoistWeights, ty]; omega
  apply LoopPreparationPeak.passesKeep
  · constructor
    case call | named | tuple => intros; have := args ‹_›; simp only [cost, exprPotential]; omega
    all_goals intros; simp only [cost, exprPotential] at *; omega
  · constructor
    · intros; simp only [cost, exprPotential, exprPotentials, withCalls, hoistWeights]; omega
    · intro f ns as ps
      have := named_selection_potential (withCalls v) ps ns as
      simp only [cost, exprPotential, withCalls, hoistWeights] at this ⊢; omega
  · constructor
    case receiver =>
      intro e r f hm
      unfold extMember? extRecv? at hm
      repeat' split at hm
      all_goals simp only [Option.map_some, Option.map_none, Option.some.injEq, Prod.mk.injEq,
        reduceCtorEq] at hm
      all_goals
        obtain ⟨rfl, rfl⟩ := hm
        simp only [cost, exprPotential, withCalls, hoistWeights]; omega
    case cast =>
      intro T a b run
      rcases ElabV3.FreshBounds.encodeCallArg_primitive run with rfl | ⟨rfl, hT⟩
      · exact Nat.le_refl _
      · simp only [cost, exprPotential, exprPotentials, withCalls, hoistWeights,
          free _ (.primitive hT)]; omega
    case project =>
      intro m e _
      dsimp only
      split <;> simp only [cost, exprPotential, withCalls, hoistWeights] <;> omega
    all_goals
      intros
      simp only [cost, exprPotential, exprPotentials, withCalls, hoistWeights, fixed]; omega
  · exact ⟨fun _ _ => Nat.zero_le _, fun m n e _ => widen m n e⟩
  · constructor
    case fixed =>
      intro f n o a out hf run
      refine Nat.le_trans (m := cost v a) ?_ (by simp only [cost, exprPotential, exprPotentials]; omega)
      cases lit : o.bytesLit? with
      | some bs =>
        simp only [lit] at run
        obtain ⟨_, _, run⟩ := StmtDecreases.bind_ok run
        cases run; exact Nat.zero_le _
      | none =>
        simp only [lit, pure_bind] at run
        split at run <;> cases run
        all_goals repeat' split
        all_goals first
          | exact widen _ _ _
          | (simp only [cost, exprPotential, exprPotentials, withCalls, hoistWeights, fixed, ty, pre]
             omega)
    case byteIndex =>
      intro n b i y run
      unfold bytesAt at run
      repeat' split at run
      all_goals
        cases run <;>
          simp only [cost, exprPotential, exprPotentials, withCalls, hoistWeights, fixed] <;> omega
    all_goals
      intros
      simp only [cost, exprPotential, exprPotentials, withCalls, hoistWeights, fixed, mark]; omega

/-! ## A reserve at the names of locals -/

/-- `#callValue`, and names for a local of function type: not internal, not of a built-in and not
written by the passes. -/
def Callable (f : String) : Prop :=
  f = callValueName ∨ f.get 0 ≠ '#' ∧ byteBuiltin f = false ∧ ¬ TryPushCodings.Written f

theorem callable_written (f : String) (h : TryPushCodings.Written f) : ¬ Callable f := by
  rintro (rfl | ⟨_, _, no⟩)
  · exact written_markers h (by simp)
  · exact no h

/-- **A reserve at names that the passes do not write** (`callable_written`, `written_markers`)
**makes the charge of no expression rise in the passes** of `LoopPrepared`; narrowing is covered for
the count only. -/
theorem reserved_passes [FreshNames] (out : ∀ f, TryPushCodings.Written f → ¬ K f) {Γ : ECtx}
    (sc : ElabScope) (s : RawStmt) :
    LoopCodings.PassesKeep C (cost (charge K 3 (sliced hoistWeights.call))) sc Γ s ∧
    TryPushCodings.Conditions (count (charge K 1 (codingCost sc))) := by
  refine ⟨passes_keep (fun f h => ?_) sc s, TryPushCodings.count_conditions fun f h => ?_⟩
  · have := written_markers h
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at this
    simp [charge, out f h, sliced, hoistWeights, this]
  · simp [charge, out f h, codingCost, TryPushCodings.written_free h]

/-- The payment with this reserve still meets the landed conditions of the loop and slice bounds. -/
theorem callable_charges : LoopPaymentCharges.Charges (charge Callable 3 (sliced hoistWeights.call)) ∧
    SliceCodings.Charges (charge Callable 3 (sliced hoistWeights.call)) := by
  have out (f) (h : f ∈ [bytesLitName, "#sliceCopy", "#sliceIndex", "#sliceAt", "abi.decode",
      sliceViewName, "#sliceDecode"]) :
      charge Callable 3 (sliced hoistWeights.call) f = sliced hoistWeights.call f := by
    have : f ≠ callValueName ∧ (f.get 0 = '#' ∨ byteBuiltin f = true) := by revert f; decide
    exact if_neg (by rintro (eq | ⟨hash, plain, _⟩) <;> simp_all)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at out
  constructor <;> constructor <;> simp only [out] <;> decide

/-! ## Where the components in use rise -/

/-- **The dispatch through a name `f`, exactly**: with a result, a candidate `g` stays below the call
of `f` on names if and only if the head of `f` costs what a call of `g` does. -/
theorem dispatch_iff [FreshNames] (L : Light (S sc)) {names as : List RawExpr} (hn : DispatchNames names)
    (ha : DispatchNames as) (x : Var × PrimTy) (g : String) :
    value S (.stmt (candidateCall (some x) names g)) sc ≤
      value S (.callRet f as res w t c₀ rn sf) sc ↔ (S sc).w.call g ≤ (S sc).head f := by
  rw [candidate_value L, names_free L hn, value, names_free L ha]; rfl

/-- **The reserved form does not meet `LeadingBounds` at another name `f`** where a function `g` in
scope is charged, whatever the reserve is. -/
theorem held_dispatch_rises [FreshNames] (hf : f ≠ callValueName) {g : String} (hg : 0 < u sc g)
    (scope : sc.funs.any (·.1 == g) = true) (top : sc.top = false) (x : Var × PrimTy) :
    ¬ OutsideOrdinary.LeadingBounds C (value (held r u p)) sc f [] (some x)
      (value (held r u p) (.callRet f [] (some x) w t false rn sf) sc) := fun b => by
  have none : DispatchNames [] := fun _ h => nomatch h
  have := (dispatch_iff (scheme_light ..) none none x g).mp (b.candidate top g [] scope none rfl)
  have := (charge_le (K := (· = callValueName)) (r := r) (u sc) g).1
  simp only [held, scheme_call, if_neg hf] at *
  omega

/-- Both components reach it, at a function in scope named as a slice marker. -/
example : 0 < sliced hoistWeights.call "#sliceCopy" ∧
    0 < codingCost { funs := [("#sliceDecode", { params := [], body := [] })] } "#sliceDecode" := by
  decide

/-- A callee that is not a name, and a local of function type. -/
private def pointer : RawExpr := .ternary (.bool true) (.name "f") (.name "f")
private theorem pointer_typed [FreshNames] (C : Contract) :
    ∃ ty, fnTyOfExpr C [("f", .val .uint 256 [("#function()", 1)])] pointer = some ty := by
  have row : "#function()".startsWith "#function(" = true :=
    (Correctness.Lowering.Total.FunctionTypeParserLaws.Str.startsWith_mk
      "#function()".data "#function(".data).trans (by decide)
  simp [pointer, fnTyOfExpr, fnTyOf?, localFn?, lookupBy, LocalTy.shape, fnRow?, row]

/-- **The leading count in use rises at a captured call**, by one: some fresh names spell the encoder
`abi.encode`, and a scope that declares `#callValue` but not the encoder selects that capture. -/
theorem fresh_count_rises (C : Contract) (x : Var × PrimTy) : ∃ (_ : FreshNames) (sc : ElabScope)
    (h : RawExpr) (Γ : ECtx) (ty : String), seName 0 = "abi.encode" ∧
    sc.top = false ∧ sc.funs.all (·.1 != callValueName) = false ∧
    ElabAgree.Out sc (callValueSelect C h [] (some x) w false)
      (.inr ([.decl (.named ty) (seName 0) (some h), candidateCall (some x) [] (seName 0)], Γ)) ∧
    base codingCost .leading (.callRet callValueName [h] (some x) w false false false sf) sc = 0 ∧
    base codingCost .leading (.stmt (candidateCall (some x) [] (seName 0))) sc = 1 := by
  obtain ⟨F, hF⟩ : ∃ F : FreshNames, @seName F 0 = "abi.encode" :=
    ⟨.ofTable [("abi.encode", "se0")], by decide⟩
  obtain ⟨ty, typed⟩ := @pointer_typed F C
  refine ⟨F, { funs := [(callValueName, { params := [], body := [] })], top := false }, pointer, _, ty,
    hF, rfl, rfl,
    ⟨_, {}, _, _, FreshCallValue.select_captures (n := 0) ⟨typed, rfl, nofun, nofun⟩⟩, rfl, ?_⟩
  refine (candidate_value (S := fun sc => scheme (codingCost sc) (fun _ => 0) .leading)
    (scheme_light ..) _).trans ?_
  rw [hF]
  change codingCost { funs := [(callValueName, { params := [], body := [] })], top := false }
    "abi.encode" + 0 = 1
  decide

-- The scalar dispatch of `f()`, run: the function in scope named `#sliceCopy` is its candidate.
#guard
  let d : FunDecl := { params := [], rets := [("uint", .prim .uint)], body := [] }
  let C : Contract := { vars := [], funs := [("#sliceCopy", d)] }
  let ty := (FunDecl.sigTy? C d).getD ""
  let Γ : ECtx := [("f", .val .uint 256 [("#" ++ ty, 1)])]
  fnTyOf? C Γ "f" == some ty && fnParts? ty == some ([], ["uint"], false) &&
    match internalDispatchPrefix C "f" ty [] ["uint"] [] (some (.fresh "x" 0, .uint)) 256 false
      { funs := C.funs } (Γ, 0) {} with
    | .ok (((cands, _), _), _) => cands.map (·.1) == ["#sliceCopy"]
    | .error _ => false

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
/-- info: 'Solidity.ElabKnotLaws.RankClosed.DispatchReserve.transfer' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms transfer
/-- info: 'Solidity.ElabKnotLaws.RankClosed.DispatchReserve.general' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms general
/-- info: 'Solidity.ElabKnotLaws.RankClosed.DispatchReserve.pair_callValue' depends on
  axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pair_callValue
/-- info: 'Solidity.ElabKnotLaws.RankClosed.DispatchReserve.final_pays' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms final_pays
/-- info: 'Solidity.ElabKnotLaws.RankClosed.DispatchReserve.reserved_passes' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms reserved_passes
/-- info: 'Solidity.ElabKnotLaws.RankClosed.DispatchReserve.callable_charges' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms callable_charges
/-- info: 'Solidity.ElabKnotLaws.RankClosed.DispatchReserve.held_dispatch_rises' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms held_dispatch_rises
/-- info: 'Solidity.ElabKnotLaws.RankClosed.DispatchReserve.fresh_count_rises' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fresh_count_rises

end Solidity.ElabKnotLaws.RankClosed.DispatchReserve

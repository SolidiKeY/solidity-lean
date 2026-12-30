import Solidity.Correctness.Elab.KnotStable.HoistBuiltinDecreases.EncoderStatements
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementStructuralReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementRequireErrorGeneralOrder
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementRevertErrorGeneralOrder

/-!
# The statement value of the common rank, with the error calls paid

`DispatchReserve.value` reads the calls that a statement pays for off `roots`. `valueAt r` reads them off a function `r` that meets
`Base` (`base_roots`), and `entryValue r` adds the calls `errorRoots` of the two error statements.

* **The rise.** At `valueAt r`, `revert e(as);` costs its arguments only (`revert_rises_iff`), at every charge of calls and heads. The
  payment counts the source loops of the statements that the ABI encoder requests, so where `as` is free and one has a loop, neither part
  drops (`revert_unpaid`). Production requests such a statement for a declared `error E(uint[][] a)` where failure data is retained: the
  `#guard` runs it, which is evidence, no proof. A free call of `e` adds nothing; around `#callValue` it costs more (`error_call`).
* **The new value** is the value at `r` without an error statement and never smaller (`entryValue_eq`, `valueAt_le`). A comparison `≤`
  carries over if the parent pays the added calls of the child, and `<` if it pays them with one to spare (`transfer`). Where both scopes
  have the same scheme, the parent pays for a statement in its blocks (`nested`) and one of a rewritten `unchecked` block
  (`unchecked_paid`), at its own value, so for `≤`. A child without an error statement, such as one that a dispatch writes
  (`dispatch_none`), adds nothing to pay (`paid_of_none`), so both carry over. The passes do not raise the added calls (`prepared_within`).
* **The requests** of `require(c, e(as));` and `revert e(as);` cost less than the statement in a leading part that meets `Meets`, so they
  give the premises of the two families (`requireErr_bounds`, `revertErr_bounds`). Nothing is claimed of the payment there. That outputs
  of the hoister count no more than their source is a premise. `charged` gives the charges at the entry rank and raised; the form
  `DispatchReserve.held` is not covered, as its other heads are free.

**Left open**: a source loop with an error statement in it, the field `StmtBoundsV2.loop`. That the loop pays the added calls of what it
is lowered to (`Paid` at the statements of `Lowers`) is not proved: `StatementLoopLowerReserve.lowers_roots` is for `roots` only. By reading `Arms.lean`, without a proof, only `require(c, e(as));`
writes a new error statement; other children get one from a block, the `unchecked` rewrite or the loop lowering. **`Solidity.Goals.elabKernelTotal` is not proved here** and stays open.
-/
namespace Solidity.ElabKnotLaws.RankClosed.EntryStatementValue
open Semantics ElabV2 ElabV3 ElabAgree DispatchReserve ElabAgree.CallDispatchConditional CallArm
open ElabAgree.HoistCallTailDecreases (Requests powerBlock)
open ElabAgree.HoistBuiltinDecreases (Encoded Word OutputsWithin)
open ElabAgree.HoistBuiltinDecreases.EncoderStatements (standard_covered bytes_shape)
open ElabControlProof (Obs obs_pure obs_bind)
open LoopCodings (most peak most_le peak_le)
open ElabLoopMeasure (stmtCount)
open OutputCodings (count callWeights)
open TryPushCodings (Written)
open StmtDecreases (bind_ok)
open StatementRequireErrorGeneralOrder (Lowered Prepared Bounds)
open StatementRevertErrorGeneralOrder (EncodingReady RevertErrorBounds)

/-! ## The value -/
/-- `DispatchReserve.value` with the calls that a statement pays for read off by `r`. -/
def valueAt (r : RawStmt → List RawExpr) (S : ElabScope → Scheme) : Call → ElabScope → Nat
  | .stmt s, sc => max (peak (exprPotential (S sc).w) s) (most (S sc).root (s.flatMapDeep r)) + (S sc).unit * stmtCount s
  | i, sc => value S i sc
/-- **The added calls.** `revert f(as);` pays for `f` around a call of `#callValue` on `as`, and `require(c, f(as));`
for that at one more call of `#callValue`, on `c` and `as`. -/
def errorRoots : RawStmt → List RawExpr
  | .revertErr f as => [.call f [.call callValueName as]]
  | .requireErr c f as => [.call f [.call callValueName [.call callValueName (c :: as)]]]
  | _ => []
/-- The base calls `r` and the added ones. -/
def withErrors (r : RawStmt → List RawExpr) (s : RawStmt) : List RawExpr := r s ++ errorRoots s
/-- **The statement value of the common rank**, over the base calls `r`, at any scheme. -/
abbrev entryValue (r : RawStmt → List RawExpr) : (ElabScope → Scheme) → Call → ElabScope → Nat := valueAt (withErrors r)
/-- **What is asked of the base calls `r`**: only calls, `try` and sends have one. Nothing is asked about nested
blocks, as `valueAt` reads `r` at each nested statement by itself. -/
def Base (r : RawStmt → List RawExpr) : Prop := ∀ s, (s matches .call .. | .tryCall .. | .send ..) = false → r s = []
/-- **The landed roots meet it**, also with further calls at calls, `try` and sends, such as one for self calls, and at them `valueAt` is
the landed value. -/
theorem base_roots : (∀ extra, Base extra → Base fun s => roots s ++ extra s) ∧ Base roots ∧ ∀ S, valueAt roots S = value S :=
  ⟨fun _ plain s h => by (dsimp only; rw [plain s h]; cases s <;> first | rfl | cases h),
    fun s h => by (cases s <;> first | rfl | cases h), fun S => by funext i sc; cases i <;> rfl⟩

variable {r : RawStmt → List RawExpr} {R : Scheme} {S : ElabScope → Scheme} {n : Nat} {i j : Call}
  {sc sc' : ElabScope} {s t : RawStmt} {f : String} {as bs : List RawExpr}
/-- A bound on the calls that `q` reads off a statement, at any depth. -/
def Within (q : RawStmt → List RawExpr) (R : Scheme) (n : Nat) (s : RawStmt) : Prop :=
  ∀ e ∈ s.flatMapDeep q, R.root e ≤ n
private theorem within_iff {q : RawStmt → List RawExpr} : Within q R n s ↔
    (∀ e ∈ q s, R.root e ≤ n) ∧ ∀ b ∈ s.blocks, ∀ t ∈ b, Within q R n t := by
  unfold Within; rw [RawStmt.flatMapDeep_eq]; simp only [List.mem_append, List.mem_flatMap]; grind
private theorem most_append (s : RawStmt) : most R.root (s.flatMapDeep (withErrors r)) =
    max (most R.root (s.flatMapDeep r)) (most R.root (s.flatMapDeep errorRoots)) := by
  have split (n) : Within (withErrors r) R n s ↔ Within r R n s ∧ Within errorRoots R n s := by
    generalize hk : CalleeKernel.stmtWeight s = k
    induction k using Nat.strongRecOn generalizing s with
    | ind k ih =>
      have step b (hb : b ∈ s.blocks) t (ht : t ∈ b) := ih _ (by have := (mem_le ht).2.2; have := (block_le hb).2.2; omega) t rfl
      rw [within_iff, within_iff (q := r), within_iff (q := errorRoots)]; simp only [withErrors, List.forall_mem_append]; grind
  simp only [Within, ← most_le] at split
  have := (split _).mp (Nat.le_refl _); have := (split _).mpr ⟨Nat.le_max_left _ _, Nat.le_max_right _ _⟩; omega
/-- **The parent `n` pays** each added call of the child, with the child's source loops. -/
def Paid (S : ElabScope → Scheme) (i : Call) (sc : ElabScope) (n : Nat) : Prop :=
  ∀ s, i = .stmt s → ∀ e ∈ s.flatMapDeep errorRoots, (S sc).root e + (S sc).unit * stmtCount s ≤ n
/-- **Reading off the value**: the value at `r`, and each added call. -/
theorem entryValue_le_iff : entryValue r S i sc ≤ n ↔ valueAt r S i sc ≤ n ∧ Paid S i sc n := by
  cases i with
  | stmt s =>
    simp only [Paid, Call.stmt.injEq, forall_eq', entryValue, valueAt, most_append]
    generalize (S sc).unit * stmtCount s = l
    cases s.flatMapDeep errorRoots with
    | nil => simp [most]
    | cons e es =>
      have bound := most_le (g := (S sc).root) (es := e :: es) (n := n - l)
      refine ⟨fun h => ⟨by omega, fun x hx => ?_⟩, fun ⟨low, h⟩ => ?_⟩
      · have := most_le.mp (Nat.le_refl (most (S sc).root (e :: es))) x hx; omega
      · have := h e (.head _); have := bound.mpr fun x hx => Nat.le_sub_of_add_le (h x hx); omega
  | _ => exact ⟨fun h => ⟨h, nofun⟩, (·.1)⟩
/-- Any parent pays for a child without an error statement at any depth. -/
theorem paid_of_none (none : ∀ s, i = .stmt s → s.flatMapDeep errorRoots = []) : Paid S i sc n :=
  fun s eq e he => by rw [none s eq] at he; cases he
/-- **The new value is never smaller** than the value at `r`. -/
theorem valueAt_le (i : Call) (sc : ElabScope) : valueAt r S i sc ≤ entryValue r S i sc := (entryValue_le_iff.mp (Nat.le_refl _)).1
/-- **It is the value at `r`** on hoists, `.callRet` entries and statements without an error statement. -/
theorem entryValue_eq (none : ∀ s, i = .stmt s → s.flatMapDeep errorRoots = []) : entryValue r S i sc = valueAt r S i sc :=
  Nat.le_antisymm (entryValue_le_iff.mpr ⟨Nat.le_refl _, paid_of_none none⟩) (valueAt_le i sc)
/-- **Transfer** of a comparison at the value at `r`, if the parent pays the added calls of the child, for `<` with one to spare. -/
theorem transfer :
    (Paid S i sc' (entryValue r S j sc) → valueAt r S i sc' ≤ valueAt r S j sc → entryValue r S i sc' ≤ entryValue r S j sc) ∧
    ∀ m, m < entryValue r S j sc → Paid S i sc' m → valueAt r S i sc' < valueAt r S j sc → entryValue r S i sc' < entryValue r S j sc := by
  have up := valueAt_le (r := r) (S := S) j sc
  refine ⟨fun paid low => entryValue_le_iff.mpr ⟨Nat.le_trans low up, paid⟩, fun m lt paid low => ?_⟩
  have : entryValue r S i sc' ≤ entryValue r S j sc - 1 := entryValue_le_iff.mpr
    ⟨by omega, fun s eq e he => by have := paid s eq e he; omega⟩; omega
/-- **Nested statements** do not rise where both scopes have the same scheme, and the parent pays their added calls. -/
theorem nested {b : List RawStmt} (hb : b ∈ s.blocks) (ht : t ∈ b) (same : S sc' = S sc) :
    entryValue r S (.stmt t) sc' ≤ entryValue r S (.stmt s) sc ∧ Paid S (.stmt t) sc' (entryValue r S (.stmt s) sc) := by
  refine (fun low => ⟨low, (entryValue_le_iff.mp low).2⟩) ?_
  have := most_le.mpr ((within_iff.mp (most_le.mp (Nat.le_refl (most (S sc).root (s.flatMapDeep (withErrors r)))))).2 b hb t ht)
  have := TryPushCodings.peak_child (g := exprPotential (S sc).w) hb ht
  have := Nat.mul_le_mul_left (S sc).unit (Nat.le_trans (mem_le ht).1 (block_le hb).1)
  simp only [entryValue, valueAt, same]; omega

/-! ## The passes and the rewrite of `unchecked` -/
variable {u k : String → Nat} {p : Part}

/-- **What is asked of the charges** `u` of calls and `k` of heads at a scope. -/
structure Charged (u k : String → Nat) : Prop where
  free : ∀ f, Written f → u f = 0
  enter : ∀ f, u f ≤ k f
  callValue : 0 < u callValueName
/-- **Heads that cost what the calls do**, as at the entry rank (no bound on the other charges is used), **and the raised form**, where
`K` holds `#callValue` and no name that the passes write. -/
theorem charged (free : ∀ f, Written f → u f = 0) : (0 < u callValueName → Charged u u) ∧ ∀ (K : String → Prop) m, 0 < m →
    K callValueName → (∀ f, Written f → ¬ K f) → Charged (charge K m u) fun f => max (u f) m :=
  ⟨fun pos => ⟨free, fun _ => Nat.le_refl _, pos⟩, fun K m pos mem out => ⟨fun f w => (if_neg (out f w)).trans (free f w),
    fun f => (charge_le u f).2, by rw [charge, if_pos mem]; omega⟩⟩
/-- A rewriting that raises no expression at `R`. -/
abbrev Keeps (R : Scheme) (F : RawExpr → Except String RawExpr) : Prop :=
  ∀ a b, F a = .ok b → exprPotential R.w b ≤ exprPotential R.w a
private theorem step_within {F : RawExpr → Except String RawExpr} (keep : Keeps R F) {s out : RawStmt}
    (run : s.mapExprsM F = .ok out) (low : Within errorRoots R n s) : Within errorRoots R n out := by
  refine within_iff.mpr ⟨?_, RawStmt.mapExprsM_blocks F s out run ▸ (within_iff.mp low).2⟩
  replace low := (within_iff.mp low).1
  cases s <;> simp only [RawStmt.mapExprsM] at run
  all_goals
    repeat' (obtain ⟨_, _, next⟩ := bind_ok run; clear run; have run := next; clear next)
    cases run
  case revertErr | requireErr =>
    have := mapM_potentials R.w F keep _ _ ‹_›; try have := keep _ _ ‹_›
    simp only [errorRoots, List.forall_mem_singleton, Scheme.root, exprPotentials, exprPotential] at *; omega
  all_goals exact nofun
/-- **The passes do not raise the added charge**, narrowing included. -/
theorem prepared_within [FreshNames] {C : Contract} {Γ : ECtx} (free : ∀ f, Written f → u f = 0) {s s' : RawStmt}
    (prep : StmtDecreases.Prepared C sc Γ s s') (low : Within errorRoots (scheme u k p) n s) :
    Within errorRoots (scheme u k p) n s' := by
  obtain ⟨_, _, _, order, fn, bytes, narrow⟩ := prep
  have ⟨ho, hf, hb, hn⟩ : Keeps (scheme u k p) (RawExpr.orderNamed sc.funs) ∧ Keeps (scheme u k p) (fnPure C Γ) ∧
      Keeps (scheme u k p) (bytesPure C Γ) ∧ Keeps (scheme u k p) (narrowPure C sc.unchecked Γ) := by
    cases p with
    | leading =>
      have L := TryPushCodings.count_conditions free
      open TryPushCodings in exact ⟨orderNamed_le L _, fnPure_le L, bytesPure_le L, narrowPure_le L⟩
    | payment =>
      open PassPaymentCharges LoopPreparationPeak in
      have H : FreeWrites u := ⟨fun f w _ => free f w⟩
      exact ⟨orderNamed_keep constructors orderTerms _, fnPure_keep constructors (byteCasts H) (functionTerms H),
        bytesPure_keep constructors (byteCasts H) (byteTerms H), narrowPure_keep H _⟩
  refine step_within hn narrow ?_
  unfold bytesStmt at bytes
  obtain ⟨mid, step, finish⟩ := bind_ok bytes
  split at finish
  case h_5 => cases finish; exact step_within hb step (step_within hf fn (step_within ho order low))
  all_goals obtain ⟨_, _, ⟨⟩⟩ := bind_ok finish; exact within_iff.mpr ⟨nofun, nofun⟩

section Uncheck
attribute [local irreducible] RawExpr.uncheck
private theorem uncheck_within (keep : Keeps R RawExpr.uncheck) (m : Nat) : ∀ ss, CalleeKernel.listWeight ss = m →
    ∀ out, uncheckStmts ss = .ok out → (∀ s ∈ ss, Within errorRoots R n s) → ∀ s ∈ out, Within errorRoots R n s := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rintro (_ | ⟨s, ss⟩) rfl out run low
    · rw [uncheckStmts.eq_def] at run; cases run; exact low
    obtain ⟨head, tail⟩ := List.forall_mem_cons.mp low
    have rest {b out : List RawStmt} (run : uncheckStmts b = .ok out)
        (lt : CalleeKernel.listWeight b < CalleeKernel.stmtWeight s + CalleeKernel.listWeight ss) := ih _ lt b rfl out run
    clear ih low
    have pos := CalleeKernel.stmtWeight_pos s
    rw [uncheckStmts.eq_def] at run
    cases s <;> try cases ‹OFMode›
    all_goals first
      | (cases run; done)
      | (obtain ⟨s', step, run⟩ := bind_ok run; obtain ⟨ss', more, ⟨⟩⟩ := bind_ok run
         exact List.forall_mem_cons.mpr ⟨step_within keep step head, rest more (by omega) tail⟩)
      | (simp only [pure_bind] at run
         repeat' (obtain ⟨_, _, next⟩ := bind_ok run; clear run; have run := next; clear next)
         cases run
         refine List.forall_mem_cons.mpr ⟨within_iff.mpr ⟨nofun, ?_⟩, rest ‹uncheckStmts ss = .ok _› (by omega) tail⟩
         have deep := (within_iff.mp head).2; clear head tail keep
         simp only [CalleeKernel.stmtWeight, RawStmt.blocks, List.forall_mem_cons, List.not_mem_nil, false_implies,
           implies_true, and_true] at *
         all_goals grind)
end Uncheck
/-- **An `unchecked` block pays the added calls of its rewritten statements.** -/
theorem unchecked_paid {ss body : List RawStmt} (run : uncheckStmts ss = .ok body) (S : ElabScope → Scheme)
    (shape : S sc = scheme u k p) (same : S sc' = S sc) :
    ∀ t ∈ body, Paid S (.stmt t) sc' (entryValue r S (.stmt (.unchecked ss)) sc) := by
  rintro t ht _ ⟨⟩ e he
  have all := (within_iff.mp (most_le.mp (Nat.le_refl (most (S sc).root
    ((RawStmt.unchecked ss).flatMapDeep errorRoots))))).2 ss (.head _)
  have low := uncheck_within (shape ▸ StatementStructuralReserve.uncheck_scheme u k p) _ ss rfl body run all t ht e he
  have := Nat.mul_le_mul_left (S sc).unit (show stmtCount t ≤ stmtCount (.unchecked ss) by
    simpa [stmtCount] using uncheckStmts_loopCount ss body run ▸ (mem_le ht).1)
  simp only [same, entryValue, valueAt, most_append]; omega

/-! ## The requests of the two error statements -/
/-- No list that reads only calls, `try`, sends and the two error statements finds anything in `s`, at any depth. -/
def Quiet (s : RawStmt) : Prop := ∀ q : RawStmt → List RawExpr, (∀ t, (t matches .call .. | .tryCall .. | .send ..
  | .revertErr .. | .requireErr ..) = false → q t = []) → s.flatMapDeep q = []
/-- The statements at hand are quiet. -/
local macro "quiet" : tactic => `(tactic| (intro q none; simp [RawStmt.flatMapDeep_eq, RawStmt.blocks, none]))
theorem encoded_quiet {V : RawExpr → Prop} (h : Encoded V s) : Quiet s := by
  induction h with
  | loop _ _ ih =>
    intro q none; rw [RawStmt.flatMapDeep_eq, none _ rfl]; simpa [RawStmt.blocks] using fun t ht => ih t ht q none
  | _ => quiet
/-- **An encoder statement counts at most what its inputs do**, also where it holds source loops. -/
theorem encoded_low (free : ∀ f, Written f → u f = 0) {V : RawExpr → Prop} (low : ∀ e, V e → count u e ≤ n)
    (h : Encoded V s) : peak (count u) s ≤ n :=
  Nat.le_trans (LeadingCount.peak_le_stmtCount u s) (EncoderCodings.encoded_le (free _ (.fixed (by decide))) low h)

section Requests
variable {C : Contract} {O : RawExpr → RawExpr → Prop} {Γ : ECtx}
  {α : Type} [WellFoundedRelation α] {ρ : Call → ElabScope → α} {c : RawExpr}
/-- **The premises at a scope**: the leading scheme of charges as above, which leaving the top does not change, base
calls as above, and outputs `O` of the hoister that count at most what their source does. -/
structure Meets (O : RawExpr → RawExpr → Prop) (r : RawStmt → List RawExpr) (S : ElabScope → Scheme)
    (sc : ElabScope) (u k : String → Nat) : Prop extends Charged u k where
  base : Base r
  shape : S sc = scheme u k .leading
  top : S {sc with top := false} = S sc
  output : ∀ a b, O a b → count u b ≤ count u a
private theorem Meets.quiet (m : Meets O r S sc u k) (quiet : Quiet s) (low : peak (count u) s ≤ n) :
    entryValue r S (.stmt s) sc ≤ n := by
  have none := quiet (withErrors r) fun t h => by
    rw [withErrors, m.base t (by cases t <;> first | rfl | cases h)]; cases t <;> first | rfl | cases h
  simpa [entryValue, valueAt, none, m.shape, scheme, most] using low
/-- **A request of an expression costs at most the expression.** -/
theorem request_le (m : Meets O r S sc u k) {e : RawExpr} (q : Requests C O e i) : entryValue r S i sc ≤ count u e := by
  have low := TryPushCodings.requests_le (TryPushCodings.count_conditions m.free) m.output q
  have form : (∃ a, i = .hoist a) ∨ ∃ s, i = .stmt s ∧ Quiet s := by
    clear low; induction q with
    | call | named => exact .inl ⟨_, rfl⟩
    | operand _ _ ih => exact ih
    | generated g =>
      refine .inr ⟨_, rfl, ?_⟩
      cases g <;> rename_i hs
      case assign | opAssign => quiet
      all_goals
        simp only [powerBlock, List.mem_cons, List.not_mem_nil, or_false] at hs
        first | (rcases hs with rfl | rfl | rfl <;> quiet) | (rcases hs with rfl | rfl <;> quiet)
  rcases form with ⟨a, rfl⟩ | ⟨s, rfl, quiet⟩
  · simpa only [entryValue, valueAt, value, m.shape] using low
  · exact m.quiet quiet low
/-- What the error statements cost: at least their call, and a `revert` no more than it. -/
private theorem Meets.pays (m : Meets O r S sc u k) (f : String) (as : List RawExpr) (c : RawExpr) :
    k f + u callValueName + exprPotentials (callWeights u) as ≤ entryValue r S (.stmt (.revertErr f as)) sc ∧
    k f + 2 * u callValueName + exprPotentials (callWeights u) (c :: as) ≤
      entryValue r S (.stmt (.requireErr c f as)) sc ∧
    ∀ n, (∀ a ∈ as, count u a ≤ n) → entryValue r S (.stmt (.revertErr f as)) sc ≤ k f + u callValueName + n := by
  simp only [entryValue, valueAt, RawStmt.flatMapDeep_eq, withErrors, m.base (.revertErr f as) rfl, errorRoots,
    m.base (.requireErr c f as) rfl, RawStmt.blocks, m.shape, List.flatMap_nil, List.append_nil, List.nil_append,
    most, scheme, Scheme.root, exprPotentials, exprPotential, callWeights, peak, RawStmt.exprs, stmtCount]
  refine ⟨by omega, by omega, fun n low => ?_⟩; have := potentials_le (callWeights u) as n low
  have := most_le.mpr low; simp only [callWeights, count] at *; omega
variable [FreshNames]
/-- The three passes after the widening, on any statement. -/
private theorem rest_kept (free : ∀ f, Written f → u f = 0) {s s' : RawStmt} (run : Prepared C sc Γ s s') :
    PassCodings.Kept (count u) s s' :=
  have ⟨_, _, fn, bytes, narrow⟩ := run
  have H := TryPushCodings.count_conditions free
  ((PassCodings.mapExprsM_kept (TryPushCodings.fnPure_le H) fn).trans (PassCodings.bytesStmt_kept H bytes)).trans
    (PassCodings.mapExprsM_kept (TryPushCodings.narrowPure_le H) narrow)
/-- The passes before them: the order of named arguments and the widening. -/
private theorem widened_low (free : ∀ f, Written f → u f = 0) {s s' : RawStmt} {fs : List (Name × FunDecl)}
    (order : s.mapExprsM (RawExpr.orderNamed fs) = .ok s') (sub : ∀ a ∈ as, a ∈ s'.exprs)
    (run : StmtDecreases.Widened C Γ f as bs) (low : ∀ a ∈ s.exprs, count u a ≤ n) :
    (∀ a ∈ s'.exprs, count u a ≤ n) ∧ ∀ b ∈ bs, count u b ≤ n := by
  have keep := PassCodings.mapExprsM_kept (TryPushCodings.orderNamed_le (TryPushCodings.count_conditions free) _) order
  have ordered := most_le.mp (Nat.le_trans keep.2 (most_le.mpr low)); refine ⟨ordered, ?_⟩; replace low a ha := ordered a (sub a ha)
  unfold StmtDecreases.Widened at run; split at run
  · exact run ▸ low
  rename_i d _; replace low : ∀ z ∈ d.params.zip as, count u z.2 ≤ n := fun _ hz => low _ (List.of_mem_zip hz).2
  clear keep ordered sub; generalize d.params.zip as = zs at run low
  induction zs generalizing bs with
  | nil => cases run; exact nofun
  | cons z zs ih =>
    rw [List.mapM_cons] at run; obtain ⟨b, head, run⟩ := bind_ok run; obtain ⟨bs, tail, ⟨⟩⟩ := bind_ok run
    have : count u b ≤ count u z.2 := LoopPreparationPeak.toBytesAt_keep ⟨fun _ _ => Nat.zero_le _, fun m n e _ => by
      simp only [widenBytes, count, exprPotential, exprPotentials, callWeights, free _ (.type .uint (8 * n))]; omega⟩
      _ _ _ _ head
    exact List.forall_mem_cons.mpr ⟨Nat.le_trans this (low z (.head _)), ih tail fun y hy => low y (.tail _ hy)⟩
/-- **`require(c, f(as));`**: every comparison that it asks for, its branches included, in an order `ρ` that drops where the value does. -/
theorem requireErr_bounds {st : ECtx × Nat} (m : Meets O r S sc u k)
    (first : ∀ i sc', entryValue r S i sc' < entryValue r S (.stmt (.requireErr c f as)) sc →
      WellFoundedRelation.rel (ρ i sc') (ρ (.stmt (.requireErr c f as)) sc)) : Bounds C O ρ c f as sc st := by
  have pay := (m.pays f as c).2.1
  have args : ∀ a ∈ c :: as, count u a ≤ _ := fun _ => argument_le (callWeights u)
  generalize exprPotentials _ (c :: as) = N at pay args
  have pos := m.callValue; have enter := m.enter f
  -- what the lowered statement and its branches cost
  have route {s} (h : Lowered C sc st c f as s) : most (count u) s.exprs ≤ u f + N ∧
      ∀ b ∈ s.blocks, ∀ t ∈ b, entryValue r S (.stmt t) sc ≤ k f + u callValueName + N := by
    obtain ⟨c', as', bs, _, _, order, wide, last⟩ := h
    have ⟨own, low⟩ := widened_low m.free order (fun _ => .tail _) (StmtDecreases.widen_ok wide).1 args
    have hc := own _ (.head _)
    have evals : entryValue r S (.stmt (.eval bs)) sc ≤ N := m.quiet (by quiet) (most_le.mpr low)
    have rev : entryValue r S (.stmt .revert) sc ≤ 0 := m.quiet (by quiet) (Nat.le_refl _)
    have err := (m.pays f bs c).2.2 N low
    have call : count u (.call f bs) ≤ u f + N := Nat.add_le_add_left (potentials_le _ _ _ low) _
    rcases last with ⟨_, rfl⟩ | ⟨_, total, _, _, _, rfl⟩
    · exact ⟨by simp only [RawStmt.exprs, most]; omega, nofun⟩
    · unfold RawStmt.requireWith
      repeat' split
      all_goals
        refine ⟨by simp only [RawStmt.exprs, most]; omega, ?_⟩
        simp only [RawStmt.blocks, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_and]; try omega
  have own {s s'} (h : Lowered C sc st c f as s) (prep : Prepared C sc st.1 s s') : ∀ a ∈ s'.exprs, count u a ≤ u f + N :=
    most_le.mp (Nat.le_trans (rest_kept m.free prep).2 (route h).1)
  have lower {t} (low : entryValue r S (.stmt t) sc ≤ k f + u callValueName + N) :
      WellFoundedRelation.rel (ρ (.stmt t) {sc with top := false}) (ρ (.stmt (.requireErr c f as)) sc) :=
    first _ _ (by simp only [entryValue, valueAt, m.top] at low pay ⊢; omega)
  have reason {e} (low : count u e ≤ u f + N) := lower (t := .revertReason e) (Nat.le_trans
    (m.quiet (by quiet) (most_le.mpr (List.forall_mem_singleton.mpr low))) (by omega))
  constructor
  case hoist => intro s s' a i h prep ha q; have := request_le m q; have := own h prep a ha; exact first _ _ (by omega)
  case branch =>
    intro s c' yes no t h prep ht
    have deep := (route h).2; rw [← (rest_kept m.free prep).1] at deep
    exact lower (ht.elim (deep _ (.head _) t) (deep _ (.tail _ (.head _)) t))
  case literal => intro s c' e h prep _; exact reason (own h prep _ (.tail _ (.head _)))
  case holder =>
    intro s c' e v x h prep _ o
    have := Nat.le_trans (m.output _ _ o) (own h prep _ (.tail _ (.head _)))
    have : entryValue r S (.stmt (StmtDecreases.holder "string" x v)) sc ≤ u f + N :=
      m.quiet (by unfold StmtDecreases.holder; quiet) (most_le.mpr (List.forall_mem_singleton.mpr this))
    exact first _ _ (by omega)
  case read => intro s c' e x h prep _; exact reason (Nat.zero_le _)
private theorem prepared_low (free : ∀ f, Written f → u f = 0) (run : StmtDecreases.ErrorArgs C sc Γ f as bs)
    (low : ∀ a ∈ as, count u a ≤ n) : ∀ b ∈ bs, count u b ≤ n :=
  have ⟨_, _, _, _, order, wide, fn, bytes, narrow⟩ := run
  most_le.mp (Nat.le_trans (rest_kept free ⟨_, _, fn, bytes, narrow⟩).2
    (most_le.mpr (widened_low free order (fun _ h => h) wide low).2))
/-- The operands that reach the encoder cost at most the arguments of the statement. -/
private theorem operands_low {K : DecodeKnot C} (m : Meets O r S sc u k) (out : OutputsWithin O K)
    (low : ∀ b ∈ bs, count u b ≤ n) {sig values marks st memo}
    (ready : EncodingReady C K f bs sc sig values marks st memo) : ∀ v ∈ values, count u v ≤ n := by
  obtain ⟨_, _, _, _, _, _, _, _, _, eager, _⟩ := ready.prefixRun
  have step types : Obs (eagerArgsWith C (callBodyRec C K).hoist bs false types) (∀ v ∈ ·.2, count u v ≤ n) := by
    unfold eagerArgsWith
    refine obs_bind (HoistBuiltinDecreases.obs_forIn (I := (∀ v ∈ ·.2, count u v ≤ n)) _ _ nofun ?_) fun _ h => obs_pure h
    rintro ⟨a, j⟩ ha s hs
    refine obs_bind (P := (count u ·.2 ≤ n)) (fun _ st m₀ v st' m₁ run => Nat.le_trans (m.output _ _
      (out a _ v ⟨st, m₀, st', m₁, run⟩)) (low a (List.fst_mem_of_mem_zipIdx ha))) fun q hq => ?_
    simp only [Bool.false_and, Bool.false_eq_true, if_false]
    refine obs_bind (P := fun _ => True) (fun _ _ _ _ _ _ _ => trivial) fun _ _ =>
      obs_bind (forceArg_potential_bound (callWeights u) rfl C _ _) fun v hv => obs_pure ?_
    rintro _ (⟨⟨⟩⟩ | ⟨⟨⟩⟩)
    exact List.forall_mem_append.mpr ⟨hs, List.forall_mem_singleton.mpr (Nat.le_trans hv hq)⟩
  exact step _ _ _ _ _ _ _ eager
/-- **`revert f(as);`**: every comparison that the statement asks for, the encoder statements with source loops
included, in an order `ρ` that drops where the new value at a leading scheme does. -/
theorem revertErr_bounds [DecidableRel (WellFoundedRelation.rel (α := α))]
    (out : OutputsWithin O (knotWith (ElabV3.weightedRank C ρ) C)) (m : ∀ sc, ∃ u k, Meets O r S sc u k)
    (first : ∀ i j sc sc', entryValue r S i sc' < entryValue r S j sc → WellFoundedRelation.rel (ρ i sc') (ρ j sc)) :
    RevertErrorBounds C O ρ := by
  have drop {f as sc u k i} (m : Meets O r S sc u k) (low : entryValue r S i sc ≤ exprPotentials (callWeights u) as) :
      WellFoundedRelation.rel (ρ i sc) (ρ (.stmt (.revertErr f as)) sc) := by
    have := (m.pays f as (.num 0)).1; have := m.callValue; exact first _ _ _ _ (by omega)
  have args {u as} : ∀ a ∈ as, count u a ≤ exprPotentials (callWeights u) as := fun _ => argument_le _
  constructor
  case argument =>
    intro f as bs sc Γ run a ha i q; obtain ⟨u, k, m⟩ := m sc
    exact drop m (Nat.le_trans (request_le m q) (prepared_low m.free run args a ha))
  case encode =>
    intro f as bs sc Γ run sig values marks st memo ready site s sc' st' memo' reached
    obtain ⟨u, k, m⟩ := m sc
    obtain ⟨rfl, enc⟩ := (standard_covered (V := (count u · ≤ exprPotentials (callWeights u) as)) false _ _ _
      (operands_low m out (prepared_low m.free run args) ready) (fun _ eq => by cases eq; exact Nat.zero_le _)
      _ sc _ _).1 _ _ _ _ _ reached
    exact .right _ (drop m (m.quiet (encoded_quiet enc) (encoded_low m.free (fun _ h => h) enc)))
  case memory =>
    intro f as bs sc Γ run sig values marks st memo ready Q b st' memo' coded _ tag s sc' _ _ reached
    obtain ⟨u, k, m⟩ := m sc; obtain ⟨x, rfl⟩ := ElabControlProof.encode_result_name C _ true false _ _ _ sc _ _ _ _ _ coded
    obtain ⟨rfl, enc⟩ := (bytes_shape (V := (· = .name x)) rfl _ sc _ _).1 _ _ _ _ _ reached
    exact .right _ (drop m (m.quiet (encoded_quiet enc) (encoded_low m.free (fun _ eq => by cases eq; exact Nat.zero_le _) enc)))
end Requests

/-! ## The statements that a dispatch writes -/
/-- A chain of tests holds no error statement if what it guards holds none. -/
theorem chain_none {tag : RawExpr} {fail : RawStmt} {body : String → RawStmt}
    (own : ∀ g, (body g).flatMapDeep errorRoots = []) (last : fail = .revert ∨ fail = panicRevert)
    (cands : List (String × Nat)) : RawStmt.flatMapDeep errorRoots (cands.foldr
      (fun (g, t) rest => .ite (.binop .eqB tag (.num t)) [body g] [rest]) fail) = [] := by
  induction cands with
  | nil => rcases last with rfl | rfl <;> simp [RawStmt.flatMapDeep, errorRoots, panicRevert]
  | cons _ _ ih => simp [RawStmt.flatMapDeep, errorRoots, own, ih]
/-- **No statement that a dispatch writes holds an error statement**: captures and declarations, a candidate call, the chains
of a memory and of a tuple dispatch, an external call and a selector chain. Any parent pays for them (`paid_of_none`). -/
theorem dispatch_none [FreshNames] :
    (∀ E s, Capture E s → s.flatMapDeep errorRoots = []) ∧
    (∀ T y e, (RawStmt.decl T y e).flatMapDeep errorRoots = [] ∧
      (RawStmt.declMemory T y e).flatMapDeep errorRoots = []) ∧
    (∀ res as g, (candidateCall res as g).flatMapDeep errorRoots = []) ∧
    (∀ tag dst as fail ts (cands : List (String × Nat)), fail = .revert ∨ fail = panicRevert →
      (CallArm.memoryChain tag dst as fail cands).flatMapDeep errorRoots = [] ∧
      RawStmt.flatMapDeep errorRoots (cands.foldr (fun (g, t) rest => .ite (.binop .eqB tag (.num t))
        [.tupleAssign ts (.call g as)] [rest]) fail) = []) ∧
    (∀ e g as s, GeneratedExtCall e g as s → s.flatMapDeep errorRoots = []) ∧
    ∀ e sl as m s, SelectorChain e sl as m s → s.flatMapDeep errorRoots = [] := by
  have ext {e g as s} (h : GeneratedExtCall e g as s) : s.flatMapDeep errorRoots = [] := by
    cases h <;> simp [RawStmt.flatMapDeep, errorRoots]
  refine ⟨?_, ?_, ?_, fun _ dst as _ ts cands h => ⟨chain_none (body := fun g => .assign (.name dst) (.call g as))
    (fun _ => ?_) h cands, chain_none (body := fun g => .tupleAssign ts (.call g as)) (fun _ => ?_) h cands⟩,
    fun _ _ _ _ => ext, fun _ _ _ _ _ h => ?_⟩
  · rintro _ _ ⟨_, _, _, _, rfl | rfl | rfl⟩ <;> simp [RawStmt.flatMapDeep, errorRoots]
  · intros; simp [RawStmt.flatMapDeep, errorRoots]
  · rintro (_ | _) as g <;> simp [candidateCall, RawStmt.flatMapDeep, errorRoots]
  iterate 2 simp [RawStmt.flatMapDeep, errorRoots]
  · induction h with
    | other x => exact ext x
    | test _ _ _ x ih => simp [RawStmt.flatMapDeep, errorRoots, ext x, ih]

/-! ## The rise at `revert f(as);` without the added calls -/
/-- **An encoder statement rises above `revert f(as);` at the value at `r`** exactly when its expressions and loops cost more than `as`. -/
theorem revert_rises_iff (base : Base r) {V : RawExpr → Prop} (enc : Encoded V t) :
    valueAt r S (.stmt (.revertErr f as)) sc = exprPotentials (S sc).w as ∧
    (valueAt r S (.stmt (.revertErr f as)) sc < valueAt r S (.stmt t) sc ↔ exprPotentials (S sc).w as <
      peak (exprPotential (S sc).w) t + (S sc).unit * stmtCount t) := by
  have none : (RawStmt.revertErr f as).flatMapDeep r = [] := by rw [RawStmt.flatMapDeep_eq, base _ rfl]; rfl
  have args : most (exprPotential (S sc).w) as = exprPotentials (S sc).w as := by
    clear none; induction as <;> simp_all [exprPotentials, most]
  simp [valueAt, encoded_quiet enc r fun t h => base t (by cases t <;> first | rfl | cases h), none, most,
    peak, RawStmt.exprs, stmtCount, args]
/-- **It occurs at every charge `c` of calls and `h` of heads**, so also where a head costs what its call
does: on arguments that cost nothing, such as names, a request with a source loop rises in the
payment, and the leading part, zero at the statement, cannot drop. -/
theorem revert_unpaid {c h : ElabScope → String → Nat} (base : Base r) {V : RawExpr → Prop} (enc : Encoded V t)
    (loop : 0 < stmtCount t) (free : ∀ p, exprPotentials (scheme (c sc) (h sc) p).w as = 0) :
    let S p sc := scheme (c sc) (h sc) p
    valueAt r (S .leading) (.stmt (.revertErr f as)) sc = 0 ∧
      valueAt r (S .payment) (.stmt (.revertErr f as)) sc < valueAt r (S .payment) (.stmt t) sc :=
  ⟨(revert_rises_iff base enc).1.trans (free _), (revert_rises_iff base enc).2.mpr (by
    rw [free, show (scheme (c sc) (h sc) .payment).unit = 1 from rfl]; omega)⟩
/-- **The repair at a scheme.** A call of `f` alone gives no drop exactly where its head is free; around `#callValue` it always does. -/
theorem error_call (pos : 0 < u callValueName) :
    ((scheme u k p).root (.call f as) = exprPotentials (scheme u k p).w as ↔ k f = 0) ∧
    exprPotentials (scheme u k p).w as < (scheme u k p).root (.call f [.call callValueName as]) := by
  cases p <;> simp only [scheme, Scheme.root, exprPotentials, exprPotential, SlicePayment.withCalls, callWeights] <;> omega
private def rows : RefTy := .array (.ref (.array (.prim .uint)))
private def rowsErr : Contract := { vars := [], errors := [("E", { params := [("a", .ref rows)], body := [] })] }
private def unroll : Nat → DecodeKnot rowsErr
  | 0, _ => throw "end" | n + 1, i => knotF rowsErr (unroll n) i
-- Production requests a statement with a source loop at `revert E(a);` for `error E(uint[][] a)`.
#guard knotF rowsErr (fun i => if (match i with | .stmt s => stmtCount s | _ => 0) = 0 then unroll 5 i
  else throw "loop") (.stmt (.revertErr "E" [.name "a"])) { funs := [], top := false, retainFailureData := true }
  ([("a", .mem rows)], 1) {} matches .error "loop"

/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementValue.base_roots' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms base_roots
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementValue.entryValue_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms entryValue_eq
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementValue.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms transfer
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementValue.nested' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms nested
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementValue.charged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms charged
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementValue.prepared_within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms prepared_within
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementValue.unchecked_paid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms unchecked_paid
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementValue.requireErr_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms requireErr_bounds
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementValue.revertErr_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms revertErr_bounds
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementValue.dispatch_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms dispatch_none
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementValue.revert_unpaid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms revert_unpaid
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementValue.error_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms error_call
end Solidity.ElabKnotLaws.RankClosed.EntryStatementValue

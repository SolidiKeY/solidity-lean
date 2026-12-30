import Solidity.Correctness.Elab.KnotStable.HoistBuiltinDecreases.EncoderStatements
import Solidity.Correctness.Elab.KnotStable.RankClosed.DispatchReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementRequireErrorGeneralOrder
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementRevertErrorGeneralOrder

/-! HEADER -/
namespace Solidity.ElabKnotLaws.RankClosed.EntryStatementValue
open Semantics ElabV2 ElabV3 ElabAgree DispatchReserve
open ElabAgree.CallDispatchConditional CallArm
open ElabAgree.HoistCallTailDecreases (Requests powerBlock)
open ElabAgree.HoistBuiltinDecreases (Encoded Word OutputsWithin)
open ElabAgree.HoistBuiltinDecreases.EncoderStatements (standard_covered bytes_shape)
open ElabAgree.HoistEncodeConditional (EncodingM)
open ElabControlProof (Obs obs_pure obs_bind)
open LoopCodings (most peak most_le peak_le)
open ElabLoopMeasure (stmtCount)
open TryPushCodings (Written)
open StmtDecreases (bind_ok Lowers LoopPrepared)
open StatementRevertErrorGeneralOrder (EncodingReady RevertErrorBounds)

/-! ## The value -/

/-- `DispatchReserve.value` with the calls that a statement pays for read off by `r`. -/
def valueAt (r : RawStmt → List RawExpr) (S : ElabScope → Scheme) : Call → ElabScope → Nat
  | .stmt s, sc => max (peak (exprPotential (S sc).w) s) (most (S sc).root (s.flatMapDeep r)) +
      (S sc).unit * stmtCount s
  | i, sc => value S i sc

/-- **The added calls.** `revert f(as);` pays for `f` around a call of `#callValue` on `as`, and
`require(c, f(as));` for that at one more call of `#callValue`, on `c` and `as`. -/
def errorRoots : RawStmt → List RawExpr
  | .revertErr f as => [.call f [.call callValueName as]]
  | .requireErr c f as => [.call f [.call callValueName [.call callValueName (c :: as)]]]
  | _ => []

/-- The base calls `r` and the added ones. -/
def withErrors (r : RawStmt → List RawExpr) (s : RawStmt) : List RawExpr := r s ++ errorRoots s

/-- **The statement value of the common rank**, over the base calls `r`, at any scheme. -/
abbrev entryValue (r : RawStmt → List RawExpr) : (ElabScope → Scheme) → Call → ElabScope → Nat :=
  valueAt (withErrors r)

/-- **What is asked of the base calls `r`**: only calls, `try` and sends have one. Nothing is asked
about nested blocks, as `valueAt` reads `r` at each nested statement by itself. -/
def Base (r : RawStmt → List RawExpr) : Prop :=
  ∀ s, (s matches .call .. | .tryCall .. | .send ..) = false → r s = []

/-- **The landed roots meet the condition**, also with a list of further calls at calls, `try` and
sends, such as one for self calls. -/
theorem base_append {extra : RawStmt → List RawExpr} (plain : Base extra) :
    Base fun s => roots s ++ extra s := fun s h => by
  dsimp only; rw [plain s h]; cases s <;> first | rfl | cases h
theorem base_roots : Base roots := by simpa using base_append (extra := fun _ => []) fun _ _ => rfl

variable {r : RawStmt → List RawExpr} {R : Scheme} {S : ElabScope → Scheme} {n : Nat}
  {i j : Call} {sc sc' : ElabScope} {s t : RawStmt} {f : String} {as bs : List RawExpr}

/-- At the landed roots this is the landed value. -/
theorem valueAt_roots : valueAt roots S = value S := by funext i sc; cases i <;> rfl

/-- A bound on the calls that `q` reads off a statement, at any depth. -/
def Within (q : RawStmt → List RawExpr) (R : Scheme) (n : Nat) (s : RawStmt) : Prop :=
  ∀ e ∈ s.flatMapDeep q, R.root e ≤ n

private theorem within_iff {q : RawStmt → List RawExpr} : Within q R n s ↔
    (∀ e ∈ q s, R.root e ≤ n) ∧ ∀ b ∈ s.blocks, ∀ t ∈ b, Within q R n t := by
  unfold Within; rw [RawStmt.flatMapDeep_eq]
  simp only [List.mem_append, List.mem_flatMap]; grind

private theorem within_append {q q' : RawStmt → List RawExpr} (s : RawStmt) :
    Within (fun s => q s ++ q' s) R n s ↔ Within q R n s ∧ Within q' R n s := by
  generalize hk : CalleeKernel.stmtWeight s = k
  induction k using Nat.strongRecOn generalizing s with
  | ind k ih =>
    have step b (hb : b ∈ s.blocks) t (ht : t ∈ b) := ih _ (by
      have := (mem_le ht).2.2; have := (block_le hb).2.2; omega) t rfl
    rw [within_iff, within_iff (q := q), within_iff (q := q')]
    simp only [List.forall_mem_append]; grind

private theorem most_append (s : RawStmt) : most R.root (s.flatMapDeep (withErrors r)) =
    max (most R.root (s.flatMapDeep r)) (most R.root (s.flatMapDeep errorRoots)) := by
  have := fun m => within_append (q := r) (q' := errorRoots) (R := R) (n := m) s
  simp only [Within, ← most_le] at this
  change ∀ m, most _ (s.flatMapDeep (withErrors r)) ≤ m ↔ _ at this
  have low := (this _).mp (Nat.le_refl _)
  have := (this (max (most R.root (s.flatMapDeep r)) (most R.root (s.flatMapDeep errorRoots)))).mpr
    ⟨Nat.le_max_left _ _, Nat.le_max_right _ _⟩
  omega

/-- **The parent `n` pays** each added call of the child, with the child's source loops. A child
without an error statement is paid by any `n` (`paid_of_none`). -/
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
      · have := h e (.head _)
        have := bound.mpr fun x hx => Nat.le_sub_of_add_le (h x hx); omega
  | _ => exact ⟨fun h => ⟨h, nofun⟩, (·.1)⟩

theorem paid_of_none (none : ∀ s, i = .stmt s → s.flatMapDeep errorRoots = []) : Paid S i sc n :=
  fun s eq e he => by rw [none s eq] at he; cases he

/-- **The new value is never smaller** than the value at `r`. -/
theorem valueAt_le (i : Call) (sc : ElabScope) : valueAt r S i sc ≤ entryValue r S i sc :=
  (entryValue_le_iff.mp (Nat.le_refl _)).1

/-- **It is the value at `r`** on hoists, `.callRet` entries and statements without an error
statement at any depth. -/
theorem entryValue_eq (none : ∀ s, i = .stmt s → s.flatMapDeep errorRoots = []) :
    entryValue r S i sc = valueAt r S i sc :=
  Nat.le_antisymm (entryValue_le_iff.mpr ⟨Nat.le_refl _, paid_of_none none⟩) (valueAt_le i sc)

/-! ## Transfer from the value at `r` -/

/-- **Transfer.** A comparison at the value at `r` holds at the new value if the parent pays the
added calls of the child: `≤` as it is, and `<` if it pays them with one to spare. -/
theorem transfer : (Paid S i sc' (entryValue r S j sc) → valueAt r S i sc' ≤ valueAt r S j sc →
      entryValue r S i sc' ≤ entryValue r S j sc) ∧
    (∀ m, m < entryValue r S j sc → Paid S i sc' m → valueAt r S i sc' < valueAt r S j sc →
      entryValue r S i sc' < entryValue r S j sc) := by
  have up := valueAt_le (r := r) (S := S) j sc
  refine ⟨fun paid low => entryValue_le_iff.mpr ⟨Nat.le_trans low up, paid⟩, fun m lt paid low => ?_⟩
  have : entryValue r S i sc' ≤ entryValue r S j sc - 1 := entryValue_le_iff.mpr
    ⟨by omega, fun s eq e he => by have := paid s eq e he; omega⟩
  omega

/-- **Nested statements**: a child in a block does not rise, where both scopes have the same scheme,
so the parent pays its added calls. -/
theorem nested {b : List RawStmt} (hb : b ∈ s.blocks) (ht : t ∈ b) (same : S sc' = S sc) :
    entryValue r S (.stmt t) sc' ≤ entryValue r S (.stmt s) sc ∧
      Paid S (.stmt t) sc' (entryValue r S (.stmt s) sc) := by
  have low : entryValue r S (.stmt t) sc' ≤ entryValue r S (.stmt s) sc := by
    simp only [entryValue, valueAt, same]
    refine Nat.add_le_add (Nat.max_le.mpr ⟨Nat.le_trans (TryPushCodings.peak_child hb ht)
      (Nat.le_max_left _ _), Nat.le_trans (most_le.mpr ?_) (Nat.le_max_right _ _)⟩)
      (Nat.mul_le_mul_left _ (Nat.le_trans (mem_le ht).1 (block_le hb).1))
    exact (within_iff.mp (most_le.mp (Nat.le_refl (most _ (s.flatMapDeep _))))).2 b hb t ht
  exact ⟨low, (entryValue_le_iff.mp low).2⟩

/-! ## The passes and the rewrite of `unchecked` -/

variable {c h : ElabScope → String → Nat} {u k : String → Nat} {p : Part}

/-- **What is asked of the charges** `u` of calls and `k` of heads at a scope: the names that the
passes write are free, a head costs at least its call, and a call of `#callValue` is charged. -/
structure Charged (u k : String → Nat) : Prop where
  free : ∀ f, Written f → u f = 0
  enter : ∀ f, u f ≤ k f
  callValue : 0 < u callValueName

/-- **A scheme whose heads cost what the calls do**, as at the entry rank, with `#callValue` at a
positive reserve. No bound on the other charges is used. -/
theorem charged_entry (free : ∀ f, Written f → u f = 0) (callValue : 0 < u callValueName) :
    Charged u u := ⟨free, fun _ => Nat.le_refl _, callValue⟩

/-- **The raised form**, where `K` holds `#callValue` and no name that the passes write. -/
theorem charged_raised {K : String → Prop} {m : Nat} (pos : 0 < m) (mem : K callValueName)
    (out : ∀ f, Written f → ¬ K f) (free : ∀ f, Written f → u f = 0) :
    Charged (charge K m u) fun f => max (u f) m where
  free f w := (if_neg (out f w)).trans (free f w)
  enter f := (charge_le u f).2
  callValue := by rw [charge, if_pos mem]; omega

/-- A rewriting that raises no expression at `R`. -/
abbrev Keeps (R : Scheme) (F : RawExpr → Except String RawExpr) : Prop :=
  ∀ a b, F a = .ok b → exprPotential R.w b ≤ exprPotential R.w a

private theorem own_step {F : RawExpr → Except String RawExpr} (keep : Keeps R F)
    {s out : RawStmt} (run : s.mapExprsM F = .ok out) (low : ∀ e ∈ errorRoots s, R.root e ≤ n) :
    ∀ e ∈ errorRoots out, R.root e ≤ n := by
  cases s <;> simp only [RawStmt.mapExprsM] at run
  all_goals
    repeat' (obtain ⟨_, _, next⟩ := bind_ok run; clear run; have run := next; clear next)
    cases run
  case revertErr _ as bs run =>
    have := mapM_potentials R.w F keep as bs run
    simp only [errorRoots, List.forall_mem_singleton, Scheme.root, exprPotentials, exprPotential] at *
    omega
  case requireErr c _ as c' hc bs run =>
    have := mapM_potentials R.w F keep as bs run; have := keep c c' hc
    simp only [errorRoots, List.forall_mem_singleton, Scheme.root, exprPotentials, exprPotential] at *
    omega
  all_goals exact nofun

private theorem step_within {F : RawExpr → Except String RawExpr} (keep : Keeps R F)
    {s out : RawStmt} (run : s.mapExprsM F = .ok out) (low : Within errorRoots R n s) :
    Within errorRoots R n out :=
  have ⟨own, deep⟩ := within_iff.mp low
  within_iff.mpr ⟨own_step keep run own, RawStmt.mapExprsM_blocks F s out run ▸ deep⟩

section Passes
variable [FreshNames] {C : Contract} {Γ : ECtx}

/-- The passes and the conversion to bytes raise no expression, in either part. -/
private theorem passes (free : ∀ f, Written f → u f = 0) (funs : List (Name × FunDecl))
    (unc : Bool) : Keeps (scheme u k p) (RawExpr.orderNamed funs) ∧
      Keeps (scheme u k p) (fnPure C Γ) ∧ Keeps (scheme u k p) (bytesPure C Γ) ∧
      Keeps (scheme u k p) (narrowPure C unc Γ) ∧
      ∀ w o, Keeps (scheme u k p) (toBytesAt? C Γ w o) := by
  cases p with
  | leading =>
    have L := TryPushCodings.count_conditions free
    refine ⟨TryPushCodings.orderNamed_le L funs, TryPushCodings.fnPure_le L,
      TryPushCodings.bytesPure_le L, TryPushCodings.narrowPure_le L, fun w o a b run =>
        LoopPreparationPeak.toBytesAt_keep ⟨fun _ _ => Nat.zero_le _, fun m n e _ => ?_⟩ w o a b run⟩
    simp only [widenBytes, scheme, exprPotential, exprPotentials, OutputCodings.callWeights,
      free _ (.type .uint (8 * n))]
    omega
  | payment =>
    open PassPaymentCharges LoopPreparationPeak in
    have H : FreeWrites u := ⟨fun f w _ => free f w⟩
    exact ⟨orderNamed_keep constructors orderTerms funs,
      fnPure_keep constructors (byteCasts H) (functionTerms H),
      bytesPure_keep constructors (byteCasts H) (byteTerms H), narrowPure_keep H unc,
      toBytesAt_keep (byteCasts H)⟩

private theorem bytes_within (free : ∀ f, Written f → u f = 0) {s out : RawStmt}
    (run : bytesStmt C Γ s = .ok out) (low : Within errorRoots (scheme u k p) n s) :
    Within errorRoots (scheme u k p) n out := by
  unfold bytesStmt at run
  obtain ⟨mid, step, finish⟩ := bind_ok run
  have low := step_within (passes free [] false).2.2.1 step low
  split at finish
  case h_5 => cases finish; exact low
  all_goals
    obtain ⟨_, _, finish⟩ := bind_ok finish; cases finish
    exact within_iff.mpr ⟨nofun, nofun⟩

/-- **The passes do not raise the added charge**, narrowing included. -/
theorem prepared_within (free : ∀ f, Written f → u f = 0) {s s' : RawStmt}
    (prep : StmtDecreases.Prepared C sc Γ s s') (low : Within errorRoots (scheme u k p) n s) :
    Within errorRoots (scheme u k p) n s' := by
  obtain ⟨_, _, _, order, fn, bytes, narrow⟩ := prep
  have keep := passes (C := C) (Γ := Γ) (k := k) (p := p) free sc.funs sc.unchecked
  exact step_within keep.2.2.2.1 narrow (bytes_within free bytes
    (step_within keep.2.1 fn (step_within keep.1 order low)))
end Passes

private theorem uncheck_low : Keeps (scheme u k p) RawExpr.uncheck := by
  intro e out run
  cases p with
  | payment => exact LoopPaymentCharges.uncheck_cost e out run
  | leading =>
    refine mapM_potential _ _ (fun a b hab => ?_) e out run
    obtain ⟨mid, hm, hab⟩ := bind_ok hab
    have := UncheckedNegationEntryV2.foldConst_output_potential
      (OutputCodings.callWeights u) rfl rfl a mid hm
    cases mid <;> simp only [] at hab <;> cases hab <;> exact this

section Uncheck
attribute [local irreducible] RawExpr.uncheck
private theorem uncheck_within (keep : Keeps R RawExpr.uncheck) (m : Nat) :
    ∀ ss, CalleeKernel.listWeight ss = m → ∀ out, uncheckStmts ss = .ok out →
      (∀ s ∈ ss, Within errorRoots R n s) → ∀ s ∈ out, Within errorRoots R n s := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rintro (_ | ⟨s, ss⟩) rfl out run low
    · rw [uncheckStmts.eq_def] at run; cases run; exact low
    obtain ⟨head, tail⟩ := List.forall_mem_cons.mp low
    have rest {b out : List RawStmt} (run : uncheckStmts b = .ok out)
        (lt : CalleeKernel.listWeight b < CalleeKernel.stmtWeight s + CalleeKernel.listWeight ss) :
        (∀ t ∈ b, Within errorRoots R n t) → ∀ t ∈ out, Within errorRoots R n t :=
      ih _ lt b rfl out run
    clear ih low
    have pos := CalleeKernel.stmtWeight_pos s
    rw [uncheckStmts.eq_def] at run
    cases s <;> try cases ‹OFMode›
    all_goals first
      | (cases run; done)
      | (obtain ⟨s', step, run⟩ := bind_ok run
         obtain ⟨ss', more, run⟩ := bind_ok run; cases run
         exact List.forall_mem_cons.mpr ⟨step_within keep step head, rest more (by omega) tail⟩)
      | (simp only [pure_bind] at run
         repeat' (obtain ⟨_, _, next⟩ := bind_ok run; clear run; have run := next; clear next)
         cases run
         refine List.forall_mem_cons.mpr ⟨within_iff.mpr ⟨nofun, ?_⟩,
           rest ‹uncheckStmts ss = .ok _› (by omega) tail⟩
         have deep := (within_iff.mp head).2
         clear head tail keep
         simp only [CalleeKernel.stmtWeight, RawStmt.blocks, List.forall_mem_cons,
           List.not_mem_nil, false_implies, implies_true, and_true] at *
         all_goals grind)
end Uncheck

/-- **The rewrite of `unchecked` does not raise the new value**, if it does not raise the value at
`r`: the block pays the added calls of its rewritten statements. -/
theorem unchecked_paid {ss body : List RawStmt} (run : uncheckStmts ss = .ok body)
    (S : ElabScope → Scheme) (shape : S sc = scheme u k p) (same : S sc' = S sc) :
    ∀ t ∈ body, Paid S (.stmt t) sc' (entryValue r S (.stmt (.unchecked ss)) sc) := by
  intro t ht _ eq e he
  cases eq
  have all := most_le.mp (Nat.le_refl (most (S sc).root
    ((RawStmt.unchecked ss).flatMapDeep (withErrors r))))
  have low := uncheck_within (n := most (S sc).root
    ((RawStmt.unchecked ss).flatMapDeep (withErrors r))) (uncheck_low (u := u) (k := k) (p := p))
    _ ss rfl body run (shape ▸ (within_iff.mp ((within_append _).mp all).2).2 ss (.head _)) t ht e he
  rw [same]
  refine Nat.add_le_add (Nat.le_trans (shape ▸ low) (Nat.le_max_right _ _)) (Nat.mul_le_mul_left _ ?_)
  have := (mem_le ht).1
  rw [uncheckStmts_loopCount ss body run] at this
  simpa [stmtCount] using this

/-! ## The requests of the two error statements -/

/-- No list that reads only calls, `try`, sends and the two error statements finds anything in `s`,
at any depth. -/
def Quiet (s : RawStmt) : Prop := ∀ q : RawStmt → List RawExpr,
  (∀ t, (t matches .call .. | .tryCall .. | .send .. | .revertErr .. | .requireErr ..) = false →
    q t = []) → s.flatMapDeep q = []

/-- A quiet statement costs its expressions and its source loops: it has no added call. -/
theorem quiet_value (base : Base r) (quiet : Quiet s) : entryValue r S (.stmt s) sc =
    peak (exprPotential (S sc).w) s + (S sc).unit * stmtCount s := by
  simp only [entryValue, valueAt]
  rw [quiet (withErrors r) fun t h => by
    rw [withErrors, base t (by cases t <;> first | rfl | cases h)]
    cases t <;> first | rfl | cases h]
  rw [LoopCodings.most, Nat.max_zero]

theorem most_args (w : ExprWeights) (es : List RawExpr) :
    most (exprPotential w) es = exprPotentials w es := by
  induction es <;> simp_all [exprPotentials, most]

/-- The statements at hand are quiet. -/
local macro "quiet" : tactic => `(tactic| (intro q none; simp [RawStmt.flatMapDeep_eq, RawStmt.blocks, none]))

theorem encoded_quiet {V : RawExpr → Prop} (h : Encoded V s) : Quiet s := by
  induction h with
  | loop _ _ ih =>
    intro q none
    rw [RawStmt.flatMapDeep_eq, none _ rfl]
    simpa [RawStmt.blocks] using fun t ht => ih t ht q none
  | _ => quiet

/-- **An encoder statement costs at most its inputs**, apart from its source loops. -/
theorem encoded_peak {V : RawExpr → Prop} (byte : u "uint8" = 0)
    (low : ∀ e, V e → exprPotential (scheme u k p).w e ≤ n) (h : Encoded V s) :
    peak (exprPotential (scheme u k p).w) s ≤ n := by
  have word {W : RawExpr → Prop} (low : ∀ e, W e → exprPotential (scheme u k p).w e ≤ n)
      {e : RawExpr} (h : Word W e) : exprPotential (scheme u k p).w e ≤ n := by
    have L := scheme_light u k p
    induction h with
    | input h => exact low _ h
    | @arith op a b plain _ _ iha ihb =>
      have := L.binary op (by rintro rfl; cases plain)
      simp only [exprPotential, this]; omega
    | _ => cases p <;> simp only [scheme, SlicePayment.withCalls, LoopPayment.hoistWeights,
        OutputCodings.callWeights, exprPotential] at * <;> omega
  induction h with
  | word _ _ a h =>
    have := word low h
    cases a <;> cases p <;> simp only [AbiKind.word, scheme, SlicePayment.withCalls,
      LoopPayment.hoistWeights, OutputCodings.callWeights, exprPotential, peak, most, RawStmt.exprs,
      Option.toList] at * <;> omega
  | memory _ _ h => simpa [peak, most, RawStmt.exprs] using word low h
  | assign h h' => simpa [peak, most, RawStmt.exprs, Nat.max_le] using ⟨word low h, word low h'⟩
  | byte m h h' =>
    have := word low h; have := word (fun _ h => h.elim) h'
    cases p <;> simp only [scheme, SlicePayment.withCalls, LoopPayment.hoistWeights, byte,
      OutputCodings.callWeights, exprPotential, exprPotentials, peak, most, RawStmt.exprs] at * <;> omega
  | loop h _ ih =>
    exact peak_le.mpr ⟨by simpa [RawStmt.exprs, RawLoopSpec.exprs] using word low h, by
      simpa [RawStmt.blocks, LoopCodings.peaks_le] using ih⟩

section Bounds
variable [FreshNames] {C : Contract} {O : RawExpr → RawExpr → Prop} {Γ : ECtx}

/-- **The premises at a scope**: a scheme with these charges, that leaving the top does not change,
base calls as above, and outputs of the hoister that cost at most their source. -/
structure Meets (O : RawExpr → RawExpr → Prop) (r : RawStmt → List RawExpr) (S : ElabScope → Scheme)
    (sc : ElabScope) (u k : String → Nat) (p : Part) : Prop extends Charged u k where
  base : Base r
  shape : S sc = scheme u k p
  top : S {sc with top := false} = S sc
  output : ∀ a b, O a b → exprPotential (scheme u k p).w b ≤ exprPotential (scheme u k p).w a

/-- **A request of an expression costs at most the expression**, in both parts. -/
theorem request_le (m : Meets O r S sc u k p) {e : RawExpr} (q : Requests C O e i) :
    entryValue r S i sc ≤ exprPotential (S sc).w e := by
  have low : (∃ a, i = .hoist a) ∨ ∃ s, i = .stmt s ∧ Quiet s := by
    induction q with
    | call | named => exact .inl ⟨_, rfl⟩
    | operand _ _ ih => exact ih
    | generated g =>
      refine .inr ⟨_, rfl, ?_⟩
      cases g <;> rename_i hs
      case assign | opAssign => quiet
      all_goals
        simp only [powerBlock, List.mem_cons, List.not_mem_nil, or_false] at hs
        first | (rcases hs with rfl | rfl | rfl <;> quiet) | (rcases hs with rfl | rfl <;> quiet)
  have cost : (∀ a, i = .hoist a → exprPotential (S sc).w a ≤ exprPotential (S sc).w e) ∧
      ∀ s, i = .stmt s → peak (exprPotential (S sc).w) s + (S sc).unit * stmtCount s ≤
        exprPotential (S sc).w e := by
    rw [m.shape]
    have out := m.output
    cases p with
    | leading =>
      have := TryPushCodings.requests_le (TryPushCodings.count_conditions m.free) out q
      refine ⟨?_, ?_⟩ <;> rintro _ rfl
      · exact this
      · simpa only [scheme, Nat.zero_mul, Nat.add_zero] using this
    | payment =>
      have := StatementLexLift.stays_nat_iff.mp (LoopPaymentCharges.requests_stays (C := C)
        (sc := sc) (sc' := sc) (m.free _ (.fixed (by decide))) out q)
      refine ⟨?_, ?_⟩ <;> rintro _ rfl
      · exact this
      · simpa only [scheme, Nat.one_mul] using this
  rcases low with ⟨a, rfl⟩ | ⟨s, rfl, quiet⟩
  · exact cost.1 a rfl
  · exact quiet_value m.base quiet ▸ cost.2 s rfl

private theorem bytes_kept (free : ∀ f, Written f → u f = 0) {s out : RawStmt}
    (run : bytesStmt C Γ s = .ok out) :
    PassCodings.Kept (exprPotential (scheme u k p).w) s out := by
  have ⟨_, _, bytes, _, cast⟩ := passes (C := C) (Γ := Γ) (k := k) (p := p) free [] false
  refine ⟨RawStmt.bytesStmt_blocks C Γ s out run, ?_⟩
  unfold bytesStmt at run
  obtain ⟨mid, step, finish⟩ := bind_ok run
  refine Nat.le_trans ?_ (PassCodings.mapExprsM_kept bytes step).2
  split at finish
  case h_5 => cases finish; exact Nat.le_refl _
  all_goals
    obtain ⟨c, conv, ⟨⟩⟩ := bind_ok finish
    have := cast _ _ _ _ conv
    simp only [RawStmt.exprs, Option.toList_some, most]; omega

/-- The three passes after the widening, on any statement. -/
private theorem rest_kept (free : ∀ f, Written f → u f = 0) {s s' : RawStmt}
    (run : StatementRequireErrorGeneralOrder.Prepared C sc Γ s s') :
    PassCodings.Kept (exprPotential (scheme u k p).w) s s' :=
  have ⟨_, _, fn, bytes, narrow⟩ := run
  have keep := passes (C := C) (Γ := Γ) (k := k) (p := p) free [] sc.unchecked
  ((PassCodings.mapExprsM_kept keep.2.1 fn).trans (bytes_kept free bytes)).trans
    (PassCodings.mapExprsM_kept keep.2.2.2.1 narrow)

private theorem widened_le (free : ∀ f, Written f → u f = 0)
    (run : StmtDecreases.Widened C Γ f as bs) :
    exprPotentials (scheme u k p).w bs ≤ exprPotentials (scheme u k p).w as := by
  unfold StmtDecreases.Widened at run
  split at run
  · exact run ▸ Nat.le_refl _
  rename_i d _
  refine Nat.le_trans (m := exprPotentials (scheme u k p).w ((d.params.zip as).map (·.2))) ?_
    (potentials_le _ _ _ fun a ha => ?_)
  · generalize d.params.zip as = zs at run
    induction zs generalizing bs with
    | nil => cases run; exact Nat.le_refl _
    | cons z zs ih =>
      rw [List.mapM_cons] at run
      obtain ⟨b, head, run⟩ := bind_ok run
      obtain ⟨bs, tail, ⟨⟩⟩ := bind_ok run
      have := (passes (k := k) (p := p) free [] false).2.2.2.2 _ _ _ _ head
      have := ih tail
      simp only [List.map_cons, exprPotentials]; omega
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ha
    exact argument_le _ (List.of_mem_zip hz).2

/-- What a statement pays at its own error call. -/
private theorem pays {e : RawExpr} (h : errorRoots s = [e]) :
    (S sc).root e ≤ entryValue r S (.stmt s) sc :=
  Nat.le_trans (Nat.le_add_right _ _) ((entryValue_le_iff.mp (Nat.le_refl _)).2 s rfl e (by
    rw [RawStmt.flatMapDeep_eq, h]; exact .head _))

/-- An error statement costs at most its call and its arguments. -/
private theorem revertErr_le (base : Base r) :
    entryValue r S (.stmt (.revertErr f as)) sc ≤
      (S sc).head f + (S sc).w.call callValueName + exprPotentials (S sc).w as := by
  have : (RawStmt.revertErr f as).flatMapDeep (withErrors r) =
      [.call f [.call callValueName as]] := by
    rw [RawStmt.flatMapDeep_eq, withErrors, base _ rfl]; rfl
  have args : most (exprPotential (S sc).w) as ≤ exprPotentials (S sc).w as :=
    most_le.mpr fun _ => argument_le _
  simp only [entryValue, valueAt, this, stmtCount, most, Scheme.root, exprPotentials, exprPotential,
    peak, RawStmt.exprs]; omega

variable {α : Type} [WellFoundedRelation α] {ρ : Call → ElabScope → α} {c₀ : RawExpr}

/-- **`require(c, f(as));`**: every comparison that the statement asks for, in an order `ρ` that
drops where the new value does. The error statement in a branch is among them. -/
theorem requireErr_bounds {st : ECtx × Nat} (m : Meets O r S sc u k p)
    (first : ∀ i sc', entryValue r S i sc' < entryValue r S (.stmt (.requireErr c₀ f as)) sc →
      WellFoundedRelation.rel (ρ i sc') (ρ (.stmt (.requireErr c₀ f as)) sc)) :
    StatementRequireErrorGeneralOrder.Bounds C O ρ c₀ f as sc st := by
  generalize hN : exprPotentials (scheme u k p).w (c₀ :: as) = N
  have L := (scheme_light u k p).atom
  have cv : (scheme u k p).w.call = u := by cases p <;> rfl
  have hd : (scheme u k p).head = k := by cases p <;> rfl
  have pay : k f + 2 * u callValueName + N ≤ entryValue r S (.stmt (.requireErr c₀ f as)) sc := by
    refine Nat.le_trans ?_ (pays (S := S) (sc := sc) (r := r) (s := .requireErr c₀ f as) rfl)
    simp only [m.shape, Scheme.root, exprPotentials, exprPotential, cv, hd] at hN ⊢; omega
  have pos := m.callValue; have enter := m.enter f
  -- what the lowered statement and its branches cost
  have route {s} (h : StatementRequireErrorGeneralOrder.Lowered C sc st c₀ f as s) :
      most (exprPotential (scheme u k p).w) s.exprs ≤ u f + N ∧ ∀ b ∈ s.blocks, ∀ t ∈ b,
        entryValue r S (.stmt t) sc ≤ k f + u callValueName + N := by
    obtain ⟨c', as', bs, _, _, order, wide, last⟩ := h
    simp only [RawStmt.mapExprsM] at order
    obtain ⟨_, hc, order⟩ := bind_ok order; obtain ⟨_, has, ⟨⟩⟩ := bind_ok order
    have keep := (passes (C := C) (Γ := []) (k := k) (p := p) m.free sc.funs false).1
    have hc := keep _ _ hc; have has := mapM_potentials _ _ keep _ _ has
    have wide := widened_le (k := k) (p := p) m.free (StmtDecreases.widen_ok wide).1
    simp only [exprPotentials] at hN
    have evals : entryValue r S (.stmt (.eval bs)) sc ≤ N := by
      rw [quiet_value m.base (by quiet), m.shape]
      have : most (exprPotential (scheme u k p).w) bs ≤ _ := most_le.mpr fun _ => argument_le _
      simp only [peak, RawStmt.exprs, stmtCount]; omega
    have err := revertErr_le (S := S) (sc := sc) (f := f) (as := bs) m.base
    rw [m.shape, cv, hd] at err
    rcases last with ⟨_, rfl⟩ | ⟨_, total, _, _, _, rfl⟩
    · refine ⟨?_, nofun⟩
      simp only [RawStmt.exprs, most, exprPotential, cv]; omega
    · unfold RawStmt.requireWith
      have rev : entryValue r S (.stmt .revert) sc = 0 := by
        rw [quiet_value m.base (by quiet)]; simp [peak, most, RawStmt.exprs, stmtCount]
      repeat' split
      all_goals
        refine ⟨by simp only [RawStmt.exprs, most]; omega, ?_⟩
        simp only [RawStmt.blocks, List.forall_mem_cons, List.not_mem_nil, false_implies,
          implies_true, and_true, true_and, rev]
        try omega
  have own {s s'} (h : StatementRequireErrorGeneralOrder.Lowered C sc st c₀ f as s)
      (prep : StatementRequireErrorGeneralOrder.Prepared C sc st.1 s s') {a} (ha : a ∈ s'.exprs) :
      exprPotential (S sc).w a ≤ u f + N := by
    rw [m.shape]
    exact most_le.mp (Nat.le_trans (rest_kept m.free prep).2 (route h).1) a ha
  -- a string reason, at the entry scope or below the top
  have reason {t e} (shape : t = .revertReason e ∨ ∃ x, t = StmtDecreases.holder "string" x e)
      (low : exprPotential (S sc).w e ≤ u f + N) : entryValue r S (.stmt t) sc ≤ u f + N := by
    rcases shape with rfl | ⟨x, rfl⟩ <;>
      rw [quiet_value m.base (by unfold Quiet; first | quiet | (simp only [StmtDecreases.holder]; quiet))] <;>
      simpa [peak, most, RawStmt.exprs, stmtCount, StmtDecreases.holder] using low
  have below (t) : entryValue r S (.stmt t) {sc with top := false} = entryValue r S (.stmt t) sc := by
    simp only [entryValue, valueAt, m.top]
  have lower {t} (low : entryValue r S (.stmt t) sc ≤ k f + u callValueName + N) :
      WellFoundedRelation.rel (ρ (.stmt t) {sc with top := false})
        (ρ (.stmt (.requireErr c₀ f as)) sc) := first _ _ (by rw [below]; omega)
  constructor
  case hoist =>
    intro s s' a i h prep ha q
    have := own h prep ha
    exact first _ _ (Nat.lt_of_le_of_lt (Nat.le_trans (request_le m q) this) (by omega))
  case branch =>
    intro s c' yes no t h prep ht
    have deep := (route h).2; rw [← (rest_kept (u := u) (k := k) (p := p) m.free prep).1] at deep
    exact lower (ht.elim (deep _ (.head _) t) (deep _ (.tail _ (.head _)) t))
  case literal =>
    intro s c' e h prep _
    exact lower (Nat.le_trans (reason (.inl rfl) (own h prep (.tail _ (.head _)))) (by omega))
  case holder =>
    intro s c' e v x h prep _ o
    have := m.output _ _ o; rw [← m.shape] at this
    exact first _ _ (Nat.lt_of_le_of_lt (reason (.inr ⟨x, rfl⟩)
      (Nat.le_trans this (own h prep (.tail _ (.head _))))) (by omega))
  case read =>
    intro s c' e x h prep _
    refine lower (Nat.le_trans (reason (.inl rfl) ?_) (by omega))
    simp only [exprPotential, m.shape, L, Nat.zero_le]

private theorem prepared_args (free : ∀ f, Written f → u f = 0)
    (run : StmtDecreases.ErrorArgs C sc Γ f as bs) :
    exprPotentials (scheme u k p).w bs ≤ exprPotentials (scheme u k p).w as := by
  obtain ⟨_, mid, s₂, s₃, order, wide, fn, bytes, narrow⟩ := run
  simp only [RawStmt.mapExprsM] at order
  obtain ⟨_, order, ⟨⟩⟩ := bind_ok order
  have := mapM_potentials _ _ (passes (C := C) (Γ := []) (k := k) (p := p) free sc.funs false).1 _ _ order
  have := widened_le (k := k) (p := p) free wide
  have low := (rest_kept (k := k) (p := p) free ⟨_, _, fn, bytes, narrow⟩).2
  have : most (exprPotential (scheme u k p).w) mid ≤ _ := most_le.mpr fun _ => argument_le _
  refine potentials_le _ _ _ fun a ha => Nat.le_trans (most_le.mp low a ha) ?_
  simp only [RawStmt.exprs]; omega

/-- The operands that reach the encoder cost at most the arguments of the statement. -/
private theorem operands_le {K : DecodeKnot C} (m : Meets O r S sc u k p) (out : OutputsWithin O K)
    (run : StmtDecreases.ErrorArgs C sc Γ f as bs) {sig values marks st memo}
    (ready : EncodingReady C K f bs sc sig values marks st memo) :
    ∀ v ∈ values, exprPotential (scheme u k p).w v ≤ exprPotentials (scheme u k p).w as := by
  obtain ⟨_, _, _, _, _, _, _, _, _, eager, _⟩ := ready.prefixRun
  generalize hn : exprPotentials (scheme u k p).w as = N
  have low := prepared_args (k := k) (p := p) m.free run
  have step types : Obs (eagerArgsWith C (callBodyRec C K).hoist bs false types)
      fun out => ∀ v ∈ out.2, exprPotential (scheme u k p).w v ≤ N := by
    unfold eagerArgsWith
    refine obs_bind (HoistBuiltinDecreases.obs_forIn
      (I := fun s => ∀ v ∈ s.2, exprPotential (scheme u k p).w v ≤ N) _ _ nofun ?_)
      fun _ h => obs_pure h
    rintro ⟨a, j⟩ ha s hs
    have ha := argument_le (scheme u k p).w (List.fst_mem_of_mem_zipIdx ha)
    refine obs_bind (P := fun q => exprPotential (scheme u k p).w q.2 ≤ N)
      (fun _ st m₀ v st' m₁ run => ?_) fun q hq => ?_
    · have := m.output _ _ (out a _ v ⟨st, m₀, st', m₁, run⟩); dsimp only at ha; omega
    simp only [Bool.false_and, Bool.false_eq_true, if_false]
    refine obs_bind (P := fun _ => True) (fun _ _ _ _ _ _ _ => trivial) fun _ _ => ?_
    refine obs_bind (forceArg_potential_bound _ (scheme_light u k p).atom C _ _) fun v hv => obs_pure ?_
    rintro _ (⟨⟨⟩⟩ | ⟨⟨⟩⟩) w hw
    rcases List.mem_append.mp hw with hw | hw
    · exact hs w hw
    · cases List.mem_singleton.mp hw; exact Nat.le_trans hv hq
  exact step _ _ _ _ _ _ _ eager

/-- **`revert f(as);`**: every comparison that the statement asks for, in an order `ρ` whose first
part is the new value at a leading scheme, which counts no source loop. -/
theorem revertErr_bounds [DecidableRel (WellFoundedRelation.rel (α := α))]
    (out : OutputsWithin O (knotWith (ElabV3.weightedRank C ρ) C))
    (m : ∀ sc, ∃ u k, Meets O r S sc u k .leading)
    (first : ∀ i j sc sc', entryValue r S i sc' < entryValue r S j sc →
      WellFoundedRelation.rel (ρ i sc') (ρ j sc)) : RevertErrorBounds C O ρ := by
  have pay {f as sc u k} (m : Meets O r S sc u k .leading) :
      exprPotentials (S sc).w as < entryValue r S (.stmt (.revertErr f as)) sc := by
    refine Nat.lt_of_lt_of_le ?_ (pays (S := S) (sc := sc) (r := r) (s := .revertErr f as) rfl)
    have := m.callValue
    simp only [m.shape, Scheme.root, exprPotentials, exprPotential, scheme, OutputCodings.callWeights]
    omega
  have encoded {V : RawExpr → Prop} {f as sc u k t} (m : Meets O r S sc u k .leading)
      (low : ∀ e, V e → exprPotential (scheme u k .leading).w e ≤ exprPotentials (S sc).w as)
      (h : Encoded V t) : WellFoundedRelation.rel (ρ (.stmt t) sc) (ρ (.stmt (.revertErr f as)) sc) := by
    refine first _ _ _ _ (Nat.lt_of_le_of_lt ?_ (pay m))
    rw [quiet_value m.base (encoded_quiet h), m.shape]
    simpa only [scheme, Nat.zero_mul, Nat.add_zero, m.shape] using
      encoded_peak (p := .leading) (m.free _ (.fixed (by decide))) low h
  constructor
  case argument =>
    intro f as bs sc Γ run a ha i q
    obtain ⟨u, k, m⟩ := m sc
    have := prepared_args (k := k) (p := .leading) m.free run
    refine first _ _ _ _ (Nat.lt_of_le_of_lt (Nat.le_trans (request_le m q) ?_) (pay m))
    exact m.shape ▸ Nat.le_trans (argument_le _ ha) this
  case encode =>
    intro f as bs sc Γ run sig values marks st memo ready site s sc' st' memo' reached
    obtain ⟨u, k, m⟩ := m sc
    obtain ⟨rfl, enc⟩ := (standard_covered
      (V := fun e => exprPotential (scheme u k .leading).w e ≤ exprPotentials (S sc).w as)
      false _ _ _ (m.shape ▸ operands_le m out run ready) (fun _ eq => by
        cases eq; exact Nat.zero_le _) _ sc _ _).1 _ _ _ _ _ reached
    exact .right _ (encoded m (fun _ h => h) enc)
  case memory =>
    intro f as bs sc Γ run sig values marks st memo ready Q b st' memo' coded _ tag s sc' _ _ reached
    obtain ⟨u, k, m⟩ := m sc
    obtain ⟨x, rfl⟩ := ElabControlProof.encode_result_name C _ true false _ _ _ sc _ _ _ _ _ coded
    obtain ⟨rfl, enc⟩ := (bytes_shape (V := (· = .name x)) rfl _ sc _ _).1 _ _ _ _ _ reached
    exact .right _ (encoded (V := (· = .name x)) m (fun _ eq => by cases eq; exact Nat.zero_le _) enc)
end Bounds

/-! ## The statements that a dispatch writes -/

private theorem chain_none {tag : RawExpr} {fail : RawStmt} {body : String → RawStmt}
    (own : ∀ g, (body g).flatMapDeep errorRoots = []) (last : fail = .revert ∨ fail = panicRevert)
    (cands : List (String × Nat)) : RawStmt.flatMapDeep errorRoots (cands.foldr
      (fun (g, t) rest => .ite (.binop .eqB tag (.num t)) [body g] [rest]) fail) = [] := by
  induction cands with
  | nil => rcases last with rfl | rfl <;> simp [RawStmt.flatMapDeep, errorRoots, panicRevert]
  | cons _ _ ih => simp [RawStmt.flatMapDeep, errorRoots, own, ih]

/-- **No statement that a dispatch writes holds an error statement**: captures and destinations, a
candidate call, the chains of a memory and of a tuple dispatch, an external call and a selector
chain. Any parent pays for these (`paid_of_none`), and they keep the value at `r` (`entryValue_eq`). -/
theorem dispatch_none [FreshNames] :
    (∀ E s, Capture E s → s.flatMapDeep errorRoots = []) ∧
    (∀ T y e, (RawStmt.decl T y e).flatMapDeep errorRoots = [] ∧
      (RawStmt.declMemory T y e).flatMapDeep errorRoots = []) ∧
    (∀ res as g, (candidateCall res as g).flatMapDeep errorRoots = []) ∧
    (∀ tag dst as fail cands, fail = .revert ∨ fail = panicRevert →
      (CallArm.memoryChain tag dst as fail cands).flatMapDeep errorRoots = []) ∧
    (∀ tag ts as fail (cands : List (String × Nat)), fail = .revert ∨ fail = panicRevert →
      RawStmt.flatMapDeep errorRoots (cands.foldr (fun (g, t) rest => .ite (.binop .eqB tag (.num t))
        [.tupleAssign ts (.call g as)] [rest]) fail) = []) ∧
    (∀ e g as s, GeneratedExtCall e g as s → s.flatMapDeep errorRoots = []) ∧
    ∀ e sl as m s, SelectorChain e sl as m s → s.flatMapDeep errorRoots = [] := by
  have ext {e g as s} (h : GeneratedExtCall e g as s) : s.flatMapDeep errorRoots = [] := by
    cases h <;> simp [RawStmt.flatMapDeep, errorRoots]
  refine ⟨?_, ?_, ?_, fun _ dst as _ cands h => chain_none (body := fun g => .assign (.name dst)
    (.call g as)) (fun _ => by simp [RawStmt.flatMapDeep, errorRoots]) h cands,
    fun _ ts as _ cands h => chain_none (body := fun g => .tupleAssign ts (.call g as))
      (fun _ => by simp [RawStmt.flatMapDeep, errorRoots]) h cands, fun _ _ _ _ => ext, ?_⟩
  · rintro _ _ ⟨_, _, _, _, rfl | rfl | rfl⟩ <;> simp [RawStmt.flatMapDeep, errorRoots]
  · intros; simp [RawStmt.flatMapDeep, errorRoots]
  · rintro (_ | _) as g <;> simp [candidateCall, RawStmt.flatMapDeep, errorRoots]
  · intro _ _ _ _ _ h
    induction h with
    | other x => exact ext x
    | test _ _ _ x ih => simp [RawStmt.flatMapDeep, errorRoots, ext x, ih]

/-! ## The rise at `revert f(as);` without the added calls -/

/-- **When an encoder statement rises above `revert f(as);` at the value at `r`**: exactly when its
expressions and source loops cost more than `as`. The head of `f` does not appear. -/
theorem revert_rises_iff (base : Base r) {V : RawExpr → Prop} (enc : Encoded V t) :
    valueAt r S (.stmt (.revertErr f as)) sc < valueAt r S (.stmt t) sc ↔
      exprPotentials (S sc).w as <
        peak (exprPotential (S sc).w) t + (S sc).unit * stmtCount t := by
  have none : (RawStmt.revertErr f as).flatMapDeep r = [] := by
    rw [RawStmt.flatMapDeep_eq, base _ rfl]; rfl
  simp only [valueAt, encoded_quiet enc r fun t h => base t (by cases t <;> first | rfl | cases h),
    none, most, Nat.max_zero, peak, RawStmt.exprs, stmtCount, Nat.mul_zero, Nat.add_zero, most_args]

/-- **It occurs at every charge `c` of calls and `h` of heads**, so also where the head costs what
the call does: on arguments that cost nothing, such as names, a request with a source loop rises in the
payment, and the leading part is zero at the statement, so it cannot drop. -/
theorem revert_unpaid (base : Base r) {V : RawExpr → Prop} (enc : Encoded V t)
    (loop : 0 < stmtCount t) (free : ∀ p, exprPotentials (scheme (c sc) (h sc) p).w as = 0) :
    valueAt r (fun sc => scheme (c sc) (h sc) .leading) (.stmt (.revertErr f as)) sc = 0 ∧
    valueAt r (fun sc => scheme (c sc) (h sc) .payment) (.stmt (.revertErr f as)) sc <
      valueAt r (fun sc => scheme (c sc) (h sc) .payment) (.stmt t) sc := by
  refine ⟨?_, (revert_rises_iff base enc).mpr ?_⟩
  · have none : (RawStmt.revertErr f as).flatMapDeep r = [] := by
      rw [RawStmt.flatMapDeep_eq, base _ rfl]; rfl
    simp only [valueAt, none, most, peak, RawStmt.exprs, stmtCount, most_args, free]; rfl
  · have : (scheme (c sc) (h sc) .payment).unit = 1 := rfl
    rw [free, this]; omega

/-- **The repair at a scheme.** The call of the error alone costs what the arguments do where the
head of `f` is free, so it gives no drop there. Around a call of `#callValue` it costs more than they
do, at any charge of `f`. -/
theorem error_call (pos : 0 < u callValueName) :
    ((scheme u k p).root (.call f as) = exprPotentials (scheme u k p).w as ↔ k f = 0) ∧
    exprPotentials (scheme u k p).w as <
      (scheme u k p).root (.call f [.call callValueName as]) := by
  cases p <;> simp only [scheme, Scheme.root, exprPotentials, exprPotential, SlicePayment.withCalls,
    OutputCodings.callWeights] <;> omega

private def rows : RefTy := .array (.ref (.array (.prim .uint)))
private def nestedErr : Contract :=
  { vars := [], errors := [("E", { params := [("a", .ref rows)], body := [] })] }
private def unroll : Nat → DecodeKnot nestedErr
  | 0, _ => throw "end"
  | n + 1, i => knotF nestedErr (unroll n) i
-- Production requests a statement with a source loop at `revert E(a);` for `error E(uint[][] a)`.
#guard knotF nestedErr (fun i => if (match i with | .stmt s => stmtCount s | _ => 0) = 0 then unroll 5 i else throw "loop")
  (.stmt (.revertErr "E" [.name "a"])) { funs := [], top := false, retainFailureData := true }
  ([("a", .mem rows)], 1) {} matches .error "loop"

end Solidity.ElabKnotLaws.RankClosed.EntryStatementValue

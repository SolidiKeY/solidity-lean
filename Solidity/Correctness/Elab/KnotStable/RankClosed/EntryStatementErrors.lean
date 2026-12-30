import Solidity.Correctness.Elab.KnotStable.RankClosed.DecodeDeclaredSlice
import Solidity.Correctness.Elab.KnotStable.RankClosed.EncoderGeneratedLeading
import Solidity.Correctness.Elab.KnotStable.RankClosed.RaisedEntry
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementRevertErrorGeneralOrder
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementRequireErrorGeneralOrder

/-!
# `require(c, f(as));` and `revert f(as);` where a head costs what the call costs

Where `f` is no custom error, `require(c, f(as));` becomes a requirement whose reason is the call `f(as)`,
and it asks for that call. This file compares the requests of the fields `requireErr` and `revertErr` of
`StatementCasesV2.StatementFamilies` at `level k`: the call and the head of a name cost the same charge,
which may read the scope. The conditions are `Charges`; only the head of `#callValue` has to be charged.

* **The rise.** Without an added charge `StatementRequireErrorGeneralOrder.Bounds` fails at `require(true, f());`
  for a charged `f` that is no error and that the byte pass keeps (`rises`), as `string.concat` is at the leading
  charge (`concat_charged`, the first run). A name outside `C.funs` passes as a reason only as in `accepted`.
* **The repair.** `paid` adds the calls of `owed` to any list of calls that only a call statement, a
  `try` or a send fills (`Quiet`). It changes only the cost of a statement with one of the two in it
  (`paid_eq`), as `paid_le_iff`, `required_iff` and `reverted_iff` say.
* **The fields.** Then every request of `requireErr` (`requireErr_bounds`) and those of the operands of
  `revertErr` (`argument_lt`) drop in both parts, if hoisted values cost no more than their sources (`Keeps`), as at
  every measured knot (`kept`). The encoder and the capture of its bytes drop in the leading part
  (`revertErr_bounds`). So `fields` holds for any payment and last component.
* **Not covered.** In the payment a loop of the encoder can cost more than the statement (the second run). A block
  at the same charges covers its statements (`nested_le`); not proved for `checked`, `unchecked`, lowered loops and
  the body of a `.callRet`. `Solidity.Goals.elabKernelTotal` stays open.
-/
namespace Solidity.ElabKnotLaws.RankClosed.EntryStatementErrors
open Semantics ElabV2 ElabV3 ElabAgree ElabAgree.HoistCallTailDecreases DispatchReserve
open HoistBuiltinDecreases (Encoded)
open AnyHoistV2 (WithinV2)
open LoopCodings (most peak most_le peaks_le peak_le)
open ElabLoopMeasure (stmtCount)
open OutputCodings (count)
open SlicePayment (sliced)
open LoopPayment (hoistWeights)
open TryPushCodings (Written le_most)
open PassCodings (mapExprsM_kept)
open StmtDecreases (bind_ok)
/-! ## The charge -/
/-- `DispatchReserve.value` with the calls of a statement read by `calls` in place of `roots`. -/
def valueOf (calls : RawStmt → List RawExpr) (S : ElabScope → Scheme) : Call → ElabScope → Nat
  | .stmt s, sc => max (peak (exprPotential (S sc).w) s) (most (S sc).root (s.flatMapDeep calls)) + (S sc).unit * stmtCount s
  | i, sc => value S i sc
/-- **The added calls.** `require(c, f(as));` pays for the call of `f` around two calls of
`#callValue` that hold the operands, and `revert f(as);` for one call of `#callValue`. -/
def owed : RawStmt → List RawExpr
  | .requireErr c f as => [.call f [.call callValueName [.call callValueName (c :: as)]]]
  | .revertErr _ as => [.call callValueName as]
  | _ => []
/-- **The component with the charge added** to the calls `calls` that a statement makes. -/
def paid (calls : RawStmt → List RawExpr) : (ElabScope → Scheme) → Call → ElabScope → Nat :=
  valueOf fun s => calls s ++ owed s
/-- Neither a call statement nor a `try` nor a send. -/
abbrev Plain : RawStmt → Prop
  | .call .. | .tryCall .. | .send .. => False
  | _ => True
/-- **What is used of `calls`**: only a call statement, a `try` and a send may make one. -/
def Quiet (calls : RawStmt → List RawExpr) : Prop := ∀ s, Plain s → calls s = []
/-- The landed list is one. -/
theorem roots_quiet : Quiet roots := fun s h => by cases s <;> first | rfl | exact h.elim
/-- So is the list that also has the self calls of a `try` and of a send of all the gas. -/
example : Quiet fun s => roots s ++ match s with
    | .tryCall _ g args .. => [.call g args]
    | .send _ _ _ a true => [.call "receive" [a]]
    | _ => [] := fun s h => by cases s <;> first | rfl | exact h.elim
variable {calls : RawStmt → List RawExpr} {S : ElabScope → Scheme} {n : Nat}
  {sc sc' : ElabScope} {s : RawStmt} {f : String} {as bs : List RawExpr} {c : RawExpr}
/-- At the landed list `valueOf` is the landed component. -/
theorem valueOf_roots : valueOf roots S = value S := by funext i sc; cases i <;> rfl
private theorem deep_split {g : RawExpr → Nat} {k l : RawStmt → List RawExpr} (s : RawStmt) :
    most g (s.flatMapDeep fun s => k s ++ l s) ≤ n ↔ most g (s.flatMapDeep k) ≤ n ∧ most g (s.flatMapDeep l) ≤ n := by
  generalize hk : CalleeKernel.stmtWeight s = m; induction m using Nat.strongRecOn generalizing s with
  | ind m ih =>
    have step b (hb : b ∈ s.blocks) t (ht : t ∈ b) := ih _ (by
      have := (mem_le ht).2.2; have := (block_le hb).2.2; omega) t rfl
    rw [RawStmt.flatMapDeep_eq, RawStmt.flatMapDeep_eq k, RawStmt.flatMapDeep_eq l]
    simp only [most_le, List.mem_append, List.mem_flatMap] at step ⊢; grind
/-- **Additive**: a bound on the component is one without the charge and one on the added calls, at any depth. -/
theorem paid_le_iff : paid calls S (.stmt s) sc ≤ n ↔ valueOf calls S (.stmt s) sc ≤ n ∧
    most (S sc).root (s.flatMapDeep owed) + (S sc).unit * stmtCount s ≤ n := by
  have key {m} := deep_split (n := m) (g := (S sc).root) (k := calls) (l := owed) s
  have := key.mp (Nat.le_refl _); have := key.mpr ⟨Nat.le_max_left _ _, Nat.le_max_right _ _⟩
  simp only [paid, valueOf]; omega
/-- **Only a statement with one of the two error statements in it, at any depth, can cost more**: a bound into it
has more to cover and one out of it is easier; every other call costs what it did. -/
theorem paid_eq (i : Call) (none : ∀ s, i = .stmt s → s.flatMapDeep owed = []) :
    paid calls S i sc = valueOf calls S i sc := by cases i with
  | stmt s =>
    refine Nat.le_antisymm (paid_le_iff.mpr ⟨Nat.le_refl _, ?_⟩) (paid_le_iff.mp (Nat.le_refl _)).1
    rw [none s rfl]; exact Nat.add_le_add_right (Nat.zero_le _) _
  | _ => rfl
/-- **Into `require(c, f(as));`** a comparison has to cover the old cost and also this amount. -/
theorem required_iff : paid calls S (.stmt (.requireErr c f as)) sc ≤ n ↔
    valueOf calls S (.stmt (.requireErr c f as)) sc ≤ n ∧ (S sc).head f +
      ((S sc).w.call callValueName + ((S sc).w.call callValueName + exprPotentials (S sc).w (c :: as))) ≤ n := by
  rw [paid_le_iff, RawStmt.flatMapDeep_eq]; simp [owed, RawStmt.blocks, most, Scheme.root, exprPotentials, exprPotential, stmtCount]
/-- Into `revert f(as);` it has to cover the head of `#callValue` and the operands. -/
theorem reverted_iff : paid calls S (.stmt (.revertErr f as)) sc ≤ n ↔
    valueOf calls S (.stmt (.revertErr f as)) sc ≤ n ∧ (S sc).head callValueName + exprPotentials (S sc).w as ≤ n := by
  rw [paid_le_iff, RawStmt.flatMapDeep_eq]; simp [owed, RawStmt.blocks, most, Scheme.root, stmtCount]
/-- **To a statement of a block**, where both scopes have the same scheme. -/
theorem nested_le {t : RawStmt} {b : List RawStmt} (hb : b ∈ s.blocks) (ht : t ∈ b)
    (same : S sc' = S sc) : paid calls S (.stmt t) sc' ≤ paid calls S (.stmt s) sc := by
  simp only [paid, valueOf, same]
  refine Nat.add_le_add (Nat.max_le.mpr ⟨?_, ?_⟩) (Nat.mul_le_mul_left _ (Nat.le_trans (mem_le ht).1 (block_le hb).1))
  · exact Nat.le_trans (peaks_le.mp ((peak_le.mp (Nat.le_refl _)).2 b hb) t ht) (Nat.le_max_left _ _)
  · refine Nat.le_trans (most_le.mpr fun e he => most_le.mp (Nat.le_refl _) e ?_) (Nat.le_max_right _ _)
    rw [RawStmt.flatMapDeep_eq _ s]; exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨b, hb, List.mem_flatMap.mpr ⟨t, ht, he⟩⟩)
/-- A statement without a call, a loop or a block costs its expressions. -/
private theorem flat_le (count : stmtCount s = 0) (none : calls s = [])
    (blocks : s.blocks = []) (all : most (exprPotential (S sc).w) s.exprs ≤ n) : valueOf calls S (.stmt s) sc ≤ n := by
  simp only [valueOf, count, Nat.mul_zero, Nat.add_zero, RawStmt.flatMapDeep_eq, none, blocks]
  exact Nat.max_le.mpr ⟨peak_le.mpr ⟨most_le.mp all, by rw [blocks]; nofun⟩, Nat.zero_le _⟩
/-- **No encoder statement makes a call**, at any depth. -/
theorem encoded_quiet (q : Quiet calls) {V : RawExpr → Prop} (h : Encoded V s) :
    (s.flatMapDeep fun s => calls s ++ owed s) = [] := by
  induction h with
  | word | memory | assign | byte => rw [RawStmt.flatMapDeep_eq, q _ trivial]; rfl
  | loop _ _ ih =>
    rw [RawStmt.flatMapDeep_eq, q _ trivial]
    simpa only [owed, RawStmt.blocks, List.nil_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil] using List.flatMap_eq_nil_iff.mpr ih
/-! ## The premises on the charges -/
/-- The scheme of a component whose heads cost what the calls cost: `c` reads the scope. -/
abbrev level (c : ElabScope → String → Nat) (p : Part) (sc : ElabScope) : Scheme := scheme (c sc) (c sc) p
/-- **What the comparisons use of the charges**: the names that the passes write are free, the marker
of a call by value is charged, and the reader of a branch has the charges of the statement. -/
structure Charges (c : ElabScope → String → Nat) : Prop where
  free : ∀ sc f, Written f → c sc f = 0
  marker : ∀ sc, 0 < c sc callValueName
  reader : ∀ sc, c {sc with top := false} = c sc
variable {C : Contract} {Γ : ECtx} {H : RawExpr → RawExpr → Prop} {k : ElabScope → String → Nat} {p : Part}
/-- The hoisted values of a measured knot cost no more than their sources: a premise on `H`. -/
abbrev Keeps (H : RawExpr → RawExpr → Prop) (k : ElabScope → String → Nat) (p : Part) : Prop :=
  ∀ sc a b, H a b → exprPotential (level k p sc).w b ≤ exprPotential (level k p sc).w a
/-- The four passes at an expression. -/
private theorem pass_le [FreshNames] (h : Charges k) (funs : List (Name × FunDecl)) (unc : Bool) (a b : RawExpr) :
    (a.orderNamed funs = .ok b ∨ fnPure C Γ a = .ok b ∨ bytesPure C Γ a = .ok b ∨ narrowPure C unc Γ a = .ok b) →
    exprPotential (level k p sc).w b ≤ exprPotential (level k p sc).w a := by
  open PassPaymentCharges LoopPreparationPeak in
  cases p with
  | payment =>
    have h : FreeWrites (k sc) := ⟨fun f hf _ => h.free sc f hf⟩
    exact (·.elim (orderNamed_keep constructors orderTerms funs a b)
      (·.elim (fnPure_keep constructors (byteCasts h) (functionTerms h) a b)
        (·.elim (bytesPure_keep constructors (byteCasts h) (byteTerms h) a b) (narrowPure_keep h unc a b))))
  | leading =>
    have h := TryPushCodings.count_conditions (h.free sc)
    exact (·.elim (TryPushCodings.orderNamed_le h funs a b) (·.elim (TryPushCodings.fnPure_le h a b)
        (·.elim (TryPushCodings.bytesPure_le h a b) (TryPushCodings.narrowPure_le h a b))))
private theorem casts (h : Charges k) (sc : ElabScope) (p : Part) :
    LoopPreparationPeak.ByteCasts (exprPotential (level k p sc).w) := by
  have free n : k sc (tyName .uint n) = 0 := h.free sc _ (.type _ _)
  cases p <;> refine ⟨fun _ _ => Nat.zero_le _, fun m n e _ => ?_⟩ <;>
    simp [widenBytes, scheme, exprPotential, exprPotentials, free, OutputCodings.callWeights,
      SlicePayment.withCalls, hoistWeights]
private theorem args_most {w : ExprWeights} : most (exprPotential w) as = exprPotentials w as := by
  induction as <;> simp_all [exprPotentials, most]
/-- The first pass at a statement. -/
private theorem ordered (h : Charges k) {funs : List (Name × FunDecl)} {s' : RawStmt}
    (run : s.mapExprsM (RawExpr.orderNamed funs) = .ok s') :
    most (exprPotential (level k p sc).w) s'.exprs ≤ most (exprPotential (level k p sc).w) s.exprs :=
  (mapExprsM_kept (fun a b e => pass_le (C := { vars := [] }) (Γ := []) h funs false a b (.inl e)) run).2
/-- The three later passes at a statement. -/
private theorem passed [FreshNames] (h : Charges k) {unc : Bool} {s₁ s₂ s' : RawStmt}
    (fn : s.mapExprsM (fnPure C Γ) = .ok s₁) (bytes : bytesStmt C Γ s₁ = .ok s₂)
    (narrow : s₂.mapExprsM (narrowPure C unc Γ) = .ok s') :
    most (exprPotential (level k p sc).w) s'.exprs ≤ most (exprPotential (level k p sc).w) s.exprs := by
  have low := pass_le (C := C) (Γ := Γ) (p := p) (sc := sc) h [] unc
  refine Nat.le_trans (mapExprsM_kept (fun a b h => low a b (.inr (.inr (.inr h)))) narrow).2 ?_
  unfold bytesStmt at bytes; obtain ⟨mid, step, finish⟩ := bind_ok bytes
  refine Nat.le_trans ?_ (Nat.le_trans (mapExprsM_kept (fun a b h => low a b (.inr (.inr (.inl h)))) step).2
    (mapExprsM_kept (fun a b h => low a b (.inr (.inl h))) fn).2)
  split at finish
  case h_5 => cases finish; exact Nat.le_refl _
  all_goals
    obtain ⟨c, conv, ⟨⟩⟩ := bind_ok finish
    have := LoopPreparationPeak.toBytesAt_keep (casts h sc p) _ _ _ _ conv
    simp only [RawStmt.exprs, Option.toList_some, most]; omega
private theorem mapM_low {α : Type} {F : α → Except String RawExpr} {g : RawExpr → Nat} :
    ∀ {xs : List α} {ys : List RawExpr}, xs.mapM F = .ok ys →
      (∀ x ∈ xs, ∀ y, F x = .ok y → g y ≤ n) → most g ys ≤ n
  | [], _, run, _ => by cases run; exact Nat.zero_le _
  | x :: xs, _, run, low => by
    rw [List.mapM_cons] at run
    obtain ⟨y, hy, run⟩ := bind_ok run; obtain ⟨ys, hs, ⟨⟩⟩ := bind_ok run
    exact Nat.max_le.mpr ⟨low x (.head _) y hy, mapM_low hs fun x h => low x (.tail _ h)⟩
/-- Conversion of the operands of an error to its parameters. -/
private theorem widened [FreshNames] (h : Charges k) (run : StmtDecreases.Widened C Γ f as bs) :
    exprPotentials (level k p sc).w bs ≤ exprPotentials (level k p sc).w as := by
  unfold StmtDecreases.Widened at run; rw [← args_most, ← args_most]; split at run
  · exact run ▸ Nat.le_refl _
  · exact mapM_low run fun x hx b conv => Nat.le_trans (LoopPreparationPeak.toBytesAt_keep
      (casts h sc p) _ _ _ _ conv) (le_most (List.of_mem_zip hx).2)
/-- **A request of an expression costs at most the expression**, in either part, given `Keeps`. -/
theorem request_le (q : Quiet calls) (h : Charges k) (keep : Keeps H k p) {a : RawExpr} {i : Call}
    (hr : Requests C H a i) : paid calls (level k p) i sc ≤ exprPotential (level k p sc).w a := by
  have shape : match (generalizing := false) i with
      | .hoist _ => True
      | .stmt s => (s.flatMapDeep fun s => calls s ++ owed s) = []
      | _ => False := by
    clear keep; induction hr with
    | call | named => trivial
    | operand _ _ ih => exact ih
    | generated g =>
      have q' s : Plain s → calls s = [] := q s; cases g
      case assign | opAssign => simp [RawStmt.flatMapDeep_eq, RawStmt.blocks, owed, q', Plain]
      all_goals
        rename_i hs; simp only [powerBlock, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl <;> simp [RawStmt.flatMapDeep_eq, RawStmt.blocks, owed, q', Plain]
  cases p
  case' leading =>
    refine Nat.le_trans (Nat.le_of_eq ?_)
      (TryPushCodings.requests_le (TryPushCodings.count_conditions (h.free sc)) (keep sc) hr)
  case' payment =>
    refine Nat.le_trans (Nat.le_of_eq ?_) (StatementLexLift.stays_nat_iff.mp (LoopPaymentCharges.requests_stays
      (sc := sc) (sc' := sc) (h.free sc _ (.fixed (by decide))) (keep sc) hr))
  all_goals cases i <;> first
    | rfl
    | exact shape.elim
    | (simp only [paid, valueOf, shape, most, scheme, Nat.max_zero, Nat.zero_mul, Nat.one_mul]; rfl)
/-! ## `require(c, f(as));` -/
open StatementRequireErrorGeneralOrder
/-- What the lowering gives: the operands stay low, and the statement is one of three. -/
private theorem lowered_cases [FreshNames] (h : Charges k) {st : ECtx × Nat} (low : Lowered C sc st c f as s)
    (all : exprPotentials (level k p sc).w (c :: as) ≤ n) :
    ∃ c' bs, exprPotential (level k p sc).w c' ≤ n ∧ exprPotentials (level k p sc).w bs ≤ n ∧
      (s = .requireReason c' (.call f bs) ∨ s.exprs = [c'] ∧ ∀ b ∈ s.blocks, ∀ t ∈ b,
        t = .eval bs ∨ t = .revertErr f bs ∨ t = .revert) := by
  obtain ⟨c', as', bs, _, _, order, wide, shape⟩ := low
  have own := ordered (p := p) (sc := sc) h order
  have := widened (p := p) (sc := sc) h (StmtDecreases.widen_ok wide).1
  simp only [RawStmt.exprs, args_most, exprPotentials] at own all; refine ⟨c', bs, by omega, by omega, ?_⟩
  rcases shape with ⟨_, rfl⟩ | ⟨d, total, _, _, _, rfl⟩
  · exact .inl rfl
  · unfold RawStmt.requireWith
    refine .inr ?_; (repeat' split) <;> simp [RawStmt.exprs, RawStmt.blocks]
/-- **Every request of `require(c, f(as));` drops** in either part, given `Keeps`, so in every order `μ` that
drops where the part does: the hoists of the condition and of the reason, the statements of both branches,
the literal reason, and the holder and the reading of a computed one. -/
theorem requireErr_bounds [FreshNames] {α : Type} [WellFoundedRelation α] {μ : Call → ElabScope → α}
    (first : ∀ {i j sc sc'}, paid calls (level k p) i sc' < paid calls (level k p) j sc →
      WellFoundedRelation.rel (μ i sc') (μ j sc))
    (q : Quiet calls) (h : Charges k) (keep : Keeps H k p) (c : RawExpr) (f : String)
    (as : List RawExpr) (sc : ElabScope) (st : ECtx × Nat) : Bounds C H μ c f as sc st := by
  generalize eq : exprPotentials (level k p sc).w (c :: as) = m
  have all := Nat.le_of_eq eq
  have call (g) : (level k p sc).w.call g = k sc g ∧ (level k p sc).head g = k sc g := scheme_call g
  have cost := (required_iff.mp (Nat.le_refl (paid calls (level k p) (.stmt (.requireErr c f as)) sc))).2
  rw [eq, (call _).1, (call _).2] at cost
  have marked := h.marker sc
  have reader : level k p {sc with top := false} = level k p sc := by simp only [level, h.reader]
  have low {i sc'} (h : paid calls (level k p) i sc' ≤ k sc f + k sc callValueName + m) :=
    first (Nat.lt_of_le_of_lt h (by omega : _ < paid calls (level k p) (.stmt (.requireErr c f as)) sc))
  have own {s s'} (l : Lowered C sc st c f as s) (prep : Prepared C sc st.1 s s') :
      most (exprPotential (level k p sc).w) s'.exprs ≤ k sc f + m := by
    obtain ⟨c', bs, hc, hb, shape⟩ := lowered_cases h l all; obtain ⟨_, _, fn, bytes, narrow⟩ := prep
    refine Nat.le_trans (passed h fn bytes narrow) ?_; rcases shape with rfl | ⟨own, _⟩
    · simp only [RawStmt.exprs, most, exprPotential, (call f).1]; omega
    · simp only [own, most]; omega
  have one {t : RawStmt} {a : RawExpr} {sc'} (same : level k p sc' = level k p sc) (count : stmtCount t = 0)
      (none : calls t ++ owed t = []) (blocks : t.blocks = []) (exprs : t.exprs = [a])
      (ha : exprPotential (level k p sc).w a ≤ k sc f + m) := low (i := .stmt t) (sc' := sc') <|
    flat_le count none blocks (by simp only [exprs, same, most]; omega)
  have silent {t} (ht : Plain t) (none : owed t = []) : calls t ++ owed t = [] := by rw [q t ht, none]; rfl
  refine ⟨fun l prep he hr => low (Nat.le_trans (request_le q h keep hr)
      (Nat.le_trans (Nat.le_trans (le_most he) (own l prep)) (by omega))),
    fun {s c' yes no t} l prep ht => low ?_, fun l prep _ => one reader rfl (silent trivial rfl) rfl rfl
      (Nat.le_trans (le_most (.tail _ (.head _))) (own l prep)),
    fun x l prep _ hv => one rfl rfl (silent trivial rfl) rfl rfl
      (Nat.le_trans (keep sc _ _ hv) (Nat.le_trans (le_most (.tail _ (.head _))) (own l prep))),
    fun x l prep _ => one reader rfl (silent trivial rfl) rfl rfl
      (Nat.le_trans (Nat.le_of_eq (scheme_light ..).atom) (Nat.zero_le _))⟩
  obtain ⟨c₁, bs, _, hb, shape⟩ := lowered_cases h l all; obtain ⟨s₁, s₂, fn, bytes, narrow⟩ := prep
  have blocks : (RawStmt.ite c' yes no).blocks = s.blocks := (RawStmt.mapExprsM_blocks _ _ _ narrow).trans
    ((RawStmt.bytesStmt_blocks C _ _ _ bytes).trans (RawStmt.mapExprsM_blocks _ _ _ fn))
  rcases shape with rfl | ⟨_, children⟩
  · cases blocks
  rw [← blocks] at children
  rcases ht.elim (children yes (.head _) t) (children no (.tail _ (.head _)) t) with rfl | rfl | rfl
  · exact flat_le rfl (silent trivial rfl) rfl (by simp only [RawStmt.exprs, args_most, reader]; omega)
  · exact reverted_iff.mpr ⟨flat_le rfl (q _ trivial) rfl (by
      simp only [RawStmt.exprs, args_most, reader]; omega), by rw [reader, (call _).2]; omega⟩
  · exact flat_le rfl (silent trivial rfl) rfl (Nat.zero_le _)
/-! ## `revert f(as);` -/
open StatementRevertErrorGeneralOrder ElabControlProof HoistBuiltinDecreases
/-- The prepared operands cost strictly less than the statement, in either part. -/
private theorem prepared_lt [FreshNames] (h : Charges k) (prep : StmtDecreases.ErrorArgs C sc Γ f as bs) :
    exprPotentials (level k p sc).w bs ≤ exprPotentials (level k p sc).w as ∧
      exprPotentials (level k p sc).w as < paid calls (level k p) (.stmt (.revertErr f as)) sc := by
  obtain ⟨_, _, _, _, order, wide, fn, bytes, narrow⟩ := prep
  have := ordered (p := p) (sc := sc) h order; have := widened (p := p) (sc := sc) h wide
  have := passed (p := p) (sc := sc) h fn bytes narrow; simp only [RawStmt.exprs, args_most] at *
  have := (reverted_iff.mp (Nat.le_refl (paid calls (level k p) (.stmt (.revertErr f as)) sc))).2
  rw [(scheme_call callValueName).2] at this
  have := h.marker sc; omega
/-- **The requests of a prepared operand drop**, in either part. -/
theorem argument_lt [FreshNames] (q : Quiet calls) (h : Charges k) (keep : Keeps H k p)
    (prep : StmtDecreases.ErrorArgs C sc Γ f as bs) {a : RawExpr} (ha : a ∈ bs) {i : Call} (hr : Requests C H a i) :
    paid calls (level k p) i sc < paid calls (level k p) (.stmt (.revertErr f as)) sc :=
  have ⟨le, lt⟩ := prepared_lt h prep
  Nat.lt_of_le_of_lt (Nat.le_trans (request_le q h keep hr) (Nat.le_trans (argument_le _ ha) le)) lt
/-- Eager evaluation returns names and hoisted values. -/
private theorem eager_low [FreshNames] {g : RawExpr → Nat} (name : ∀ x, g (.name x) = 0)
    (hoist : RawExpr → ElabM (SProg C × RawExpr)) (as : List RawExpr) (types : List (Option PrimTy))
    (out : ∀ a ∈ as, ElabControlProof.Obs (hoist a) fun v => g v.2 ≤ n) :
    ElabControlProof.Obs (eagerArgsWith C hoist as false types) fun v => ∀ b ∈ v.2, g b ≤ n := by
  unfold eagerArgsWith
  refine obs_bind (obs_forIn (I := (∀ b ∈ ·.2, g b ≤ n)) _ _ nofun fun x hx s hs => ?_) fun s hs => obs_pure hs
  refine obs_bind (out x.1 ((List.mem_zipIdx hx).2.2 ▸ List.getElem_mem _)) fun v hv => ?_
  simp only [Bool.false_and, Bool.false_eq_true, if_false, pure_bind]
  refine obs_any fun _ => obs_bind (forceArg_output (R := fun _ b => g b ≤ n) (a := x.1) hv _) fun v' hv' => obs_pure ?_
  rintro s' (eq | eq) <;> cases eq; exact List.forall_mem_append.mpr ⟨hs, List.forall_mem_singleton.mpr (hv'.elim
    (fun ⟨x, e⟩ => by rw [e, name]; exact Nat.zero_le _) id)⟩
/-- **Every request of `revert f(as);` drops** in the leading part: also the statements of the
encoder, whose loops the payment would have to pay for, and the capture of the encoded bytes. -/
theorem revertErr_bounds [FreshNames] {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))] {μ : Call → ElabScope → α}
    (first : ∀ {i j sc sc'}, paid calls (level k .leading) i sc' < paid calls (level k .leading) j sc →
      WellFoundedRelation.rel (μ i sc') (μ j sc))
    (q : Quiet calls) (h : Charges k) (keep : Keeps H k .leading) (within : WithinV2 C H μ) : RevertErrorBounds C H μ := by
  have below {f as bs sc s} {Γ : ECtx} (prep : StmtDecreases.ErrorArgs C sc Γ f as bs)
      (bound : EncoderCodings.stmtCount (k sc) s ≤ exprPotentials (level k .leading sc).w as)
      (shape : Encoded (fun _ => True) s) : WellFoundedRelation.rel
        (weightedRank C μ (.stmt s) sc) (weightedRank C μ (.stmt (.revertErr f as)) sc) := by
    refine Prod.Lex.right _ (first (Nat.lt_of_le_of_lt ?_ (prepared_lt h prep).2))
    refine Nat.le_trans ?_ (Nat.le_trans (LeadingCount.peak_le_stmtCount (k sc) s) bound)
    simp [paid, valueOf, encoded_quiet q shape, most, scheme]
  have byte sc : k sc "uint8" = 0 := h.free sc _ (.fixed (by decide))
  refine ⟨fun f as bs sc Γ prep a ha i hr => first (argument_lt q h keep prep ha hr), ?_, ?_⟩
  · intro f as bs sc Γ prep sig vals marks st memo ready site s sc' st' memo' reached
    obtain ⟨_, _, _, _, _, _, _, _, _, run, _⟩ := ready.prefixRun
    have low := eager_low (g := count (k sc)) (fun _ => rfl) _ bs _ (fun a ha sc' st m v st' m' run =>
      Nat.le_trans (keep sc a v.2 (within a sc' v ⟨st, m, st', m', run⟩))
        (Nat.le_trans (argument_le _ ha) (prepared_lt (calls := calls) h prep).1)) _ _ _ _ _ _ run
    obtain ⟨⟨⟩, bound⟩ := (EncoderCodings.standard_hold (byte sc) false vals marks _ low
      (fun e eq => by cases eq; exact Nat.zero_le _) _ sc st memo).1 _ _ _ _ _ reached
    have shape := (EncoderStatements.standard_covered (V := fun _ => True) false vals marks _ (fun _ _ => trivial)
      (fun _ _ => trivial) _ sc st memo).1 _ _ _ _ _ reached
    exact below prep bound shape.2
  · intro f as bs sc Γ prep sig vals marks st memo ready Q bytes st' memo' run _ tag s sc' _ _ reached
    obtain ⟨x, ⟨⟩⟩ := encode_result_name C _ true false vals marks _ sc st st' memo memo' _ run
    obtain ⟨⟨⟩, bound⟩ := (EncoderCodings.bytes_hold (u := k sc) (n := 0) (a := .name x) (Nat.le_refl 0)
      _ sc st' memo').1 _ _ _ _ _ reached
    have shape := (EncoderStatements.bytes_shape (V := fun _ => True) trivial _ sc st' memo').1 _ _ _ _ _ reached
    exact below prep (Nat.le_trans bound (Nat.zero_le _)) shape.2
/-! ## The two fields -/
private theorem silent (hf : OutputCodings.Silent f) : Written f := hf.elim
  (.primitive <| .inr <| .inl ·) (·.elim (fun e => .fixed (e ▸ by decide)) (.primitive <| .inl ·))
/-- **`Keeps` holds in both parts** at every measured knot: charges `k`, and `k'` at least the landed payment. -/
theorem kept [FreshNames] {α : Type} [WellFoundedRelation α] [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : Call → ElabScope → α) {k' : ElabScope → String → Nat} (h : Charges k) (h' : Charges k')
    (le : ∀ sc f, hoistWeights.call f ≤ k' sc f) : ∃ H, WithinV2 C H μ ∧ Keeps H k .leading ∧ Keeps H k' .payment := by
  exact ⟨fun a b => (∀ sc, count (k sc) b ≤ count (k sc) a) ∧
      ∀ sc, SlicePayment.cost (k' sc) b ≤ SlicePayment.cost (k' sc) a,
    fun e sc v run => ⟨(SliceCodings.outputsWithin_count _ C (h.free · · <| silent ·) e sc v run).1, fun sc' =>
      OutputsPaymentCharges.outputsWithin_cost (h'.free sc' · <| silent ·) (le sc')
        (OutputsPayment.outputsWithin_hoistLoops _ C) e sc v run⟩, fun sc _ _ h => h.1 sc, fun sc _ _ h => h.2 sc⟩
/-- The rank whose first component is the leading part with the added charge. -/
abbrev rank (calls : RawStmt → List RawExpr) (k : ElabScope → String → Nat)
    (P q : Call → ElabScope → Nat) : Call → ElabScope → (Nat × Nat) × Nat :=
  StatementLexLift.pair (StatementLexLift.pair (paid calls (level k .leading)) P) q
/-- **The fields `revertErr` and `requireErr` of `StatementCasesV2.StatementFamilies`**, whatever the
payment `P` and the last component `q` are: no request ties in the leading part. -/
theorem fields [FreshNames] {P l : Call → ElabScope → Nat} (q : Quiet calls) (h : Charges k) :
    (∀ e as, StatementCasesV2.Always C (rank calls k P l) (.revertErr e as)) ∧
      ∀ c e as, StatementCasesV2.Always C (rank calls k P l) (.requireErr c e as) := by
  have within : WithinV2 C (fun a b => ∀ sc, count (k sc) b ≤ count (k sc) a) (rank calls k P l) :=
    fun e sc v run => (SliceCodings.outputsWithin_count _ C (h.free · · <| silent ·) e sc v run).1
  have first {i j sc sc'} (low : paid calls (level k .leading) i sc' < paid calls (level k .leading) j sc) :
      WellFoundedRelation.rel (rank calls k P l i sc') (rank calls k P l j sc) := Prod.Lex.left _ _ (Prod.Lex.left _ _ low)
  have keep : Keeps (fun a b => ∀ sc, count (k sc) b ≤ count (k sc) a) k .leading := fun sc _ _ hab => hab sc
  exact ⟨StatementRevertErrorGeneralOrder.revertErr (revertErr_bounds first q h keep within) within,
    StatementRequireErrorGeneralOrder.requireErr within (requireErr_bounds first q h keep)⟩
/-- **The two landed charges, raised to their reserves** on a set `K` of names, meet the premises:
the leading one is `DecodeDeclaredSlice.leadV2` with reserve 1, the payment has reserve 3. -/
theorem landed_charges {K : ElabScope → String → Prop} (mem : ∀ sc, K sc callValueName)
    (out : ∀ sc f, Written f → ¬ K sc f) (reader : ∀ sc, K {sc with top := false} = K sc) :
    Charges (fun sc => charge (K sc) 1 (DecodeDeclaredSlice.leadV2 sc)) ∧
      Charges (fun sc => charge (K sc) 3 (sliced hoistWeights.call)) := by
  have raised {r} {u : ElabScope → String → Nat} (pos : 0 < r) (free : ∀ sc f, Written f → u sc f = 0)
      (keeps : ∀ sc, u {sc with top := false} = u sc) : Charges fun sc => charge (K sc) r (u sc) :=
    ⟨fun sc f h => (if_neg (out sc f h)).trans (free sc f h),
      fun sc => by simp only [charge, if_pos (mem sc)]; omega, fun sc => by simp only [reader, keeps]⟩
  refine ⟨raised (by decide) (fun sc f h => ?_) fun _ => rfl,
    raised (u := fun _ => sliced hoistWeights.call) (by decide) (fun _ f h => ?_) fun _ => rfl⟩
  · have raw := PassCodings.coding_unwritten h
    refine (DecodeDeclaredSlice.leadV2_other fun hf => raw ?_).trans (LeadingCount.lead_other raw)
    exact (by decide : ∀ g ∈ ["abi.decode", abiDecodeName, "#sliceDecode"], g ∈ CallCodings.coders) f hf
  · by_cases eq : f = bytesLitName
    · subst eq; exact (by decide : sliced hoistWeights.call bytesLitName = 0)
    · exact PassPaymentCharges.sliced_free.free f h eq
/-- **`RaisedEntry.entry` is `level`**, by definition, and its raised names are such a set. -/
example (r u p) : RaisedEntry.entry r u p = level (fun sc => charge (RaisedEntry.Raised sc) r (u sc)) p := rfl
example [FreshNames] (P l : Call → ElabScope → Nat) := fields (C := C) (P := P) (l := l) roots_quiet
  (landed_charges (K := RaisedEntry.Raised) (fun _ => .inl rfl) (fun _ _ => RaisedEntry.raised_written) fun _ => rfl).1
/-- The landed payment is such a `k'`. -/
example {K : ElabScope → String → Prop} (sc f) : hoistWeights.call f ≤ charge (K sc) 3 (sliced hoistWeights.call) f :=
  Nat.le_trans (OutputsPaymentCharges.sliced_landed f) (charge_le _ _).1
/-! ## Where a component without the charge rises -/
/-- **Without the charge `Bounds` is refuted at an undeclared error**; both parts rise: where `f` is charged
and no error, and the byte pass keeps `f()`, `require(true, f());` meets the premises of the field
`hoist` at the call `f()`, which costs the charge of `f`, while the statement costs nothing. So
`Bounds` fails whatever the output relation, the payment and the last component are. -/
theorem rises [FreshNames] (q : Quiet calls) (pos : 0 < k sc f) (st : ECtx × Nat)
    (kept : bytesPure C st.1 (.call f []) = .ok (.call f [])) (noError : lookupBy f C.errors = none) :
    let s := RawStmt.requireReason (.bool true) (.call f [])
    (Lowered C sc st (.bool true) f [] s ∧ Prepared C sc st.1 s s) ∧
    (∀ p, valueOf calls (level k p) (.stmt (.requireErr (.bool true) f [])) sc = 0 ∧
      valueOf calls (level k p) (.hoist (.call f [])) sc = k sc f) ∧
    ∀ P l, ¬ Bounds C H (StatementLexLift.pair (StatementLexLift.pair
      (valueOf calls (level k .leading)) P) l) (.bool true) f [] sc st := by
  intro s
  have route : Lowered C sc st (.bool true) f [] s ∧ Prepared C sc st.1 s s := by
    refine ⟨⟨.bool true, [], [], {}, {}, ?_, ?_, .inl ⟨noError, rfl⟩⟩, ⟨s, s, ?_, ?_, ?_⟩⟩
    · rfl
    · simp only [entryErrorArgs, noError]; rfl
    · simp only [s, RawStmt.mapExprsM, fnPure_call_nil, (fnPure_other C st.1).2.2.1]; rfl
    · simp only [s, bytesStmt, RawStmt.mapExprsM, kept, (bytesPure_other C st.1).2.2.1]; rfl
    · simp only [s, RawStmt.mapExprsM, narrowPure_call, (narrowPure_other C sc.unchecked st.1).2.2.1]; rfl
  have costs p : valueOf calls (level k p) (.stmt (.requireErr (.bool true) f [])) sc = 0 ∧
      valueOf calls (level k p) (.hoist (.call f [])) sc = k sc f := by
    cases p <;> simp [valueOf, value, RawStmt.flatMapDeep_eq, RawStmt.blocks, q (.requireErr _ _ _) trivial,
      peak, most, RawStmt.exprs, stmtCount, scheme, exprPotential, exprPotentials, OutputCodings.callWeights,
      SlicePayment.withCalls, hoistWeights]
  refine ⟨route, costs, fun P l b => ?_⟩
  have low := NestedOrdinaryOutside.stays_pair_iff.mp
    (StatementLexLift.rel_iff.mp (b.hoist route.1 route.2 (.tail _ (.head _)) (.call _ []))).stays
  have := costs .leading; unfold NestedOrdinaryOutside.NestedLow at low; omega
/-- **`string.concat()` is charged and kept** at the leading charge of `landed_charges`, in every scope and
contract that does not declare it as a function. Nothing is stated about the payment. -/
theorem concat_charged [FreshNames] {K : ElabScope → String → Prop}
    (scope : sc.funs.all (·.1 != "string.concat") = true) (undeclared : lookupBy "string.concat" C.funs = none) :
    0 < charge (K sc) 1 (DecodeDeclaredSlice.leadV2 sc) "string.concat" ∧
      bytesPure C Γ (.call "string.concat" []) = .ok (.call "string.concat" []) := by
  refine ⟨?_, ?_⟩
  · refine Nat.lt_of_lt_of_le ?_ (charge_le _ _).1
    rw [DecodeDeclaredSlice.leadV2_other (by decide), LeadingCount.lead_encoder (by decide) scope]; exact Nat.one_pos
  · have start (p : String) (h : 0 < p.endPos.byteIdx) (ne : "string.concat".get 0 ≠ p.get 0) :=
      HoistConditional.prefix_first_ne_export "string.concat" p h ne
    rw [bytesPure_call C Γ _ _ (by decide)]
    simp only [undeclared, bytesTy?, start "bytes" (by decide) (by decide), start "#bytesPrefix" (by decide) (by decide)]; rfl
/-- **A call of a name outside `C.funs` passes the check of a reason only at one of eight names.** -/
theorem accepted [FreshNames] {C : Contract} {Γ : ECtx} {f : String} {as : List RawExpr}
    (undeclared : lookupBy f C.funs = none) (text : stringReason? C Γ (.call f as) = true) :
    f ∈ ["string", "string.concat", "abi.decode", "#abiDecode", "#sliceCopy", "#sliceRaw", "#sliceDesc", bytesLitName] := by
  refine Classical.byContradiction fun out => ?_
  obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈⟩ := by simpa using out
  have rows : dynBytesRows.contains ("#string", 1) = false := by decide
  have lit : (RawExpr.call f as).bytesLit? = none := by unfold RawExpr.bytesLit?; split <;> simp_all
  have shape : (exprShape C Γ (.call f as)).contains ("#string", 1) = false := by
    rw [exprShape.eq_def]; split <;> try (simp_all; done)
    rename_i eq; cases eq; simp only [undeclared]
    by_cases b : f = "bytes" <;> simp [b, n₁, n₂, n₃, n₄, n₈] <;> (repeat' split) <;>
      first | exact rows | simp | decide | simp_all
  rw [stringReason?.eq_def] at text; split at text <;> simp_all
/-- `uint[][][]`, the parameter of the only error `E` of the contract `one`. -/
private def cube : RefTy := .array (.ref (.array (.ref (.array (.prim .uint)))))
private def one : Contract := { vars := [], funs := [], errors := [("E", { params := [("x", .ref cube)], body := [] })] }
/-- Production at `s`, up to a request at which `stop` gives a text. -/
private def meter (stop : Call → ElabScope → Option String) : Nat → Knot Call (Call.Res one)
  | 0, _, _ => throw "deeper"
  | n + 1, i, sc => if let some e := stop i sc then throw e else knotF one (meter stop n) i sc
private def run (stop : Call → ElabScope → Option String) (s : RawStmt) (Γ : ECtx) : String :=
  match knotF one (meter stop 12) (.stmt s) { funs := [], retainFailureData := true } (Γ, 0) {} with
  | .ok _ => "done" | .error e => e
/-- The payment with the added charge and reserve 3 at `#callValue`. -/
private def price : Call → ElabScope → Nat :=
  paid roots (level (fun _ f => if f = callValueName then 3 else sliced hoistWeights.call f) .payment)
-- **The first run**: production asks for `string.concat()`.
#guard run (fun | .hoist (.call f []), _ => some f | _, _ => none) (.requireErr (.bool true) "string.concat" [])
  [] == "string.concat"
-- **The second run**: `revert E(x);` costs 3, and a `while` loop of the encoder costs 4.
private def cubeError : RawStmt := .revertErr "E" [.name "x"]
#guard price (.stmt cubeError) { funs := [] } == 3
#guard run (fun i sc => if i matches .stmt (.whileLoop ..) && price i sc > 3 then some s!"costs {price i sc}" else none)
  cubeError [("x", .mem cube)] == "costs 4"
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementErrors.fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fields
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementErrors.rises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rises
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementErrors.valueOf_roots' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms valueOf_roots
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementErrors.paid_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms paid_eq
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementErrors.required_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms required_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementErrors.reverted_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms reverted_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementErrors.nested_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms nested_le
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementErrors.concat_charged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms concat_charged
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementErrors.accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms accepted
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementErrors.kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms kept
end Solidity.ElabKnotLaws.RankClosed.EntryStatementErrors

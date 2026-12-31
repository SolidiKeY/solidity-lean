import Solidity.Correctness.Elab.KnotStable.RankClosed.EncoderGeneratedLeading
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementRevertErrorGeneralOrder
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementRequireErrorGeneralOrder

/-!
# `require(c, f(as));` and `revert f(as);` at the raised rank

Where `f` is no custom error, `require(c, f(as));` becomes a requirement whose reason is the call `f(as)`.
At `DispatchReserve.raised` that call costs the reserve for `f` in `K` and the statement does not charge
it, so the request can rise in both parts (`landed_call_iff`, `landed_rises`). `errorRoots` charges it,
as one more list of calls beside `roots`, also where `f` is a custom error and no call is made. With it
every request of the two fields drops in the leading component (`fields`), whatever comes after it. In
the payment part (`callable_payment`) `requireErr_bounds` and `argument_lt` give the same but for `revertErr`'s
encoder loops and memory capture, which are not compared there.

* The list is used only through `Covers`; `covers_append` allows a further list on calls, `try` and sends.
* No fact about hoisted outputs is assumed in `fields`. Neither statement requests a `.callRet`, so the
  entry inequality `hoist_callRet_iff` is not used. Failure data without references requests nothing.
* **Parents.** No arm requests a `requireErr`, and only `requireErr` requests a `revertErr`; both also
  come from the source, through a block (`nestedWith_le`, at one scheme), an `unchecked`, a lowered loop, or
  the body that a `.callRet` runs, with its rewrites. The last three must cover the charge too: open here.
* `RaisedStatementErrors` gives the two fields without the added charge, from its hypotheses `CallPaid`
  and `encoder`; `fields` needs neither. `Solidity.Goals.elabKernelTotal` stays open.
-/
namespace Solidity.ElabKnotLaws.RankClosed.RaisedStatementError
open Semantics ElabV2 ElabV3 ElabAgree ElabAgree.HoistCallTailDecreases DispatchReserve
open HoistBuiltinDecreases (Encoded)
open AnyHoistV2 (WithinV2)
open LoopCodings (most peak most_le peaks_le peak_le)
open ElabLoopMeasure (stmtCount)
open OutputCodings (count)
open StatementLexLift (pair)
open StmtDecreases (bind_ok)
open LoopPreparationPeak (ByteCasts)

/-! ## A component with any list of calls -/
/-- `Scheme.weight` with the calls of a statement read by `calls`. -/
def weightWith (calls : RawStmt → List RawExpr) (R : Scheme) (s : RawStmt) : Nat :=
  max (peak (exprPotential R.w) s) (most R.root (s.flatMapDeep calls))
/-- `DispatchReserve.value` with the calls of a statement read by `calls`. -/
def valueWith (calls : RawStmt → List RawExpr) (S : ElabScope → Scheme) : Call → ElabScope → Nat
  | .stmt s, sc => weightWith calls (S sc) s + (S sc).unit * stmtCount s
  | i, sc => value S i sc
/-- The same without any call of a statement. -/
def valueBare (S : ElabScope → Scheme) : Call → ElabScope → Nat
  | .stmt s, sc => peak (exprPotential (S sc).w) s + (S sc).unit * stmtCount s
  | i, sc => value S i sc
/-- **The added charge.** `require(c, f(as));` pays for the call of `f`, around a call of `#callValue`
that holds the operands; `revert f(as);` pays for the call of `f`. -/
def errorRoots : RawStmt → List RawExpr
  | .requireErr c f as => [.call f [.call callValueName (c :: as)]]
  | .revertErr f as => [.call f as]
  | _ => []
variable {calls : RawStmt → List RawExpr} {R : Scheme} {S : ElabScope → Scheme} {n : Nat}
  {sc sc' : ElabScope} {s : RawStmt} {f : String} {as bs : List RawExpr}
/-- At the landed list this is the landed component. -/
theorem valueWith_roots : valueWith roots S = value S := by funext i sc; cases i <;> rfl
theorem weightWith_le : weightWith calls R s ≤ n ↔ (∀ e ∈ s.exprs, exprPotential R.w e ≤ n) ∧
    (∀ e ∈ calls s, R.root e ≤ n) ∧ ∀ b ∈ s.blocks, ∀ t ∈ b, weightWith calls R t ≤ n := by
  rw [weightWith, Nat.max_le, peak_le, RawStmt.flatMapDeep_eq]
  simp only [weightWith, Nat.max_le, peaks_le, most_le, List.mem_append, List.mem_flatMap]
  grind
/-- **To a statement of a block**, for any list, where both scopes have the same scheme. -/
theorem nestedWith_le {t : RawStmt} {b : List RawStmt} (hb : b ∈ s.blocks) (ht : t ∈ b)
    (same : S sc' = S sc) : valueWith calls S (.stmt t) sc' ≤ valueWith calls S (.stmt s) sc := by
  rw [valueWith, valueWith, same]
  exact Nat.add_le_add ((weightWith_le.mp (Nat.le_refl _)).2.2 b hb t ht)
    (Nat.mul_le_mul_left _ (Nat.le_trans (mem_le ht).1 (block_le hb).1))
private theorem flat_le (count : stmtCount s = 0) (none : calls s = []) (blocks : s.blocks = [])
    (all : ∀ e ∈ s.exprs, exprPotential (S sc).w e ≤ n) : valueWith calls S (.stmt s) sc ≤ n := by
  rw [valueWith, count, Nat.mul_zero, Nat.add_zero, weightWith_le, none, blocks]
  exact ⟨all, nofun, nofun⟩
private theorem root_le (h : .call f as ∈ calls s) :
    (S sc).head f + exprPotentials (S sc).w as ≤ valueWith calls S (.stmt s) sc :=
  Nat.le_trans ((weightWith_le.mp (Nat.le_refl (weightWith calls (S sc) s))).2.1 _ h)
    (Nat.le_add_right _ _)
/-- The statements that a list of calls must leave uncharged here. -/
def Plain : RawStmt → Prop
  | .call .. | .tryCall .. | .send .. | .requireErr .. | .revertErr .. => False
  | _ => True
/-- **What the two fields need of a list of calls.** The proofs use the list only through this. -/
structure Covers (calls : RawStmt → List RawExpr) : Prop where
  plain : ∀ s, Plain s → calls s = []
  required : ∀ c f as, .call f [.call callValueName (c :: as)] ∈ calls (.requireErr c f as)
  reverted : ∀ f as, calls (.revertErr f as) = [.call f as]
/-- **The landed list, a further list and the added charge**: `extra` may charge calls, `try` and
sends, where a charge for self calls belongs; `fun _ => []` is allowed. -/
theorem covers_append {extra : RawStmt → List RawExpr} (plain : ∀ s, Plain s → extra s = [])
    (error : ∀ f as, extra (.revertErr f as) = []) :
    Covers fun s => roots s ++ extra s ++ errorRoots s where
  plain s h := by rw [plain s h]; cases s <;> first | rfl | exact h.elim
  required c f as := List.mem_append_right _ (.head _)
  reverted f as := by rw [error]; rfl
private theorem requests_cases {C : Contract} {H : RawExpr → RawExpr → Prop} {a : RawExpr} {i : Call}
    (h : Requests C H a i) : (∃ e, i = .hoist e) ∨ ∃ s e, i = .stmt s ∧ Generated H e s := by
  induction h with
  | call | named => exact .inl ⟨_, rfl⟩
  | operand _ _ ih => exact ih
  | generated g => exact .inr ⟨_, _, rfl, g⟩
/-- **No encoder statement holds a call of the list**, at any depth. -/
theorem encoded_plain (cov : Covers calls) {V : RawExpr → Prop} (h : Encoded V s) :
    s.flatMapDeep calls = [] := by
  induction h with
  | word | memory | assign | byte =>
    exact (RawStmt.flatMapDeep_eq _ _).trans (congrArg (· ++ []) (cov.plain _ (by trivial)))
  | loop _ _ ih =>
    refine (RawStmt.flatMapDeep_eq _ _).trans ((congrArg (· ++ _) (cov.plain _ (by trivial))).trans ?_)
    simpa only [RawStmt.blocks, List.nil_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil] using List.flatMap_eq_nil_iff.mpr ih

/-! ## The premises on a scheme -/
/-- **What the comparisons below need of a scheme at one scope.** `output` is the fact about the
output relation `H`, a named input. -/
structure Meets (C : Contract) [FreshNames] (H : RawExpr → RawExpr → Prop)
    (S : ElabScope → Scheme) (sc : ElabScope) : Prop where
  atom : (S sc).w.atom = 0
  head : ∀ f, 0 < (S sc).head f
  enter : ∀ f, (S sc).w.call f ≤ (S sc).head f
  nested : 0 < (S sc).w.call callValueName
  reader : S {sc with top := false} = S sc
  order : ∀ a b, a.orderNamed sc.funs = .ok b → exprPotential (S sc).w b ≤ exprPotential (S sc).w a
  passes : ∀ Γ unc a b, fnPure C Γ a = .ok b ∨ bytesPure C Γ a = .ok b ∨
    narrowPure C unc Γ a = .ok b → exprPotential (S sc).w b ≤ exprPotential (S sc).w a
  casts : ByteCasts (exprPotential (S sc).w)
  output : ∀ a b, H a b → exprPotential (S sc).w b ≤ exprPotential (S sc).w a
  requests : ∀ a i, Requests C H a i → valueBare S i sc ≤ exprPotential (S sc).w a
private theorem mapped {F : RawExpr → Except String RawExpr} {g : RawExpr → Nat} {s s' : RawStmt}
    (run : s.mapExprsM F = .ok s') (keep : ∀ a b, F a = .ok b → g b ≤ g a)
    (all : ∀ e ∈ s.exprs, g e ≤ n) (e : RawExpr) (he : e ∈ s'.exprs) : g e ≤ n := by
  obtain ⟨x, hx, rfl | step⟩ := RawStmt.mapExprsM_origin F s s' run e he
  · exact all _ hx
  · exact Nat.le_trans (keep _ _ step) (all x hx)
private theorem mapM_low {α : Type} {F : α → Except String RawExpr} {g : RawExpr → Nat} :
    ∀ {xs : List α} {ys : List RawExpr}, xs.mapM F = .ok ys →
      (∀ x ∈ xs, ∀ y, F x = .ok y → g y ≤ n) → ∀ y ∈ ys, g y ≤ n
  | [], _, run, _ => by cases run; nofun
  | x :: xs, _, run, low => by
    rw [List.mapM_cons] at run
    obtain ⟨y, hy, run⟩ := bind_ok run
    obtain ⟨ys, hs, ⟨⟩⟩ := bind_ok run
    have low := List.forall_mem_cons.mp low
    exact List.forall_mem_cons.mpr ⟨low.1 y hy, mapM_low hs low.2⟩
private theorem args_le {w : ExprWeights} : exprPotentials w as ≤ n ↔ ∀ e ∈ as, exprPotential w e ≤ n :=
  ⟨fun h _ he => Nat.le_trans (argument_le _ he) h, potentials_le _ _ _⟩

variable [FreshNames] {C : Contract} {H : RawExpr → RawExpr → Prop} {Γ : ECtx}
/-- The three later passes keep a bound on the expressions of a statement. -/
private theorem passed (m : Meets C H S sc) {unc : Bool} {s₁ s₂ s' : RawStmt}
    (fn : s.mapExprsM (fnPure C Γ) = .ok s₁) (bytes : bytesStmt C Γ s₁ = .ok s₂)
    (narrow : s₂.mapExprsM (narrowPure C unc Γ) = .ok s')
    (all : ∀ e ∈ s.exprs, exprPotential (S sc).w e ≤ n) : ∀ e ∈ s'.exprs, exprPotential (S sc).w e ≤ n := by
  refine mapped narrow (fun a b h => m.passes Γ unc a b (.inr (.inr h))) ?_
  unfold bytesStmt at bytes
  obtain ⟨mid, step, finish⟩ := bind_ok bytes
  have own := mapped step (fun a b h => m.passes Γ unc a b (.inr (.inl h)))
    (mapped fn (fun a b h => m.passes Γ unc a b (.inl h)) all)
  split at finish
  case h_5 => cases finish; exact own
  all_goals
    obtain ⟨c, conv, ⟨⟩⟩ := bind_ok finish
    have := LoopPreparationPeak.toBytesAt_keep m.casts _ _ _ _ conv
    simp only [RawStmt.exprs, Option.toList_some, List.forall_mem_cons, List.not_mem_nil,
      false_implies, implies_true, and_true] at own ⊢
    omega
/-- Conversion of the operands of an error to its parameters. -/
private theorem widened (m : Meets C H S sc) (run : StmtDecreases.Widened C Γ f as bs)
    (all : ∀ a ∈ as, exprPotential (S sc).w a ≤ n) : ∀ b ∈ bs, exprPotential (S sc).w b ≤ n := by
  unfold StmtDecreases.Widened at run
  split at run
  · exact run ▸ all
  · exact mapM_low run fun x hx b conv => Nat.le_trans
      (LoopPreparationPeak.toBytesAt_keep m.casts _ _ _ _ conv) (all _ (List.of_mem_zip hx).2)

/-- A request of an expression, which holds no call of the list, costs at most the expression. -/
theorem request_le (cov : Covers calls) (m : Meets C H S sc) {a : RawExpr} {i : Call}
    (h : Requests C H a i) : valueWith calls S i sc ≤ exprPotential (S sc).w a := by
  refine Nat.le_trans (Nat.le_of_eq ?_) (m.requests a i h)
  rcases requests_cases h with ⟨e, rfl⟩ | ⟨s, e, rfl, g⟩
  · rfl
  suffices s.flatMapDeep calls = [] by simp only [valueWith, weightWith, valueBare, this, most, Nat.max_zero]
  cases g
  case assign | opAssign => simp [RawStmt.flatMapDeep_eq, RawStmt.blocks, cov.plain, Plain]
  all_goals
    rename_i hs
    simp only [powerBlock, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> simp [RawStmt.flatMapDeep_eq, RawStmt.blocks, cov.plain, Plain]
/-! ## `require(c, f(as));` -/
section Require
open StatementRequireErrorGeneralOrder
omit [FreshNames] in
/-- **The call that `require(c, f(as));` becomes, exactly**: at the landed component it stays below
the statement if and only if its charge and that of `bs` are covered by the condition and `as`. -/
theorem landed_call_iff {c : RawExpr} :
    value S (.hoist (.call f bs)) sc ≤ value S (.stmt (.requireErr c f as)) sc ↔
      (S sc).w.call f + exprPotentials (S sc).w bs ≤ exprPotentials (S sc).w (c :: as) := by
  suffices value S (.stmt (.requireErr c f as)) sc = exprPotentials (S sc).w (c :: as) by rw [this]; rfl
  rw [← valueWith_roots]
  refine Nat.le_antisymm (flat_le rfl rfl rfl (args_le.mp (Nat.le_refl _)))
    (args_le.mpr fun e he => Nat.le_trans ?_ (Nat.le_add_right _ _))
  exact (weightWith_le.mp (Nat.le_refl (weightWith roots (S sc) (.requireErr c f as)))).1 e he
/-- What the lowering gives: the operands stay low, and the statement is one of three. -/
private theorem lowered_cases (m : Meets C H S sc) {st : ECtx × Nat} {c : RawExpr}
    (h : Lowered C sc st c f as s) (all : ∀ e ∈ c :: as, exprPotential (S sc).w e ≤ n) :
    ∃ c' bs, exprPotential (S sc).w c' ≤ n ∧ (∀ b ∈ bs, exprPotential (S sc).w b ≤ n) ∧
      (s = .requireReason c' (.call f bs) ∨ s.exprs = [c'] ∧ ∀ b ∈ s.blocks, ∀ t ∈ b,
        t = .eval bs ∨ t = .revertErr f bs ∨ t = .revert) := by
  obtain ⟨c', as', bs, _, _, order, wide, shape⟩ := h
  have low := mapped order m.order all
  simp only [RawStmt.exprs, List.forall_mem_cons] at low
  refine ⟨c', bs, low.1, widened m (StmtDecreases.widen_ok wide).1 low.2, ?_⟩
  rcases shape with ⟨_, rfl⟩ | ⟨d, total, _, _, _, rfl⟩
  · exact .inl rfl
  · refine .inr ?_
    unfold RawStmt.requireWith
    repeat' split
    all_goals simp [RawStmt.exprs, RawStmt.blocks]

/-- **Every request of `requireErr` drops**, in any order `p` that drops where the component does. -/
theorem requireErr_bounds {α : Type} [WellFoundedRelation α] {p : Call → ElabScope → α}
    (first : ∀ {i j sc sc'}, valueWith calls S i sc' < valueWith calls S j sc →
      WellFoundedRelation.rel (p i sc') (p j sc))
    (cov : Covers calls) (m : Meets C H S sc) (c : RawExpr) (f : String) (as : List RawExpr)
    (st : ECtx × Nat) : Bounds C H p c f as sc st := by
  generalize eq : (S sc).head f + exprPotentials (S sc).w (c :: as) = k
  have all := args_le.mp (Nat.le_refl (exprPotentials (S sc).w (c :: as)))
  have lt : k < valueWith calls S (.stmt (.requireErr c f as)) sc := by
    have := root_le (S := S) (sc := sc) (cov.required c f as)
    have := m.nested
    simp only [exprPotentials, exprPotential] at *; omega
  have own {s s'} (h : Lowered C sc st c f as s) (prep : Prepared C sc st.1 s s') :
      ∀ e ∈ s'.exprs, exprPotential (S sc).w e ≤ k := by
    obtain ⟨c', bs, hc, hb, shape⟩ := lowered_cases m h all
    obtain ⟨_, _, fn, bytes, narrow⟩ := prep
    refine passed m fn bytes narrow ?_
    rcases shape with rfl | ⟨own, _⟩
    · have := args_le.mpr hb; have := m.enter f
      simp only [RawStmt.exprs, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, exprPotential]
      omega
    · rw [own]; intro e he; cases List.mem_singleton.mp he; omega
  have low {i sc'} (h : valueWith calls S i sc' ≤ k) := first (Nat.lt_of_le_of_lt h lt)
  have one {t : RawStmt} {a : RawExpr} {sc'} (same : S sc' = S sc) (count : stmtCount t = 0)
      (plain : calls t = []) (blocks : t.blocks = []) (exprs : t.exprs = [a])
      (ha : exprPotential (S sc).w a ≤ k) := low (i := .stmt t) (sc' := sc') <|
    flat_le count plain blocks fun e he => by
      rw [exprs] at he; cases List.mem_singleton.mp he; rw [same]; exact ha
  refine ⟨fun h prep he hr => low (Nat.le_trans (request_le cov m hr) (own h prep _ he)),
    fun {s c' yes no t} h prep ht => low ?_,
    fun h prep _ => one m.reader rfl (cov.plain _ trivial) rfl rfl (own h prep _ (.tail _ (.head _))),
    fun x h prep _ hv => one rfl rfl (cov.plain _ trivial) rfl rfl
      (Nat.le_trans (m.output _ _ hv) (own h prep _ (.tail _ (.head _)))),
    fun x h prep _ => one m.reader rfl (cov.plain _ trivial) rfl rfl
      (by rw [exprPotential, m.atom]; exact Nat.zero_le _)⟩
  obtain ⟨c₁, bs, _, hb, shape⟩ := lowered_cases m h all
  obtain ⟨s₁, s₂, fn, bytes, narrow⟩ := prep
  have blocks : (RawStmt.ite c' yes no).blocks = s.blocks := (RawStmt.mapExprsM_blocks _ _ _ narrow).trans
    ((RawStmt.bytesStmt_blocks C _ _ _ bytes).trans (RawStmt.mapExprsM_blocks _ _ _ fn))
  rcases shape with rfl | ⟨_, children⟩
  · cases blocks
  rw [← blocks] at children
  have hb' (b) (h : b ∈ bs) : exprPotential (S {sc with top := false}).w b ≤ k := by
    rw [m.reader]; exact Nat.le_trans (hb b h) (eq ▸ Nat.le_add_left _ _)
  rcases ht.elim (children yes (.head _) t) (children no (.tail _ (.head _)) t) with rfl | rfl | rfl
  · exact flat_le rfl (cov.plain _ trivial) rfl hb'
  · rw [valueWith, show stmtCount (.revertErr f bs) = 0 from rfl, Nat.mul_zero, Nat.add_zero,
      weightWith_le, cov.reverted]
    refine ⟨hb', fun e he => ?_, nofun⟩
    cases List.mem_singleton.mp he
    rw [m.reader, ← eq]; exact Nat.add_le_add_left (args_le.mpr hb) _
  · exact flat_le rfl (cov.plain _ trivial) rfl nofun
end Require
/-! ## `revert f(as);` -/
section Revert
open StatementRevertErrorGeneralOrder ElabControlProof HoistBuiltinDecreases
/-- The prepared operands cost strictly less than the statement. -/
private theorem prepared_lt (cov : Covers calls) (m : Meets C H S sc)
    (prep : StmtDecreases.ErrorArgs C sc Γ f as bs) :
    exprPotentials (S sc).w bs ≤ exprPotentials (S sc).w as ∧
      exprPotentials (S sc).w as < valueWith calls S (.stmt (.revertErr f as)) sc := by
  obtain ⟨_, _, _, _, order, wide, fn, bytes, narrow⟩ := prep
  refine ⟨args_le.mpr (passed m fn bytes narrow
    (widened m wide (mapped order m.order (args_le.mp (Nat.le_refl _))))), ?_⟩
  have : (S sc).head f + _ ≤ valueWith calls S (.stmt (.revertErr f as)) sc :=
    root_le (by rw [cov.reverted]; exact .head _)
  have := m.head f
  omega
/-- **The requests of a prepared operand drop**, in every component that meets the premises. -/
theorem argument_lt (cov : Covers calls) (m : Meets C H S sc)
    (prep : StmtDecreases.ErrorArgs C sc Γ f as bs) {a : RawExpr} (ha : a ∈ bs) {i : Call}
    (h : Requests C H a i) : valueWith calls S i sc < valueWith calls S (.stmt (.revertErr f as)) sc :=
  have ⟨le, lt⟩ := prepared_lt cov m prep
  Nat.lt_of_le_of_lt (Nat.le_trans (request_le cov m h) (Nat.le_trans (argument_le _ ha) le)) lt
/-- **Eager evaluation** returns names and outputs of its arguments. -/
theorem eager_output (hoist : RawExpr → ElabM (SProg C × RawExpr)) (as : List RawExpr)
    (types : List (Option PrimTy)) (out : ∀ a, Obs (hoist a) fun v => H a v.2) :
    Obs (eagerArgsWith C hoist as false types) fun v => ∀ b ∈ v.2, ∃ a ∈ as, Output H a b := by
  unfold eagerArgsWith
  refine obs_bind (obs_forIn (I := fun s => ∀ b ∈ s.2, ∃ a ∈ as, Output H a b) _ _ nofun
    fun x hx s hs => ?_) fun s hs => obs_pure hs
  have mem : x.1 ∈ as := (List.mem_zipIdx hx).2.2 ▸ List.getElem_mem _
  dsimp only
  refine obs_bind (out x.1) fun v hv => ?_
  simp only [Bool.false_and, Bool.false_eq_true, if_false, pure_bind]
  refine obs_any fun _ => obs_bind (forceArg_output hv _) fun v' hv' => obs_pure ?_
  rintro s' (eq | eq) <;> cases eq
  intro b hb
  rcases List.mem_append.mp hb with hb | hb
  · exact hs b hb
  · cases List.mem_singleton.mp hb; exact ⟨_, mem, hv'⟩

/-- **Every request of `revertErr` drops**, at the leading component of any two charges and in any
order `p` that drops where it does. `within` is a named input. -/
theorem revertErr_bounds {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))] {p : Call → ElabScope → α}
    {c h : ElabScope → String → Nat} {S : ElabScope → Scheme}
    (shape : S = fun sc => scheme (c sc) (h sc) .leading)
    (first : ∀ {i j sc sc'}, valueWith calls S i sc' < valueWith calls S j sc →
      WellFoundedRelation.rel (p i sc') (p j sc))
    (cov : Covers calls) (m : ∀ sc, Meets C H S sc)
    (byte : ∀ sc, c sc "uint8" = 0) (within : WithinV2 C H p) : RevertErrorBounds C H p := by
  subst shape
  have below {f as bs sc s} {Γ : ECtx} (prep : StmtDecreases.ErrorArgs C sc Γ f as bs)
      (bound : EncoderCodings.stmtCount (c sc) s ≤ exprPotentials (OutputCodings.callWeights (c sc)) as)
      (shape : Encoded (fun _ => True) s) : WellFoundedRelation.rel
        (weightedRank C p (.stmt s) sc) (weightedRank C p (.stmt (.revertErr f as)) sc) := by
    refine Prod.Lex.right _ (first (Nat.lt_of_le_of_lt ?_ (prepared_lt cov (m sc) prep).2))
    refine Nat.le_trans ?_ (Nat.le_trans (LeadingCount.peak_le_stmtCount (c sc) s) bound)
    simp only [valueWith, weightWith, encoded_plain cov shape, most, scheme, Nat.max_zero,
      Nat.zero_mul, Nat.add_zero]
    exact Nat.le_refl _
  refine ⟨fun f as bs sc Γ prep a ha i hr => first (argument_lt cov (m sc) prep ha hr), ?_, ?_⟩
  · intro f as bs sc Γ prep sig vals marks st memo ready site s sc' st' memo' reached
    obtain ⟨_, _, _, _, _, _, _, _, _, run, _⟩ := ready.prefixRun
    have low : ∀ b ∈ vals, count (c sc) b ≤ exprPotentials (OutputCodings.callWeights (c sc)) as := by
      intro b hb
      obtain ⟨a, ha, hb⟩ := eager_output _ bs _
        (fun a sc st m v st' m' run => within a sc v ⟨st, m, st', m', run⟩) _ _ _ _ _ _ run b hb
      refine Nat.le_trans ?_ (Nat.le_trans (argument_le _ ha) (prepared_lt cov (m sc) prep).1)
      rcases hb with ⟨x, rfl⟩ | hb
      · exact Nat.zero_le _
      · exact (m sc).output a b hb
    have measured := (EncoderCodings.standard_hold (byte sc) false vals marks _ low
      (fun e eq => by cases eq; exact Nat.zero_le _) _ sc st memo).1 _ _ _ _ _ reached
    have shape := (EncoderStatements.standard_covered (V := fun _ => True)
      false vals marks _ (fun _ _ => trivial) (fun _ _ => trivial) _ sc st memo).1 _ _ _ _ _ reached
    cases measured.1
    exact below prep measured.2 shape.2
  · intro f as bs sc Γ prep sig vals marks st memo ready Q bytes st' memo' run _ tag s sc' _ _ reached
    obtain ⟨x, eq⟩ := encode_result_name C _ true false vals marks _ sc st st' memo memo' _ run
    cases eq
    have measured := (EncoderCodings.bytes_hold (u := c sc) (n := 0) (a := .name x) (Nat.le_refl 0)
      _ sc st' memo').1 _ _ _ _ _ reached
    have shape := (EncoderStatements.bytes_shape (V := fun _ => True) trivial
      _ sc st' memo').1 _ _ _ _ _ reached
    cases measured.1
    exact below prep (Nat.le_trans measured.2 (Nat.zero_le _)) shape.2
end Revert

/-! ## At the raised form -/
variable {K : String → Prop} {r : Nat} {u : ElabScope → String → Nat} {p : Part}
/-- **The raised form meets the premises**, for a positive reserve, `#callValue` in `K`, no name in
`Written` in `K` or charged by `u`, and a `u` that does not read `top`. That the output relation
raises no charge stays a hypothesis (`keep`). -/
theorem raised_meets (pos : 0 < r) (mem : K callValueName) (out : ∀ f, TryPushCodings.Written f → ¬ K f)
    (free : ∀ f, TryPushCodings.Written f → u sc f = 0) (top : u {sc with top := false} = u sc)
    (keep : ∀ a b, H a b → exprPotential (raised K r u p sc).w b ≤ exprPotential (raised K r u p sc).w a) :
    Meets C H (raised K r u p) sc := by
  have none (f) (h : TryPushCodings.Written f) : charge K r (u sc) f = 0 := (if_neg (out f h)).trans (free f h)
  have head f : 0 < (raised K r u p sc).head f := by simp only [raised, scheme_call]; omega
  have nested : 0 < (raised K r u p sc).w.call callValueName := by
    simp only [raised, scheme_call, charge, if_pos mem]; omega
  have reader : raised K r u p {sc with top := false} = raised K r u p sc := by simp only [raised, top]
  cases p with
  | leading =>
    have h := TryPushCodings.count_conditions none
    refine ⟨rfl, head, fun f => (raised_enter f).1, nested, reader,
      fun a b => TryPushCodings.orderNamed_le h _ a b, fun Γ unc a b => ?_,
      ⟨fun _ _ => Nat.zero_le _, fun m n e _ => h.node_le rfl ?_⟩, keep, fun a i hr => ?_⟩
    · exact (·.elim (TryPushCodings.fnPure_le h a b)
        (·.elim (TryPushCodings.bytesPure_le h a b) (TryPushCodings.narrowPure_le h a b)))
    · suffices ∀ a ∈ [RawExpr.call (tyName .uint (8 * n)) [e], .num (8 * (n - m))],
          count (charge K r (u sc)) a ≤ count (charge K r (u sc)) e from this
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨h.written_le (.type _ _) (by simp), h.node_le rfl nofun⟩
    · refine Nat.le_trans ?_ (TryPushCodings.requests_le h keep hr)
      rcases requests_cases hr with ⟨e, rfl⟩ | ⟨s, e, rfl, _⟩
      · exact Nat.le_refl _
      · exact Nat.le_of_eq ((congrArg _ (Nat.zero_mul _)).trans (Nat.add_zero _))
  | payment =>
    have h : PassPaymentCharges.FreeWrites (charge K r (u sc)) := ⟨fun f hf _ => none f hf⟩
    have L := PassPaymentCharges.constructors (u := charge K r (u sc))
    have B := PassPaymentCharges.byteCasts h
    refine ⟨rfl, head, fun f => (raised_enter f).1, nested, reader,
      LoopPreparationPeak.orderNamed_keep L PassPaymentCharges.orderTerms _, fun Γ unc a b => ?_, B,
      keep, fun a i hr => Nat.le_trans ?_ (StatementLexLift.stays_nat_iff.mp
        (LoopPaymentCharges.requests_stays (sc := sc) (sc' := sc) (none _ (.fixed (by decide))) keep hr))⟩
    · exact (·.elim (LoopPreparationPeak.fnPure_keep L B (PassPaymentCharges.functionTerms h) a b)
        (·.elim (LoopPreparationPeak.bytesPure_keep L B (PassPaymentCharges.byteTerms h) a b)
          (PassPaymentCharges.narrowPure_keep h unc a b)))
    · rcases requests_cases hr with ⟨e, rfl⟩ | ⟨s, e, rfl, _⟩
      · exact Nat.le_refl _
      · exact Nat.le_of_eq (congrArg _ (Nat.one_mul _))
/-- **The payment meets the premises** at `Callable`: each request of `requireErr`
(`requireErr_bounds` with the order of `Nat`) and each argument request of `revertErr`
(`argument_lt`) drops in it too, where the output relation raises no payment (`keep`). -/
theorem callable_payment (keep : LoopPaymentCharges.OutputsKeep
      (charge Callable 3 (SlicePayment.sliced LoopPayment.hoistWeights.call)) H) :
    Meets C H (raised Callable 3 (fun _ => SlicePayment.sliced LoopPayment.hoistWeights.call) .payment) sc :=
  raised_meets (by decide) (.inl rfl) callable_written (fun f h => by
    by_cases eq : f = bytesLitName
    · subst eq; decide
    · exact PassPaymentCharges.sliced_free.free f h eq) rfl keep
/-- The rank whose first component is the raised leading part with the list `calls`. -/
noncomputable abbrev raisedRank (calls : RawStmt → List RawExpr) (K : String → Prop) (r : Nat)
    (u : ElabScope → String → Nat) (P q : Call → ElabScope → Nat) : Call → ElabScope → (Nat × Nat) × Nat :=
  pair (pair (valueWith calls (raised K r u .leading)) P) q
/-- **The fields `requireErr` and `revertErr` of `StatementCasesV2.StatementFamilies`** at the raised
rank with the added charge, whatever the payment `P` and the last component `q` are. What the output
relation must keep is proved here, for the knot at this rank. -/
theorem fields {P q : Call → ElabScope → Nat} (cov : Covers calls) (pos : 0 < r)
    (mem : K callValueName) (out : ∀ f, TryPushCodings.Written f → ¬ K f)
    (free : ∀ sc f, TryPushCodings.Written f → u sc f = 0) (top : ∀ sc, u {sc with top := false} = u sc) :
    let p := raisedRank calls K r u P q
    (∀ c f as, StatementCasesV2.Always C p (.requireErr c f as)) ∧
      ∀ f as, StatementCasesV2.Always C p (.revertErr f as) := by
  have zero sc f (h : TryPushCodings.Written f) : charge K r (u sc) f = 0 := (if_neg (out f h)).trans (free sc f h)
  obtain ⟨H, within, keep⟩ : ∃ H, WithinV2 C H (raisedRank calls K r u P q) ∧ ∀ sc a b, H a b →
      count (charge K r (u sc)) b ≤ count (charge K r (u sc)) a :=
    ⟨_, SliceCodings.outputsWithin_count _ C fun sc f h => zero sc f <| h.elim (.primitive <| .inr <| .inl ·)
      (·.elim (fun e => .fixed (e ▸ by decide)) (.primitive <| .inl ·)), fun sc _ _ h => h.1 sc⟩
  have meets sc : Meets C H (raised K r u .leading) sc := raised_meets pos mem out (free sc) (top sc) (keep sc)
  have first {i j sc sc'} (h : valueWith calls (raised K r u .leading) i sc' <
      valueWith calls (raised K r u .leading) j sc) : WellFoundedRelation.rel
        (raisedRank calls K r u P q i sc') (raisedRank calls K r u P q j sc) :=
    Prod.Lex.left _ _ (Prod.Lex.left _ _ h)
  exact ⟨StatementRequireErrorGeneralOrder.requireErr within fun c f as sc st =>
      requireErr_bounds first cov (meets sc) c f as st,
    StatementRevertErrorGeneralOrder.revertErr (revertErr_bounds rfl first cov meets
      (fun sc => zero sc _ (.fixed (by decide))) within) within⟩
/-- **The working instance**: the reserve of one at `Callable`, with `LeadingCount.lead`, and the landed list
with the added charge and any further list `extra` that `covers_append` allows. -/
theorem callable_fields {P q : Call → ElabScope → Nat} {extra : RawStmt → List RawExpr}
    (plain : ∀ s, Plain s → extra s = []) (error : ∀ f as, extra (.revertErr f as) = []) :
    let p := raisedRank (fun s => roots s ++ extra s ++ errorRoots s) Callable 1 LeadingCount.lead P q
    (∀ c f as, StatementCasesV2.Always C p (.requireErr c f as)) ∧
      ∀ f as, StatementCasesV2.Always C p (.revertErr f as) :=
  fields (covers_append plain error) Nat.one_pos (.inl rfl) callable_written
    (fun _ _ h => LeadingCount.lead_other (PassCodings.coding_unwritten h)) fun _ => rfl

/-! ## Where the landed components rise -/
omit [FreshNames] in
private theorem landed_free : value (raised K r u p) (.stmt (.requireErr (.bool true) f [])) sc = 0 := by
  cases p <;> simp [value, Scheme.weight, RawStmt.flatMapDeep_eq, RawStmt.blocks, roots, peak, most,
    RawStmt.exprs, stmtCount, raised, scheme, exprPotential, OutputCodings.callWeights,
    SlicePayment.withCalls, LoopPayment.hoistWeights]
open StatementRequireErrorGeneralOrder in
/-- **The request rises at the landed component**, in either part: `require(true, f());` for `f` in
`K` that is no error and that the byte pass keeps meets the premises of the field `hoist`; the call
costs the reserve and the statement nothing. So `Bounds` fails at the landed leading component,
whatever the output relation, the payment and the last component are. -/
theorem landed_rises (pos : 0 < r) (mem : K f) (st : ECtx × Nat)
    (kept : bytesPure C st.1 (.call f []) = .ok (.call f [])) (noError : lookupBy f C.errors = none) :
    let s := RawStmt.requireReason (.bool true) (.call f [])
    (Lowered C sc st (.bool true) f [] s ∧ Prepared C sc st.1 s s) ∧
    (∀ p, value (raised K r u p) (.stmt (.requireErr (.bool true) f [])) sc = 0 ∧
      r ≤ value (raised K r u p) (.hoist (.call f [])) sc) ∧
    ∀ P q, ¬ Bounds C H (pair (pair (value (raised K r u .leading)) P) q) (.bool true) f [] sc st := by
  intro s
  have order : (RawExpr.bool true).orderNamed sc.funs = .ok (.bool true) := by
    obtain ⟨n, fuel⟩ : ∃ n, RawExpr.mapMSlack + (RawExpr.bool true).fuel = n + 1 :=
      ⟨_, (Nat.sub_add_cancel (m := 1) (by unfold RawExpr.mapMSlack; omega)).symm⟩
    unfold RawExpr.orderNamed RawExpr.mapM
    rw [fuel, RawExpr.mapMFuel_succ]; rfl
  have route : Lowered C sc st (.bool true) f [] s ∧ Prepared C sc st.1 s s := by
    refine ⟨⟨.bool true, [], [], {}, {}, ?_, ?_, .inl ⟨noError, rfl⟩⟩, ⟨s, s, ?_, ?_, ?_⟩⟩
    · simp only [RawStmt.mapExprsM, order]; rfl
    · simp only [entryErrorArgs, noError]; rfl
    · simp only [s, RawStmt.mapExprsM, fnPure_call_nil, (fnPure_other C st.1).2.2.1]; rfl
    · simp only [s, bytesStmt, RawStmt.mapExprsM, kept, (bytesPure_other C st.1).2.2.1]; rfl
    · simp only [s, RawStmt.mapExprsM, narrowPure_call, (narrowPure_other C sc.unchecked st.1).2.2.1]; rfl
  have rises p : r ≤ value (raised K r u p) (.hoist (.call f [])) sc := by
    simp only [value, exprPotential, raised, scheme_call, charge, if_pos mem]; omega
  refine ⟨route, fun p => ⟨landed_free, rises p⟩, fun P q b => ?_⟩
  have low := NestedOrdinaryOutside.stays_pair_iff.mp
    (StatementLexLift.rel_iff.mp (b.hoist route.1 route.2 (.tail _ (.head _)) (.call _ []))).stays
  have := rises .leading
  rw [landed_free] at low
  unfold NestedOrdinaryOutside.NestedLow at low
  omega
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementError.callable_fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms callable_fields
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementError.landed_rises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms landed_rises
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementError.callable_payment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms callable_payment
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementError.landed_call_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms landed_call_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementError.nestedWith_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms nestedWith_le
end Solidity.ElabKnotLaws.RankClosed.RaisedStatementError

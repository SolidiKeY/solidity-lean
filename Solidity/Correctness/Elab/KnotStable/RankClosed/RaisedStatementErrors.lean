import Solidity.Correctness.Elab.KnotStable.HoistBuiltinDecreases.EncoderStatements
import Solidity.Correctness.Elab.KnotStable.RankClosed.DispatchReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.LoopPaymentV2
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementRequireErrorGeneralOrder
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementRevertErrorGeneralOrder

/-!
# Custom-error statements at the raised rank

`requireErr_field` and `revertErr_field` give two fields of `StatementCasesV2.StatementFamilies` for a leading and a payment
component that meet `Component`, before a last one that drops at ties (`Last`), given `WithinV2`. `leading_part` and `payment_part`
give `Component` for `DispatchReserve.raised`: the output relation keeps the charges, no name of
`TryPushCodings.Written` is in `K` or charged by `u`, and `u` ignores `top`. Not used: another bound on `u`, a reserve at
`#callValue`, the entry inequality of a call result. Proofs use `roots` in `value_reads` and `call_unpaid` only.

Two more hypotheses stay:

* `CallPaid`, for `require(c, f(as))` where `f` is no custom error: the call costs at most the statement. For a declared error it
  is void, so `requireErr_bounds` has no gap there. By `call_unpaid` it fails at the raised form for `f` in `K`, so
  `requireErr_field`, which asks it of every name, does not apply to `Callable` unless an error is called `#callValue`.
  The string-reason test does not exclude the case: it accepts the call in the first guard below.
* `encoder`, for `revert e(as)`: a request that costs more than the statement in a part, by at most the charge of its source loops
  (`revertErr_stays`), still ranks below it. `loop_fails` refutes it where the statement costs nothing in both parts and the payment
  counts the loops. The second guard runs production into such a request: evidence, no proof, as the ABI layout functions are partial.
-/
namespace Solidity.ElabKnotLaws.RankClosed.RaisedStatementErrors
open Semantics ElabV2 ElabV3 ElabAgree ElabAgree.HoistBuiltinDecreases.EncoderStatements
open ElabAgree.StmtDecreases hiding Prepared
open ElabAgree.HoistCallTailDecreases (Requests)
open ElabAgree.HoistBuiltinDecreases (OutputsWithin Encoded Word)
open ElabAgree.HoistEncodeConditional (EncodingM)
open ElabControlProof (Obs obs_pure obs_bind)
open LoopCodings (most peak peaks most_le peak_le)
open DispatchReserve (Scheme scheme value roots weight_le raised charge Callable callable_written)
open LoopPayment (hoistWeights)
open SlicePayment (sliced)
open OutputCodings (count callWeights)
open TryPushCodings (Written asked)
open StatementLexLift (pair rel_iff)
open StatementRequireErrorGeneralOrder (Lowered Prepared)
open StatementRevertErrorGeneralOrder (EncodingReady)

/-- The source loops of a request: those of a statement. -/
def loops : Call → Nat
  | .stmt s => ElabLoopMeasure.stmtCount s
  | _ => 0

/-- Every expression of the list costs at most `n`. -/
abbrev Low (T : Scheme) (n : Nat) (es : List RawExpr) : Prop := ∀ e ∈ es, exprPotential T.w e ≤ n

/-- Statements that make no call and write none, as `roots` or a reserve may charge them. -/
def Headless (s : RawStmt) : Prop := (s matches .call .. | .tryCall .. | .send .. | .requireErr ..) = false

/-- A statement without a head whose expressions, those of nested statements too, cost at most `n`. -/
inductive Fits (T : Scheme) (n : Nat) : RawStmt → Prop
  | mk {s : RawStmt} (own : Headless s) (low : Low T n s.exprs)
      (deep : ∀ b ∈ s.blocks, ∀ t ∈ b, Fits T n t) : Fits T n s

/-- **What is used of `value`**: a hoist costs its expression, a statement at least each of its own, and one without a head at most its
expressions and its source loops. Of `roots` this needs only that it is empty at `Headless`. -/
structure Reads (V : Call → ElabScope → Nat) (S : ElabScope → Scheme) : Prop where
  hoist : ∀ e sc, V (.hoist e) sc = exprPotential (S sc).w e
  exprs : ∀ s sc, Low (S sc) (V (.stmt s) sc) s.exprs
  fits : ∀ {s sc n}, Fits (S sc) n s → V (.stmt s) sc ≤ n + (S sc).unit * loops (.stmt s)

/-- The landed value is read this way, at every scheme. -/
theorem value_reads (S : ElabScope → Scheme) : Reads (value S) S where
  hoist _ _ := rfl
  exprs s sc e he := Nat.le_trans ((weight_le.mp (Nat.le_refl ((S sc).weight s))).1 e he) (Nat.le_add_right _ _)
  fits fits := Nat.add_le_add_right (by
    induction fits with
    | @mk s own low _ ih => exact weight_le.mpr ⟨low, by
        rw [show roots s = [] by cases s <;> first | rfl | cases own]; exact Nat.zero_le _, ih⟩) _

variable {V : Call → ElabScope → Nat} {S : ElabScope → Scheme} {R : RawExpr → RawExpr → Prop} {C : Contract} {T : Scheme} {n : Nat}

/-- A pass that raises no expression. -/
abbrev Keeps (T : Scheme) (F : RawExpr → Except String RawExpr) : Prop := ∀ e o, F e = .ok o → exprPotential T.w o ≤ exprPotential T.w e

/-- **The premises on a scheme**: no preparation pass raises an expression, the operators and the cast that the encoder writes are free,
an output costs at most its source, and a request costs at most its expression. `leading_part` and `payment_part` give them at the raised
form. -/
structure Charges [FreshNames] (C : Contract) (R : RawExpr → RawExpr → Prop) (T : Scheme) : Prop where
  order : ∀ funs, Keeps T (RawExpr.orderNamed funs)
  convert : ∀ Γ m o, Keeps T (toBytesAt? C Γ m o)
  fn : ∀ Γ, Keeps T (fnPure C Γ)
  bytes : ∀ Γ, Keeps T (bytesPure C Γ)
  narrow : ∀ unc Γ, Keeps T (narrowPure C unc Γ)
  light : DispatchReserve.Light T
  free : T.w.unary = 0 ∧ T.w.ternary = 0 ∧ T.w.call "uint8" = 0
  output : ∀ a v, R a v → exprPotential T.w v ≤ exprPotential T.w a
  request : ∀ e i, Requests C R e i → (i matches .callRet ..) ∨ asked (exprPotential T.w) i + T.unit * loops i ≤ exprPotential T.w e

variable [FreshNames]
theorem Charges.name (c : Charges C R T) (x : String) : exprPotential T.w (.name x) ≤ n := by
  simp only [exprPotential, c.light.atom, Nat.zero_le]

omit [FreshNames] in
private theorem Fits.peak {s : RawStmt} (own : Headless s) (deep : ∀ b ∈ s.blocks, ∀ t ∈ b, Fits T (peak (exprPotential T.w) t) t) :
    Fits T (LoopCodings.peak (exprPotential T.w) s) s :=
  .mk own (peak_le.mp (Nat.le_refl _)).1 fun b hb t ht => by
    have low := TryPushCodings.peak_child (g := exprPotential T.w) hb ht
    have fits := deep b hb t ht
    generalize LoopCodings.peak _ t = m at low fits
    clear ht
    induction fits with
    | mk own mine _ ih => exact .mk own (fun e he => Nat.le_trans (mine e he) low) ih

local macro "fits" : tactic => `(tactic| repeat' first
  | refine Fits.peak rfl ?_
  | (with_reducible refine And.intro ?_ ?_)
  | simp only [RawStmt.blocks, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true])

/-- **A request costs at most the expression that makes it.** The hoister requests hoists and statements without a head. -/
theorem Reads.request (h : Reads V S) {sc : ElabScope} (c : Charges C R (S sc)) {e : RawExpr}
    {i : Call} (q : Requests C R e i) : V i sc ≤ exprPotential (S sc).w e := by
  have low := c.request e i q
  have shape : (∃ r, i = .hoist r) ∨ ∃ s, i = .stmt s ∧ Fits (S sc) (peak (exprPotential (S sc).w) s) s := by
    clear low c h
    induction q with
    | call | named => exact .inl ⟨_, rfl⟩
    | operand _ _ ih => exact ih
    | generated g =>
      refine .inr ⟨_, rfl, ?_⟩
      cases g <;> rename_i hs
      case assign | opAssign => fits
      all_goals
        simp only [HoistCallTailDecreases.powerBlock, List.mem_cons, List.not_mem_nil, or_false] at hs
        first | (rcases hs with rfl | rfl | rfl <;> fits) | (rcases hs with rfl | rfl <;> fits)
  rcases shape with ⟨r, rfl⟩ | ⟨s, rfl, fits⟩
  · exact h.hoist r sc ▸ low.resolve_left nofun
  · exact Nat.le_trans (h.fits fits) (low.resolve_left nofun)

omit [FreshNames] in
private theorem mapped {F : RawExpr → Except String RawExpr} (keep : Keeps T F) {s s' : RawStmt}
    (run : s.mapExprsM F = .ok s') (low : Low T n s.exprs) : Low T n s'.exprs :=
  most_le.mp (Nat.le_trans (PassCodings.mapExprsM_kept keep run).2 (most_le.mpr low))

private theorem prepared (c : Charges C R T) {sc : ElabScope} {Γ : ECtx} {s s' : RawStmt}
    (prep : Prepared C sc Γ s s') (low : Low T n s.exprs) : s'.blocks = s.blocks ∧ Low T n s'.exprs := by
  obtain ⟨s₁, s₂, fns, bytes, narrow⟩ := prep
  refine ⟨(RawStmt.mapExprsM_blocks _ _ _ narrow).trans <| (RawStmt.bytesStmt_blocks C Γ _ _ bytes).trans
    (RawStmt.mapExprsM_blocks _ _ _ fns), mapped (c.narrow _ _) narrow ?_⟩
  unfold bytesStmt at bytes
  obtain ⟨mid, step, finish⟩ := bind_ok bytes
  have low := mapped (c.bytes Γ) step (mapped (c.fn Γ) fns low)
  split at finish
  case h_5 => cases finish; exact low
  all_goals
    obtain ⟨v, conv, ⟨⟩⟩ := bind_ok finish
    have := c.convert _ _ _ _ _ conv
    simp only [Low, RawStmt.exprs, Option.toList_some, List.forall_mem_cons] at low ⊢; grind

private theorem widened (c : Charges C R T) {Γ : ECtx} {e : String} {as bs : List RawExpr}
    (run : Widened C Γ e as bs) (low : Low T n as) : Low T n bs := by
  unfold Widened at run; split at run
  · exact run ▸ low
  · rename_i d _
    have low : ∀ z ∈ d.params.zip as, exprPotential T.w z.2 ≤ n := fun z hz => low _ (List.of_mem_zip hz).2
    generalize d.params.zip as = zs at run low
    induction zs generalizing bs with
    | nil => cases run; nofun
    | cons z zs ih =>
      rw [List.mapM_cons] at run
      obtain ⟨b, head, run⟩ := bind_ok run
      obtain ⟨bs, tail, ⟨⟩⟩ := bind_ok run
      exact List.forall_mem_cons.mpr ⟨Nat.le_trans (c.convert _ _ _ _ _ head) (low _ (.head _)), ih tail fun z hz => low z (.tail _ hz)⟩

/-- `s` is what lowering and preparation make of `require(c, e(args))`. -/
def Passed (C : Contract) (c : RawExpr) (e : String) (args : List RawExpr) (sc : ElabScope)
    (st : ECtx × Nat) (s : RawStmt) : Prop := ∃ s₀, Lowered C sc st c e args s₀ ∧ Prepared C sc st.1 s₀ s

/-- **The requests of `StatementRequireErrorGeneralOrder.Bounds`**, with its premises. -/
inductive RequireSite (C : Contract) (R : RawExpr → RawExpr → Prop) (c : RawExpr) (e : String)
    (args : List RawExpr) (sc : ElabScope) (st : ECtx × Nat) : Call → ElabScope → Prop
  | hoist {s a i} : Passed C c e args sc st s → a ∈ s.exprs → Requests C R a i → RequireSite C R c e args sc st i sc
  | branch {c' yes no t} : Passed C c e args sc st (.ite c' yes no) → t ∈ yes ∨ t ∈ no → RequireSite C R c e args sc st (.stmt t) {sc with top := false}
  | literal {c' m} : Passed C c e args sc st (.requireReason c' m) → m.bytesLit?.isSome = true →
      RequireSite C R c e args sc st (.stmt (.revertReason m)) {sc with top := false}
  | holder {c' m v} (x : String) : Passed C c e args sc st (.requireReason c' m) → m.bytesLit? = none → R m v →
      RequireSite C R c e args sc st (.stmt (StmtDecreases.holder "string" x v)) sc
  | read {c' m} (x : String) : Passed C c e args sc st (.requireReason c' m) → m.bytesLit? = none →
      RequireSite C R c e args sc st (.stmt (.revertReason (.name x))) {sc with top := false}

section Require
variable {c : RawExpr} {e : String} {args : List RawExpr} {sc : ElabScope} {st : ECtx × Nat}
local notation "cost" => V (Call.stmt (RawStmt.requireErr c e args)) sc

/-- **The hypothesis on a name that is no custom error**: its call with the arguments of the statement costs at most the statement.
Nothing is asked of a declared error. -/
def CallPaid (C : Contract) (V : Call → ElabScope → Nat) (c : RawExpr) (e : String) (args : List RawExpr) (sc : ElabScope) : Prop :=
  lookupBy e C.errors = none → V (.hoist (.call e args)) sc ≤ V (.stmt (.requireErr c e args)) sc

/-- The condition and the arguments after ordering and widening cost at most the statement, whether the error is declared or not. -/
theorem lowered_parts (h : Reads V S) (T : Charges C R (S sc)) {s : RawStmt} (route : Lowered C sc st c e args s) : ∃ c' widened, Low (S sc) cost (c' :: widened) ∧
    ((lookupBy e C.errors = none ∧ s = .requireReason c' (.call e widened) ∧
        exprPotential (S sc).w (.call e widened) ≤ exprPotential (S sc).w (.call e args)) ∨
      (∃ d, lookupBy e C.errors = some d) ∧ (s = .require c' ∨ s = RawStmt.requireWith c' widened ∨
        ∃ yes, (yes = [] ∨ yes = [.eval widened]) ∧ s = .ite c' yes [.revertErr e widened])) := by
  obtain ⟨c', ordered, bs, before, after, order, wide, shape⟩ := route
  have low := mapped (T.order _) order (h.exprs _ sc)
  have wide := (widen_ok wide).1
  refine ⟨c', bs, List.forall_mem_cons.mpr ⟨low _ (.head _), widened T wide fun a ha => low a (.tail _ ha)⟩, ?_⟩
  rcases shape with ⟨none, rfl⟩ | ⟨d, total, memo, found, _, rfl⟩
  · simp only [Widened, none] at wide
    obtain ⟨_, _, order⟩ := bind_ok order
    obtain ⟨os, each, ⟨⟩⟩ := bind_ok order
    exact .inl ⟨none, rfl, wide ▸ Nat.add_le_add_left (ElabV3.mapM_potentials _ _ (T.order _) _ _ each) _⟩
  · refine .inr ⟨⟨d, found⟩, ?_⟩
    split
    · exact .inr (.inr ⟨_, by cases total <;> simp, rfl⟩)
    · cases total <;> simp

/-- **The condition does not rise** where the name is no custom error, with no hypothesis on the call. At a declared error
`requireErr_stays` holds for every request, without a hypothesis. -/
theorem condition (h : Reads V S) (T : Charges C R (S sc)) {c' m : RawExpr}
    (none : lookupBy e C.errors = none) (pass : Passed C c e args sc st (.requireReason c' m)) {i : Call}
    (q : Requests C R c' i) : V i sc ≤ cost := by
  obtain ⟨_, route, _, _, fns, bytes, narrow⟩ := pass
  obtain ⟨c₀, bs, low, shape⟩ := lowered_parts h T route
  obtain ⟨_, rfl, _⟩ := shape.resolve_right fun ⟨⟨_, found⟩, _⟩ => by cases none.symm.trans found
  obtain ⟨c₁, step₁, fns⟩ := bind_ok fns; obtain ⟨m₁, _, ⟨⟩⟩ := bind_ok fns
  obtain ⟨mid, step, ⟨⟩⟩ := bind_ok bytes
  obtain ⟨c₂, step₂, step⟩ := bind_ok step; obtain ⟨m₂, _, ⟨⟩⟩ := bind_ok step
  obtain ⟨c₃, step₃, narrow⟩ := bind_ok narrow; obtain ⟨m₃, _, ⟨⟩⟩ := bind_ok narrow
  have := T.fn _ _ _ step₁; have := T.bytes _ _ _ step₂; have := T.narrow _ _ _ _ step₃
  have := low _ (.head _); have := h.request T q; omega

private theorem lowered_low (h : Reads V S) (T : Charges C R (S sc)) (paid : CallPaid C V c e args sc)
    {s : RawStmt} (pass : Passed C c e args sc st s) :
    Low (S sc) cost s.exprs ∧ ∀ b ∈ s.blocks, ∀ t ∈ b, Fits (S sc) cost t ∧ loops (.stmt t) = 0 := by
  obtain ⟨s₀, route, prep⟩ := pass
  obtain ⟨c', bs, low, shape⟩ := lowered_parts h T route
  have ⟨cond, rest⟩ := List.forall_mem_cons.mp low
  suffices own : Low (S sc) cost s₀.exprs ∧ ∀ b ∈ s₀.blocks, ∀ t ∈ b, t = .eval bs ∨ t = .revertErr e bs ∨ t = .revert by
    obtain ⟨blocks, low⟩ := prepared T prep own.1
    refine ⟨low, fun b hb t ht => ?_⟩
    rcases own.2 b (blocks ▸ hb) t ht with rfl | rfl | rfl <;> exact ⟨.mk rfl (by first | exact rest | nofun) nofun, rfl⟩
  have cond : Low (S sc) cost [c'] := List.forall_mem_singleton.mpr cond
  rcases shape with ⟨none, rfl, le⟩ | ⟨_, rfl | rfl | ⟨yes, shape, rfl⟩⟩
  · exact ⟨List.forall_mem_cons.mpr ⟨cond _ (.head _), List.forall_mem_singleton.mpr
      (Nat.le_trans le (h.hoist (.call e args) sc ▸ paid none))⟩, nofun⟩
  · exact ⟨cond, nofun⟩
  · unfold RawStmt.requireWith; split <;> exact ⟨cond, by simp [RawStmt.blocks]⟩
  · exact ⟨cond, by rcases shape with rfl | rfl <;> simp [RawStmt.blocks]⟩

/-- **No request of `require(c, e(args))` costs more than the statement**, given `CallPaid`. -/
theorem requireErr_stays (h : Reads V S) (T : Charges C R (S sc))
    (same : S {sc with top := false} = S sc) (paid : CallPaid C V c e args sc) {i sc'} (site : RequireSite C R c e args sc st i sc') : V i sc' ≤ cost := by
  cases site with
  | hoist pass ha q => exact Nat.le_trans (h.request T q) ((lowered_low h T paid pass).1 _ ha)
  | branch pass hc =>
    have low := (lowered_low h T paid pass).2
    obtain ⟨fits, no⟩ := hc.elim (low _ (.head _) _) (low _ (.tail _ (.head _)) _)
    exact Nat.le_trans (h.fits (same ▸ fits)) (by rw [no]; exact Nat.le_refl _)
  | literal pass => exact h.fits (.mk rfl (same ▸ fun a ha =>
      (lowered_low h T paid pass).1 a (List.mem_cons_of_mem _ ha)) nofun)
  | holder x pass _ out => exact h.fits (.mk rfl (List.forall_mem_singleton.mpr (Nat.le_trans
      (T.output _ _ out) ((lowered_low h T paid pass).1 _ (.tail _ (.head _))))) nofun)
  | read => exact h.fits (.mk rfl (same ▸ List.forall_mem_singleton.mpr (T.name _)) nofun)

end Require

/-- **The requests of `StatementRevertErrorGeneralOrder.RevertErrorBounds`**, with its premises: of a prepared argument, of the encoder,
and the capture of the encoded bytes. -/
inductive RevertSite (C : Contract) (R : RawExpr → RawExpr → Prop) (k : DecodeKnot C) (e : String)
    (args : List RawExpr) (sc : ElabScope) : Call → ElabScope → Prop
  | argument {prep Γ a i} : ErrorArgs C sc Γ e args prep → a ∈ prep → Requests C R a i → RevertSite C R k e args sc i sc
  | encode {prep Γ sig values marks st memo tag s sc' st' memo'} : ErrorArgs C sc Γ e args prep →
      EncodingReady C k e prep sc sig values marks st memo →
      (EncodingM.standard false values marks (some (.num (customSelector sig).toNat))).reaches
        (fun s => k (.stmt s)) sc st memo tag s sc' st' memo' → RevertSite C R k e args sc (.stmt s) sc'
  | memory {prep Γ sig values marks st memo Q bytes st₁ memo₁ tag s sc' st' memo'} :
      ErrorArgs C sc Γ e args prep → EncodingReady C k e prep sc sig values marks st memo →
      (callBodyRec C k).abiEncode true false values marks (some (.num (customSelector sig).toNat)) sc st
        memo = .ok (((Q, bytes), st₁), memo₁) → shapeCheck C st₁.1 dynBytesRows bytes = .ok () →
      (EncodingM.bytes .body bytes).reaches (fun s => k (.stmt s)) sc st₁ memo₁ tag s sc' st' memo' →
      RevertSite C R k e args sc (.stmt s) sc'

section Revert
variable {e : String} {args prep : List RawExpr} {sc : ElabScope} {Γ : ECtx}
local notation "cost" => V (Call.stmt (RawStmt.revertErr e args)) sc

/-- The prepared arguments cost at most the statement. -/
theorem revertErr_arguments (h : Reads V S) (T : Charges C R (S sc)) (run : ErrorArgs C sc Γ e args prep) : Low (S sc) cost prep := by
  obtain ⟨as, bs, s₂, s₃, order, wide, fns, bytes, narrow⟩ := run
  exact (prepared T (s := .revertErr e bs) (s' := .revertErr e prep) ⟨s₂, s₃, fns, bytes, narrow⟩ <|
    widened T wide <| mapped (T.order _) order (h.exprs _ sc)).2

variable {k : DecodeKnot C} {sig : String} {values : List RawExpr} {marks : List (Option AbiKind)} {st : ECtx × Nat} {memo : CallMemo}

/-- **The retained failure data**: the values that reach the encoder cost at most the statement. -/
theorem revertErr_values (h : Reads V S) (T : Charges C R (S sc)) (within : OutputsWithin R k)
    (run : ErrorArgs C sc Γ e args prep) (ready : EncodingReady C k e prep sc sig values marks st memo) : Low (S sc) cost values := by
  obtain ⟨_, _, _, _, _, _, _, _, _, eager, _⟩ := ready.prefixRun
  refine (?_ : Obs (eagerArgsWith C (callBodyRec C k).hoist prep false _) (Low (S sc) cost ·.2)) _ _ _ _ _ _ eager
  unfold eagerArgsWith
  refine obs_bind (HoistBuiltinDecreases.obs_forIn (I := (Low (S sc) cost ·.2)) _ _ nofun ?_) fun _ h => obs_pure h
  rintro ⟨a, i⟩ ha v hv
  refine obs_bind (P := (exprPotential (S sc).w ·.2 ≤ cost)) (fun sc' st m v st' m' run' => Nat.le_trans
    (T.output _ _ (within a sc' v ⟨st, m, st', m', run'⟩)) (revertErr_arguments h T run a (List.fst_mem_of_mem_zipIdx ha)))
    fun ⟨Q, b⟩ hout => ?_
  refine obs_bind (P := fun _ => True) (fun _ _ _ _ _ _ _ => trivial) fun _ _ => ?_
  simp only [Bool.false_and, Bool.false_eq_true, if_false]
  refine obs_bind (forceArg_potential_bound _ T.light.atom C b _) fun out' hout' => obs_pure ?_
  rintro _ (⟨⟨⟩⟩ | ⟨⟨⟩⟩)
  exact List.forall_mem_append.mpr ⟨hv, List.forall_mem_singleton.mpr (Nat.le_trans hout' hout)⟩

private theorem word_low (c : Charges C R T) {P : RawExpr → Prop} (low : ∀ a, P a → exprPotential T.w a ≤ n)
    {a : RawExpr} (w : Word P a) : exprPotential T.w a ≤ n := by
  have := c.light.atom; have := c.free
  induction w with
  | input h => exact low _ h
  | @arith op _ _ plain =>
    have := c.light.binary op (by rintro rfl; cases plain)
    simp only [exprPotential]; omega
  | _ => simp only [exprPotential]; omega

private theorem encoded_fits (c : Charges C R T) {P : RawExpr → Prop}
    (low : ∀ a, P a → exprPotential T.w a ≤ n) {s : RawStmt} (enc : Encoded P s) : Fits T n s := by
  have atom := c.light.atom; have free := c.free
  induction enc with
  | word _ _ k w =>
    have := word_low c low w
    refine .mk rfl (List.forall_mem_singleton.mpr ?_) nofun
    unfold AbiKind.word
    split <;> (try simp only [exprPotential, atom]) <;> omega
  | memory _ _ w => exact .mk rfl (List.forall_mem_singleton.mpr (word_low c low w)) nofun
  | assign w w' => exact .mk rfl (List.forall_mem_cons.mpr ⟨word_low c low w, List.forall_mem_singleton.mpr (word_low c low w')⟩) nofun
  | byte _ w w' =>
    have := word_low (n := n) c (P := fun _ => False) (fun _ h => h.elim) w'
    refine .mk rfl (List.forall_mem_cons.mpr ⟨word_low c low w, List.forall_mem_singleton.mpr ?_⟩) nofun
    simp only [exprPotential, exprPotentials, c.light.binary .shr nofun, atom]; omega
  | loop w _ ih =>
    refine .mk rfl ?_ (List.forall_mem_singleton.mpr ih)
    simpa [Low, RawStmt.exprs, RawLoopSpec.exprs] using word_low c low w

/-- **No request of `revert e(args)` costs more than the statement and the charge of its own source loops**, which the statement does not
pay. So none rises where `unit` is zero, as in the leading part, or where it holds no loop. -/
theorem revertErr_stays (h : Reads V S) (T : Charges C R (S sc)) (within : OutputsWithin R k)
    {i : Call} {sc' : ElabScope} (site : RevertSite C R k e args sc i sc') : sc' = sc ∧ V i sc ≤ cost + (S sc).unit * loops i := by
  cases site with
  | argument run ha q => exact ⟨rfl, Nat.le_trans (Nat.le_trans (h.request T q)
      (revertErr_arguments h T run _ ha)) (Nat.le_add_right _ _)⟩
  | encode run ready reached =>
    obtain ⟨same, enc⟩ := (standard_covered (V := (exprPotential (S sc).w · ≤ cost)) false _ _ _
      (revertErr_values h T within run ready) (fun _ eq => by
        cases eq; simp only [exprPotential, T.light.atom, Nat.zero_le]) _ sc _ _).1 _ _ _ _ _ reached
    exact ⟨same, h.fits (encoded_fits T (fun _ low => low) enc)⟩
  | memory run ready encoded shape reached =>
    obtain ⟨x, rfl⟩ := ElabControlProof.encode_result_name C _ true false _ _ _ sc _ _ _ _ _ encoded
    obtain ⟨same, enc⟩ := (bytes_shape (V := (· = .name x)) rfl _ sc _ _).1 _ _ _ _ _ reached
    exact ⟨same, h.fits (encoded_fits T (fun _ eq => eq ▸ T.name _) enc)⟩

end Revert

/-- **What the two fields ask of a component**: a reading and the premises, at every scope. -/
def Component (C : Contract) (R : RawExpr → RawExpr → Prop) (V : Call → ElabScope → Nat) : Prop :=
  ∃ S, Reads V S ∧ ∀ sc, Charges C R (S sc) ∧ S {sc with top := false} = S sc

section Fields
variable {l p q : Call → ElabScope → Nat} {i j : Call} {sc sc' : ElabScope}
local infix:50 " ≺ " => WellFoundedRelation.rel
local notation "knot" => knotWith (ElabV3.weightedRank C (pair (pair l p) q)) C

/-- The last component drops at each site where the first two are equal. -/
def Last (l p q : Call → ElabScope → Nat) (site : Call → ElabScope → Prop) (j : Call) (sc : ElabScope) : Prop :=
  ∀ i sc', site i sc' → l i sc' = l j sc → p i sc' = p j sc → q i sc' < q j sc

omit [FreshNames] in
private theorem descend (lead : l i sc' ≤ l j sc) (pay : p i sc' ≤ p j sc) (last : l i sc' = l j sc → p i sc' = p j sc → q i sc' < q j sc) :
    pair (pair l p) q i sc' ≺ pair (pair l p) q j sc :=
  rel_iff.mpr <| (Nat.lt_or_eq_of_le lead).elim (fun less => .inl (rel_iff.mpr (.inl less))) fun same =>
    (Nat.lt_or_eq_of_le pay).elim (fun less => .inl (rel_iff.mpr (.inr ⟨same, less⟩))) fun eq =>
      .inr ⟨Prod.ext same eq, last same eq⟩

omit [FreshNames] in
/-- **The comparison fails at a request with a source loop** where the statement `j` costs nothing in both parts and the payment counts
the loops, whatever the last component is. -/
theorem loop_fails (free : l j sc = 0) (zero : p j sc = 0) (counts : loops i ≤ p i sc')
    (loop : 0 < loops i) : ¬ pair (pair l p) q i sc' ≺ pair (pair l p) q j sc := fun low => by
  rcases rel_iff.mp low with first | ⟨eq, _⟩
  · rcases rel_iff.mp first with less | ⟨_, less⟩ <;> exact absurd less (by simp only [free, zero]; exact Nat.not_lt_zero _)
  · have : p i sc' = p j sc := congrArg Prod.snd eq
    omega

/-- **The comparisons of one `require(c, e(args))`**, for two components and any last one that drops where both are equal. `CallPaid` is
void at a declared error. -/
theorem requireErr_bounds (L : Component C R l) (P : Component C R p) {c e args sc st} (paid : CallPaid C l c e args sc ∧ CallPaid C p c e args sc)
    (last : Last l p q (RequireSite C R c e args sc st) (.stmt (.requireErr c e args)) sc) :
    StatementRequireErrorGeneralOrder.Bounds C R (pair (pair l p) q) c e args sc st := by
  obtain ⟨⟨_, L, l⟩, _, P, p⟩ := And.intro L P
  have all {i sc'} (site : RequireSite C R c e args sc st i sc') := descend (requireErr_stays L (l sc).1 (l sc).2 paid.1 site)
    (requireErr_stays P (p sc).1 (p sc).2 paid.2 site) (last _ _ site)
  exact { hoist := fun l p m q => all (.hoist ⟨_, l, p⟩ m q), branch := fun l p m => all (.branch ⟨_, l, p⟩ m)
          literal := fun l p m => all (.literal ⟨_, l, p⟩ m), holder := fun x l p m r => all (.holder x ⟨_, l, p⟩ m r)
          read := fun x l p m => all (.read x ⟨_, l, p⟩ m) }

/-- **The field `requireErr`**, where `CallPaid` holds in both components at every statement. -/
theorem requireErr_field (L : Component C R l) (P : Component C R p) (within : AnyHoistV2.WithinV2 C R (pair (pair l p) q))
    (paid : ∀ c e args sc, CallPaid C l c e args sc ∧ CallPaid C p c e args sc)
    (last : ∀ c e args sc st, Last l p q (RequireSite C R c e args sc st) (.stmt (.requireErr c e args)) sc) :
    ∀ c e args, StatementCasesV2.Always C (pair (pair l p) q) (.requireErr c e args) :=
  StatementRequireErrorGeneralOrder.requireErr within fun _ _ _ _ _ => requireErr_bounds L P (paid _ _ _ _) (last _ _ _ _ _)

/-- **The field `revertErr`**. `encoder` is left open: a request that costs more in a part has a source loop, and must rank below. -/
theorem revertErr_field (L : Component C R l) (P : Component C R p) (within : AnyHoistV2.WithinV2 C R (pair (pair l p) q))
    (last : ∀ e args sc, Last l p q (RevertSite C R knot e args sc) (.stmt (.revertErr e args)) sc)
    (encoder : ∀ e args sc i sc', RevertSite C R knot e args sc i sc' → 0 < loops i →
      l (.stmt (.revertErr e args)) sc < l i sc' ∨ p (.stmt (.revertErr e args)) sc < p i sc' → pair (pair l p) q i sc' ≺ pair (pair l p) q (.stmt (.revertErr e args)) sc) (e : String) (args : List RawExpr) :
    StatementCasesV2.Always C (pair (pair l p) q) (.revertErr e args) := by
  have all {e args sc i sc'} (site : RevertSite C R knot e args sc i sc') :
      sc' = sc ∧ pair (pair l p) q i sc' ≺ pair (pair l p) q (.stmt (.revertErr e args)) sc := by
    obtain ⟨⟨_, L, l⟩, _, P, p⟩ := And.intro L P
    obtain ⟨rfl, lead⟩ := revertErr_stays L (l sc).1 within site
    have pay := (revertErr_stays P (p _).1 within site).2
    refine ⟨rfl, (Decidable.em _).elim (fun up => encoder _ _ _ _ _ site (Nat.pos_of_ne_zero fun none => ?_) up) fun low =>
      descend (by omega) (by omega) (last _ _ _ _ _ site)⟩
    rw [none] at lead pay; omega
  exact StatementRevertErrorGeneralOrder.revertErr
    { argument := fun _ _ _ _ _ run _ ha _ q => (all (.argument run ha q)).2
      encode := fun _ _ _ _ _ run _ _ _ _ _ ready _ _ _ _ _ reached =>
        have ⟨same, low⟩ := all (.encode run ready reached); same ▸ .right _ (same ▸ low)
      memory := fun _ _ _ _ _ run _ _ _ _ _ ready _ _ _ _ encoded shape _ _ _ _ _ reached =>
        have ⟨same, low⟩ := all (.memory run ready encoded shape reached); same ▸ .right _ (same ▸ low) } within e args

variable {K : String → Prop} {r : Nat} {u : ElabScope → String → Nat}

/-- **The leading part of the raised rank meets the premises**, for `u` that ignores `top` and is free at the names
that the passes write. No other bound on `u` is used, and `#callValue` need not be in `K`. -/
theorem leading_part (written : ∀ f, Written f → ¬ K f) (free : ∀ sc f, Written f → u sc f = 0)
    (top : ∀ sc : ElabScope, u {sc with top := false} = u sc) (keep : ∀ sc a b, R a b → count (charge K r (u sc)) b ≤ count (charge K r (u sc)) a) :
    Component C R (value (raised K r u .leading)) := by
  refine ⟨_, value_reads _, fun sc => ⟨?_, by simp only [raised, top]⟩⟩
  have none (f) (h : Written f) : charge K r (u sc) f = 0 := (if_neg (written f h)).trans (free sc f h)
  have H := TryPushCodings.count_conditions none
  exact
    { order := fun funs e o => TryPushCodings.orderNamed_le H funs e o
      fn := fun _ e o => TryPushCodings.fnPure_le H e o
      convert := fun _ _ _ _ _ run => LoopPreparationPeak.toBytesAt_keep
        ⟨fun _ _ => Nat.zero_le _, fun m n e _ => by
          simp only [widenBytes, raised, scheme, exprPotential, exprPotentials, callWeights, none _ (.type .uint (8 * n))]
          omega⟩ _ _ _ _ run
      bytes := fun _ e o => TryPushCodings.bytesPure_le H e o, narrow := fun _ _ e o => TryPushCodings.narrowPure_le H e o
      light := DispatchReserve.scheme_light .., free := ⟨rfl, rfl, none _ (.fixed (by decide))⟩, output := keep sc
      request := fun e i req => .inr (by
        simpa only [raised, scheme, Nat.zero_mul, Nat.add_zero] using TryPushCodings.requests_le H (keep sc) req) }

/-- **The payment part of the raised rank meets them.** -/
theorem payment_part (written : ∀ f, Written f → ¬ K f) (keep : LoopPaymentCharges.OutputsKeep (charge K r (sliced hoistWeights.call)) R) :
    Component C R (value (raised K r (fun _ => sliced hoistWeights.call) .payment)) := by
  refine ⟨_, value_reads _, fun sc => ⟨?_, rfl⟩⟩
  have none (f) (h : Written f) : charge K r (sliced hoistWeights.call) f = 0 :=
    (if_neg (written f h)).trans <| (Decidable.em (f = bytesLitName)).elim (· ▸ by decide) (PassPaymentCharges.sliced_free.free f h)
  have H : PassPaymentCharges.FreeWrites (charge K r (sliced hoistWeights.call)) := ⟨fun f h _ => none f h⟩
  open PassPaymentCharges LoopPreparationPeak in
  exact
    { order := fun funs e o => orderNamed_keep constructors orderTerms funs e o
      convert := fun _ _ _ _ _ run => toBytesAt_keep (byteCasts H) _ _ _ _ run
      fn := fun _ e o => fnPure_keep constructors (byteCasts H) (functionTerms H) e o
      bytes := fun _ e o => bytesPure_keep constructors (byteCasts H) (byteTerms H) e o
      narrow := fun _ _ e o => narrowPure_keep H _ e o
      light := DispatchReserve.scheme_light .., free := ⟨rfl, rfl, none _ (.fixed (by decide))⟩, output := keep
      request := fun e i req => by
        have := StatementLexLift.stays_nat_iff.mp (LoopPaymentCharges.requests_stays (C := C)
          (sc := sc) (sc' := sc) (none _ (.fixed (by decide))) keep req)
        cases i with
        | callRet => exact .inl rfl
        | _ => exact .inr (by simpa only [raised, scheme, Nat.one_mul] using this) }

omit [FreshNames] in
/-- **`CallPaid` fails at the raised form** at every name in `K` that is no custom error, under the condition `true` and without
arguments, for a positive reserve: the statement costs nothing, the call the reserve. -/
theorem call_unpaid {p : DispatchReserve.Part} {e : String} (mem : K e) (pos : 0 < r) (none : lookupBy e C.errors = none) :
    ¬ CallPaid C (value (raised K r u p)) (.bool true) e [] sc := fun paid => by
  have paid := paid none
  cases p <;> simp [value, raised, scheme, exprPotential, exprPotentials, charge, mem, Scheme.weight, peak, most, RawStmt.exprs, RawStmt.blocks,
    RawStmt.flatMapDeep_eq, roots, SlicePayment.withCalls, callWeights, ElabLoopMeasure.stmtCount, hoistWeights] at paid <;> omega

-- The string-reason test accepts a call of a declared function that returns a string.
#guard stringReason? { vars := [], funs := [("f", { params := [], rets := [("s", .ref bytesR)], retMem := true, body := []
                                                    widths := [("s[]#bytes", 1), ("s#string", 1), ("s[]", 8)] })] } [] (.call "f" [])

private def nested : RefTy := .array (.ref (.array (.prim .uint)))
private def nestedErr : Contract := { vars := [], errors := [("E", { params := [("a", .ref nested)], body := [] })] }
private def unroll : Nat → DecodeKnot nestedErr
  | 0, _ => throw "end" | n + 1, i => knotF nestedErr (unroll n) i
-- Production requests a statement with a source loop at `revert E(a)` for `error E(uint[][] a)`.
#guard knotF nestedErr (fun i => if 0 < loops i then throw "loop" else unroll 5 i) (.stmt (.revertErr "E" [.name "a"]))
  { funs := [], top := false, retainFailureData := true } ([("a", .mem nested)], 1) {} matches .error "loop"

/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementErrors.requireErr_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms requireErr_field
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementErrors.revertErr_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms revertErr_field

end Fields
end Solidity.ElabKnotLaws.RankClosed.RaisedStatementErrors

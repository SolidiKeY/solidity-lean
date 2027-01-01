import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryTailDispatch
import Solidity.Correctness.Elab.KnotStable.RankClosed.RaisedStatementError
import Solidity.Correctness.Elab.KnotStable.RankClosed.RaisedStatementErrors
import Solidity.Correctness.Elab.KnotStable.RankClosed.RaisedStatementOwn
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementAnyRank

/-! The opened-slice component does not rise at the prepared argument, standard
encoder, or memory capture of a custom-error revert. The comparisons use the
scope-independent operand conditions of `EntryTailDispatch` and its floor of
one. The encoder comparisons retain the runs and readers of the reached sites. -/

namespace Solidity.ElabKnotLaws.RankClosed.EntryDepthRevertEdges
open Semantics ElabV2 ElabAgree
open StmtDecreases (ErrorArgs Widened bind_ok)
open HoistBuiltinDecreases (Encoded OutputsWithin Word)
open HoistBuiltinDecreases.EncoderStatements (bytes_shape standard_covered)
open HoistCallTailDecreases (Requests)
open HoistEncodeConditional (EncodingM)
open EntryTailDispatch (comp weigh weigh_le)
open LoopCodings (most)
open TryPushCodings (Conditions le_most)
open StatementRevertErrorGeneralOrder (EncodingReady)
open RaisedStatementErrors (RevertSite)

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {g : RawExpr → Nat}
  {e : String} {args prepared : List RawExpr} {sc sc' : ElabScope}
  {Γ : ECtx} {i : Call} {k : DecodeKnot C}

private theorem revertMap {F : RawExpr → Except String RawExpr} {s : RawStmt}
    (run : (RawStmt.revertErr e args).mapExprsM F = .ok s) :
    ∃ ys, args.mapM F = .ok ys ∧ s = .revertErr e ys := by
  simp only [RawStmt.mapExprsM] at run
  obtain ⟨ys, ok, finish⟩ := bind_ok run
  cases finish
  exact ⟨ys, ok, rfl⟩

private theorem atom (h : Conditions g) {x : RawExpr} (plain : TryPushCodings.plain x = true)
    (parts : x.parts = []) : g x ≤ 0 :=
  h.node_le plain (by rw [parts]; exact nofun)

private theorem num_le (h : Conditions g) (v n : Nat) : g (.num v) ≤ n :=
  Nat.le_trans (atom h rfl rfl) (Nat.zero_le _)

private theorem name_le (h : Conditions g) (x : String) (n : Nat) : g (.name x) ≤ n :=
  Nat.le_trans (atom h rfl rfl) (Nat.zero_le _)

private theorem widen_le (h : Conditions g) (m n : Nat) (a : RawExpr) :
    g (widenBytes m n a) ≤ g a := by
  apply h.node_le rfl
  change ∀ x ∈ [RawExpr.call (tyName .uint (8 * n)) [a], .num (8 * (n - m))], g x ≤ g a
  exact List.forall_mem_cons.mpr ⟨h.written_le (.type _ _) (List.forall_mem_singleton.mpr (Nat.le_refl _)),
    List.forall_mem_singleton.mpr (num_le h _ _)⟩

variable [FreshNames]

private theorem widened (h : Conditions g) {as bs : List RawExpr} {n : Nat}
    (run : Widened C Γ e as bs) (low : ∀ a ∈ as, g a ≤ n) : ∀ b ∈ bs, g b ≤ n := by
  unfold Widened at run
  split at run
  · exact run ▸ low
  · rename_i d _
    have cast (p : (String × Ty) × RawExpr) (b : RawExpr)
        (ok : toBytesAt? C Γ (lookupBy (p.1.1 ++ "#bytes") d.widths) p.2 p.2 = .ok b) :
        g b ≤ g p.2 :=
      LoopPreparationPeak.toBytesAt_keep
        ⟨fun v a => num_le h v (g a), fun m n a _ => widen_le h m n a⟩ _ _ _ _ ok
    have inputs : ∀ p ∈ d.params.zip as, g p.2 ≤ n :=
      fun p hp => low p.2 (List.of_mem_zip hp).2
    revert inputs
    generalize d.params.zip as = pairs at run
    intro inputs
    induction pairs generalizing bs with
    | nil => cases run; exact nofun
    | cons p pairs ih =>
      rw [List.mapM_cons] at run
      obtain ⟨b, hb, run⟩ := bind_ok run
      obtain ⟨bs, hbs, run⟩ := bind_ok run
      cases run
      exact List.forall_mem_cons.mpr
        ⟨Nat.le_trans (cast p b hb) (inputs p (.head _)), ih hbs fun x hx => inputs x (.tail _ hx)⟩

private theorem prepared_le (h : Conditions g) (run : ErrorArgs C sc Γ e args prepared) :
    ∀ a ∈ prepared, g a ≤ most g args := by
  obtain ⟨as, bs, s₂, s₃, order, wide, fn, bytes, narrow⟩ := run
  have mapped {F : RawExpr → Except String RawExpr} {s t : RawStmt}
      (pass : s.mapExprsM F = .ok t) (keep : ∀ a b, F a = .ok b → g b ≤ g a)
      (input : ∀ a ∈ s.exprs, g a ≤ most g args) (b : RawExpr) (hb : b ∈ t.exprs) :
      g b ≤ most g args := by
    simpa only [Nat.one_mul, Nat.add_zero] using RawStmt.mapExprsM_own_bound
      F s t pass b hb g 1 0 (most g args) (Nat.le_refl 1) input
      (fun a z hz => by simpa only [Nat.one_mul, Nat.add_zero] using keep a z hz)
  obtain ⟨cs, _, rfl⟩ := revertMap fn
  have bytes' : (RawStmt.revertErr e cs).mapExprsM (bytesPure C Γ) = .ok s₃ := by
    simpa [bytesStmt] using bytes
  have ordered := mapped order (TryPushCodings.orderNamed_le h sc.funs) (fun _ ha => le_most ha)
  have converted := widened h wide ordered
  have functions := mapped fn (TryPushCodings.fnPure_le h) converted
  have byteArgs := mapped bytes' (TryPushCodings.bytesPure_le h) functions
  exact mapped narrow (TryPushCodings.narrowPure_le h) byteArgs

omit [FreshNames] in
private theorem parent_le (g : RawExpr → Nat) (e : String) (args : List RawExpr) :
    most g args ≤ weigh g (.revertErr e args) :=
  Nat.le_max_left _ _

/-- The request of a prepared argument, as in `OwnEdge.revertErrArgument`. -/
theorem argument (h : Conditions g) (keep : ∀ a b, R a b → g b ≤ g a)
    (prep : ErrorArgs C sc Γ e args prepared) {a : RawExpr} (ha : a ∈ prepared)
    (q : Requests C R a i) :
    comp (fun _ => g) 1 i sc ≤ comp (fun _ => g) 1 (.stmt (.revertErr e args)) sc := by
  have low := Nat.le_trans (TryPushCodings.requests_le h keep q)
    (Nat.le_trans (prepared_le h prep a ha) (parent_le g e args))
  rcases RaisedStatementOwn.requests_shape q with ⟨b, rfl⟩ | ⟨s, rfl, emitted⟩
  · exact Nat.sub_le_sub_right low 1
  · apply Nat.sub_le_sub_right
    change max _ (most g (s.flatMapDeep DispatchReserve.roots)) ≤ _
    rw [RaisedStatementOwn.emitted_roots emitted]
    exact Nat.max_le.mpr ⟨low, Nat.zero_le _⟩

/-- Non-rise on the indexed argument edge for rank transfer. -/
theorem own (h : Conditions g) (keep : ∀ a b, R a b → g b ≤ g a) :
    StatementAnyRank.NoRise (StatementAnyRank.OwnEdge C R .revertErrArgument)
      (comp (fun _ => g) 1) := by
  intro i sc' s sc edge
  cases edge with
  | revertErrArgument prep ha q => exact argument h keep prep ha q

variable {sig : String} {values : List RawExpr} {marks : List (Option AbiKind)}
  {st st' : ECtx × Nat} {memo memo' : CallMemo} {tag : HoistEncodeConditional.Site} {s : RawStmt}

private theorem values_le (h : Conditions g) (keep : ∀ a b, R a b → g b ≤ g a)
    (within : OutputsWithin R k) (prep : ErrorArgs C sc Γ e args prepared)
    (ready : EncodingReady C k e prepared sc sig values marks st memo) :
    ∀ v ∈ values, g v ≤ most g args := by
  obtain ⟨_, _, _, _, _, _, _, _, _, eager, _⟩ := ready.prefixRun
  have outputs := RaisedStatementError.eager_output (H := R) (callBodyRec C k).hoist prepared _
    (fun a sc st m out st' m' run => within a sc out ⟨st, m, st', m', run⟩)
    _ _ _ _ _ _ eager
  intro v hv
  obtain ⟨a, ha, ⟨x, rfl⟩ | kept⟩ := outputs v hv
  · exact name_le h _ _
  · exact Nat.le_trans (keep _ _ kept) (prepared_le h prep _ ha)

omit [FreshNames] in
private theorem word_le (h : Conditions g) {V : RawExpr → Prop} {n : Nat}
    (input : ∀ a, V a → g a ≤ n) {a : RawExpr} (word : Word V a) : g a ≤ n := by
  induction word with
  | input ha => exact input _ ha
  | num => exact num_le h _ _
  | name => exact name_le h _ _
  | field _ _ ih | newArr _ _ ih =>
    exact h.node_le rfl (List.forall_mem_singleton.mpr ih)
  | cell _ _ ih =>
    exact h.node_le rfl (List.forall_mem_cons.mpr ⟨name_le h _ _, List.forall_mem_singleton.mpr ih⟩)
  | row _ _ ih =>
    exact h.node_le rfl (List.forall_mem_cons.mpr ⟨ih, List.forall_mem_singleton.mpr (name_le h _ _)⟩)
  | item _ _ ih =>
    exact h.node_le rfl (List.forall_mem_cons.mpr ⟨ih, List.forall_mem_singleton.mpr (num_le h _ _)⟩)
  | arith _ _ _ lhs rhs =>
    exact h.node_le rfl (List.forall_mem_cons.mpr ⟨lhs, List.forall_mem_singleton.mpr rhs⟩)

omit [FreshNames] in
private theorem kind_le (h : Conditions g) {a : RawExpr} {n : Nat} (ha : g a ≤ n) (kind : AbiKind) :
    g (kind.word a) ≤ n := by
  cases kind <;> simp only [AbiKind.word] <;> try exact ha
  · exact h.node_le rfl (List.forall_mem_singleton.mpr ha)
  · exact h.node_le rfl (List.forall_mem_cons.mpr ⟨ha, List.forall_mem_cons.mpr
      ⟨num_le h _ _, List.forall_mem_singleton.mpr (num_le h _ _)⟩⟩)

omit [FreshNames] in
private theorem encoded_le (h : Conditions g) {V : RawExpr → Prop} {n : Nat}
    (input : ∀ a, V a → g a ≤ n) (enc : Encoded V s) : weigh g s ≤ n := by
  induction enc with
  | word _ _ kind hw =>
    exact weigh_le.mpr ⟨List.forall_mem_singleton.mpr (kind_le h (word_le h input hw) kind), nofun, nofun⟩
  | memory _ _ hw => exact weigh_le.mpr ⟨List.forall_mem_singleton.mpr (word_le h input hw), nofun, nofun⟩
  | assign hl hr => exact weigh_le.mpr ⟨List.forall_mem_cons.mpr
      ⟨word_le h input hl, List.forall_mem_singleton.mpr (word_le h input hr)⟩, nofun, nofun⟩
  | @byte l w byte hl hr =>
    have rhs : g (.call "uint8" [.binop .shr w (.num byte)]) ≤ n := h.written_le (.fixed (by decide : "uint8" ∈ TryPushCodings.fixedNames))
      (List.forall_mem_singleton.mpr (word_le h (fun _ hf => hf.elim) (.arith rfl hr (.num _))))
    exact weigh_le.mpr ⟨List.forall_mem_cons.mpr
      ⟨word_le h input hl, List.forall_mem_singleton.mpr rhs⟩, nofun, nofun⟩
  | loop hc _ ih =>
    exact weigh_le.mpr ⟨by simpa [RawStmt.exprs, RawLoopSpec.exprs] using word_le h input hc,
      nofun, by simpa [RawStmt.blocks] using ih⟩

/-- The encoder request at the reached site and reader, as in `Runs.encode`. -/
theorem encode (h : Conditions g) (keep : ∀ a b, R a b → g b ≤ g a)
    (within : OutputsWithin R k) (prep : ErrorArgs C sc Γ e args prepared)
    (ready : EncodingReady C k e prepared sc sig values marks st memo)
    (reached : (EncodingM.standard false values marks (some (.num (customSelector sig).toNat))).reaches
      (fun s => k (.stmt s)) sc st memo tag s sc' st' memo') :
    comp (fun _ => g) 1 (.stmt s) sc' ≤ comp (fun _ => g) 1 (.stmt (.revertErr e args)) sc := by
  obtain ⟨_, enc⟩ := (standard_covered (V := (g · ≤ most g args)) false values marks _
    (values_le h keep within prep ready) (fun _ eq => by cases eq; exact num_le h _ _)
    (fun s => k (.stmt s)) sc st memo).1 _ _ _ _ _ reached
  exact Nat.sub_le_sub_right (Nat.le_trans (encoded_le h (fun _ low => low) enc) (parent_le g e args)) 1

/-- The reached memory capture, after the successful encoder and shape check of
`Runs.memory`, does not raise the component. -/
theorem memory (h : Conditions g) (_prep : ErrorArgs C sc Γ e args prepared)
    (_ready : EncodingReady C k e prepared sc sig values marks st memo)
    {Q : SProg C} {bytes : RawExpr} {st₁ : ECtx × Nat} {memo₁ : CallMemo}
    (run : (callBodyRec C k).abiEncode true false values marks
      (some (.num (customSelector sig).toNat)) sc st memo = .ok (((Q, bytes), st₁), memo₁))
    (_shape : shapeCheck C st₁.1 dynBytesRows bytes = .ok ())
    (reached : (EncodingM.bytes .body bytes).reaches (fun s => k (.stmt s))
      sc st₁ memo₁ tag s sc' st' memo') :
    comp (fun _ => g) 1 (.stmt s) sc' ≤ comp (fun _ => g) 1 (.stmt (.revertErr e args)) sc := by
  obtain ⟨x, rfl⟩ := ElabControlProof.encode_result_name C _ true false _ _ _ sc _ _ _ _ _ run
  obtain ⟨_, enc⟩ := (bytes_shape (V := (· = .name x)) rfl (fun s => k (.stmt s))
    sc st₁ memo₁).1 _ _ _ _ _ reached
  have low := encoded_le h (V := (· = .name x)) (n := 0) (by rintro _ rfl; exact name_le h x 0) enc
  exact Nat.sub_le_sub_right (Nat.le_trans low (Nat.zero_le _)) 1

/-- All three revert-error sites carry the same non-rise comparison, at their
original readers. Instantiate `g` with the scope-independent fare to use `net`. -/
theorem stays (h : Conditions g) (keep : ∀ a b, R a b → g b ≤ g a)
    (within : OutputsWithin R k) (site : RevertSite C R k e args sc i sc') :
    comp (fun _ => g) 1 i sc' ≤ comp (fun _ => g) 1 (.stmt (.revertErr e args)) sc := by
  cases site with
  | argument prep ha q => exact argument h keep prep ha q
  | encode prep ready reached => exact encode h keep within prep ready reached
  | memory prep ready run shape reached => exact memory h prep ready run shape reached

end Solidity.ElabKnotLaws.RankClosed.EntryDepthRevertEdges

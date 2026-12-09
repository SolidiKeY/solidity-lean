import Solidity.Correctness.Elab.CaptureAtoms
import Solidity.Correctness.Elab.PowerBody
import Solidity.Correctness.Elab.HoistSliceCopyCongruence
import Solidity.Syntax.Elab.MeasureV3.Preprocessing
import Solidity.Syntax.Elab.MeasureV3.StatementChildren

/-!
# Weighted elaborator measure

Reexports the unchanged weighted preprocessing foundation. The concrete rank
and every-real-call decrease proof remain open.
-/

namespace Solidity.ElabV3

open Semantics

/-- The explicit mapped-function, byte-statement and mapped-narrow sequence
bounds the whole statement under the default fresh-name instance. Child blocks
are preserved, so the direct-callee reserve is paid once. This does not cover
intervening statement rewrites or their recursive edges. -/
theorem fnStmt_bytes_narrow_stmtHeight (C : Contract) (Γf Γb Γn : ECtx) (unc : Bool)
    (s f b out : RawStmt) (hf : s.mapExprsM (fnPure C Γf) = .ok f)
    (hb : bytesStmt C Γb f = .ok b)
    (hn : b.mapExprsM (narrowPure C unc Γn) = .ok out) :
    ElabV2.stmtHeight out ≤ 2112 * ElabV2.stmtHeight s + 119 := by
  have own := fnStmt_bytes_narrow_weighted_height C Γf Γb Γn unc s f b out hf hb hn
  have input := ElabV2.exprs_le_stmtHeight s
  have keep : out.blocks = s.blocks :=
    (RawStmt.mapExprsM_blocks _ b out hn).trans
      ((RawStmt.bytesStmt_blocks C Γb f b hb).trans
        (RawStmt.mapExprsM_blocks _ s f hf))
  have full : ElabV2.stmtHeight out ≤ (2112 * ElabV2.stmtHeight s + 110) + 9 := by
    apply RawStmt.stmtHeight_le_of_blocks_eq keep <;> omega
  omega

/-- The two local preprocessing passes before the source-loop branch preserve
its source-loop count. This uses the default fresh-name instance, like the
existing byte-preprocessing control theorem. -/
theorem fnStmt_bytes_count (C : Contract) (Γf Γb : ECtx) (s f b : RawStmt)
    (hf : s.mapExprsM (fnPure C Γf) = .ok f)
    (hb : bytesStmt C Γb f = .ok b) :
    ElabLoopMeasure.stmtCount b = ElabLoopMeasure.stmtCount s := by
  have keep := ElabLoopMeasure.mapExprsM_count (fnPure C Γf) s
  rw [hf] at keep
  exact (ElabLoopMeasure.bytesStmt_count C Γb f b hb).trans (Except.ok.inj keep)

/-- Lowering a source loop after these two passes consumes a source-loop unit
measured at their input. The root premise is on the statement selected by the
actual loop branch. Earlier entry rewrites and later generated loops are not
covered by this local composition. -/
theorem fnStmt_bytes_lowered_count (C : Contract) (Γf Γb : ECtx) (s f b : RawStmt)
    (hf : s.mapExprsM (fnPure C Γf) = .ok f)
    (hb : bytesStmt C Γb f = .ok b) (hroot : ElabLoopMeasure.rootCount b = 1)
    (rs : Option (List String)) (sc : ElabScope) (st st' : ECtx × Nat)
    (m m' : CallMemo) (out : List RawStmt)
    (hrun : (((lowerLoops rs [b]).run sc).run st).run m = .ok ((out, st'), m')) :
    ElabLoopMeasure.listCount out < ElabLoopMeasure.stmtCount s := by
  have keep := fnStmt_bytes_count C Γf Γb s f b hf hb
  have lower := ElabLoopMeasure.lowerLoops_single_count rs b sc st st' m m' out hrun
  omega

/-- A member of the resulting lowering is below the two-pass input in the
existing rank. No expression-height bound on preprocessing is needed, because
the source-loop component strictly decreases. This is not a new all-edge rank. -/
theorem rank_lowered_after_fnStmt_bytes (C : Contract) (Γf Γb : ECtx)
    (s f b : RawStmt) (hf : s.mapExprsM (fnPure C Γf) = .ok f)
    (hb : bytesStmt C Γb f = .ok b) (hroot : ElabLoopMeasure.rootCount b = 1)
    (rs : Option (List String)) (sc₀ : ElabScope) (st st' : ECtx × Nat)
    (m m' : CallMemo) (out : List RawStmt)
    (hrun : (((lowerLoops rs [b]).run sc₀).run st).run m = .ok ((out, st'), m'))
    (sc sc' : ElabScope)
    (hs : sc'.callRank C = sc.callRank C ∨
      WellFoundedRelation.rel (sc'.callRank C) (sc.callRank C))
    (child : RawStmt) (hc : child ∈ out) :
    WellFoundedRelation.rel (ElabV2.rank C (.stmt child) sc')
      (ElabV2.rank C (.stmt s) sc) := by
  have lower := fnStmt_bytes_lowered_count C Γf Γb s f b hf hb hroot
    rs sc₀ st st' m m' out hrun
  have member := (ElabV2.mem_le hc).1
  exact ElabV2.rank_stmt C sc hs (.inl (by omega))


/-- The actual raw-slice binding policy eliminates every weighted reserve except
those on atoms and fields. In particular these bounds carry no credit for a
loop-generating operator when atoms and unary constructors have zero weight. -/
theorem boundAtom_potential_zero (w : ExprWeights) (ha : w.atom = 0)
    (hu : w.unary = 0) (e : RawExpr) (h : ElabSliceOpen.BoundAtom e) :
    exprPotential w e = 0 := by
  cases e <;> simp_all [ElabSliceOpen.BoundAtom, exprPotential]
  case field a f => cases a <;> simp_all [ElabSliceOpen.BoundAtom, exprPotential]

/-- Folding a slice length preserves zero credit when subtraction itself has
zero reserve. This does not assume either operand is a literal. -/
theorem sliceSub_potential_zero (w : ExprWeights) (ha : w.atom = 0)
    (hs : w.binary .sub = 0) (e o : RawExpr)
    (he : exprPotential w e = 0) (ho : exprPotential w o = 0) :
    exprPotential w (sliceSub e o) = 0 := by
  unfold sliceSub
  split <;> simp_all [exprPotential]

/-- Successful raw-slice opening returns bounds and a length with zero credit
for any weights satisfying the explicit three zero-reserve equations. The
prelude is deliberately not bounded here, nor are pre-existing slice views.
This is an output invariant, not an all-edge decrease or a concrete rank. -/
theorem inlineSliceOpen_raw_potential_zero (w : ExprWeights)
    (ha : w.atom = 0) (hu : w.unary = 0) (hs : w.binary .sub = 0)
    (t : String) (b i j : RawExpr) (v : SliceView) (pre : List RawStmt)
    (h : inlineSliceOpen t (.call "#sliceRaw" [b, i, j]) = .ok (v, pre)) :
    exprPotential w v.off = 0 ∧ exprPotential w v.fin = 0 ∧
      exprPotential w v.len = 0 := by
  obtain ⟨hoff, hfin⟩ := ElabSliceOpen.inlineSliceOpen_raw_atoms t b i j v pre h
  have off := boundAtom_potential_zero w ha hu v.off hoff
  have fin := boundAtom_potential_zero w ha hu v.fin hfin
  exact ⟨off, fin, sliceSub_potential_zero w ha hs v.fin v.off fin off⟩


/-- Index translation preserves zero potential when addition has zero reserve. -/
theorem sliceAdd_potential_zero (w : ExprWeights) (ha : w.atom = 0)
    (had : w.binary .add = 0) (o k : RawExpr)
    (ho : exprPotential w o = 0) (hk : exprPotential w k = 0) :
    exprPotential w (sliceAdd o k) = 0 := by
  unfold sliceAdd
  split <;> simp_all [exprPotential]

/-- The actual element-copy producer preserves zero expression potential at
all block depths, including the fixed-row loop body. This statement measures
its expressions, not loop credit or a general statement rank. Unsupported
reference shapes retain their existing refusal. -/
theorem sliceElementCopy_potential_zero [FreshNames] (w : ExprWeights)
    (ha : w.atom = 0) (hu : w.unary = 0)
    (hlt : w.binary .lt = 0) (had : w.binary .add = 0)
    (E : Ty) (ws : List (String × Nat)) (source target : RawExpr)
    (hs : exprPotential w source = 0) (ht : exprPotential w target = 0)
    (sc : ElabScope) (st st' : ECtx × Nat) (m m' : CallMemo) (copy : List RawStmt)
    (h : (((sliceElementCopy E ws source target).run sc).run st).run m =
      .ok ((copy, st'), m')) :
    exprPotentials w (copy.flatMap (RawStmt.flatMapDeep RawStmt.exprs)) = 0 := by
  have keep : ElabControlProof.Obs (sliceElementCopy E ws source target)
      (fun out => exprPotentials w (out.flatMap (RawStmt.flatMapDeep RawStmt.exprs)) = 0) := by
    unfold sliceElementCopy
    split
    · apply ElabControlProof.obs_pure
      simp [RawStmt.flatMapDeep, RawStmt.exprs, exprPotentials, hs, ht]
    · apply ElabControlProof.obs_any
      intro row
      apply ElabControlProof.obs_any
      intro idx
      apply ElabControlProof.obs_pure
      simp [RawStmt.flatMapDeep, RawStmt.exprs, RawLoopSpec.exprs,
        exprPotentials, exprPotential, ha, hu, hlt, had, hs, ht]
    · exact ElabControlProof.obs_throw
  exact keep sc st m copy st' m' h

/-- Compose real raw-view opening with the production element-copy arguments.
The returned length and every expression in the copy have zero potential;
the opening prelude, wrapper loop credit and strict decrease remain separate. -/
theorem raw_sliceElementCopy_potential_zero [FreshNames] (w : ExprWeights)
    (ha : w.atom = 0) (hu : w.unary = 0) (hsub : w.binary .sub = 0)
    (hlt : w.binary .lt = 0) (had : w.binary .add = 0)
    (t : String) (b lo hi : RawExpr) (v : SliceView) (pre : List RawStmt)
    (hopen : inlineSliceOpen t (.call "#sliceRaw" [b, lo, hi]) = .ok (v, pre))
    (E : Ty) (ws : List (String × Nat)) (j r : String)
    (sc : ElabScope) (st st' : ECtx × Nat) (m m' : CallMemo) (copy : List RawStmt)
    (hcopy : (((sliceElementCopy E ws (.index (.name v.base) (sliceAdd v.off (.name j)))
      (.index (.name r) (.name j))).run sc).run st).run m = .ok ((copy, st'), m')) :
    exprPotentials w (copy.flatMap (RawStmt.flatMapDeep RawStmt.exprs)) = 0 ∧
      exprPotential w v.len = 0 := by
  obtain ⟨hoff, _, hlen⟩ := inlineSliceOpen_raw_potential_zero w ha hu hsub
    t b lo hi v pre hopen
  have hadd := sliceAdd_potential_zero w ha had v.off (.name j) hoff ha
  refine ⟨sliceElementCopy_potential_zero w ha hu hlt had E ws _ _ ?_ ?_
    sc st st' m m' copy hcopy, hlen⟩
  · simp [exprPotential, hu, ha, hadd]
  · simp [exprPotential, hu, ha]


private theorem exprPotentials_append (w : ExprWeights) (xs ys : List RawExpr) :
    exprPotentials w (xs ++ ys) = max (exprPotentials w xs) (exprPotentials w ys) := by
  induction xs with
  | nil => simp [exprPotentials]
  | cons x xs ih => simp [exprPotentials, ih, Nat.max_assoc]

/-- The nonzero counterpart of the slice-offset invariant. -/
theorem sliceAdd_potential_max (w : ExprWeights) (ha : w.atom = 0)
    (had : w.binary .add = 0) (o k : RawExpr) :
    exprPotential w (sliceAdd o k) = max (exprPotential w o) (exprPotential w k) := by
  unfold sliceAdd
  split <;> simp_all [exprPotential]

/-- Descriptor lengths retain the maximum potential of their two bounds. -/
theorem sliceSub_potential_max (w : ExprWeights) (ha : w.atom = 0)
    (hs : w.binary .sub = 0) (e o : RawExpr) :
    exprPotential w (sliceSub e o) = max (exprPotential w e) (exprPotential w o) := by
  unfold sliceSub
  split <;> simp_all [exprPotential]

/-- Element copying retains arbitrary input expression potential, including
for pre-existing descriptors whose bounds have not been captured. This is
still the expression projection at all block depths, not a statement rank. -/
theorem sliceElementCopy_potential_max [FreshNames] (w : ExprWeights)
    (ha : w.atom = 0) (hu : w.unary = 0)
    (hlt : w.binary .lt = 0) (had : w.binary .add = 0)
    (E : Ty) (ws : List (String × Nat)) (source target : RawExpr)
    (sc : ElabScope) (st st' : ECtx × Nat) (m m' : CallMemo) (copy : List RawStmt)
    (h : (((sliceElementCopy E ws source target).run sc).run st).run m =
      .ok ((copy, st'), m')) :
    exprPotentials w (copy.flatMap (RawStmt.flatMapDeep RawStmt.exprs)) =
      max (exprPotential w source) (exprPotential w target) := by
  have keep : ElabControlProof.Obs (sliceElementCopy E ws source target)
      (fun out => exprPotentials w (out.flatMap (RawStmt.flatMapDeep RawStmt.exprs)) =
        max (exprPotential w source) (exprPotential w target)) := by
    unfold sliceElementCopy
    split
    · apply ElabControlProof.obs_pure
      simp [RawStmt.flatMapDeep, RawStmt.exprs, exprPotentials, Nat.max_comm]
    · apply ElabControlProof.obs_any
      intro row
      apply ElabControlProof.obs_any
      intro idx
      apply ElabControlProof.obs_pure
      simp [RawStmt.flatMapDeep, RawStmt.exprs, RawLoopSpec.exprs,
        exprPotentials, exprPotential, ha, hu, hlt, had, Nat.max_comm]
    · exact ElabControlProof.obs_throw
  exact keep sc st m copy st' m' h

/-- The existing production wrapper adds no expression reserve under these
weights; the imported wrapper definition and count/height facts stay unchanged. -/
theorem sliceCopyBody_potential (w : ExprWeights) (ha : w.atom = 0)
    (hu : w.unary = 0) (hlt : w.binary .lt = 0) (had : w.binary .add = 0)
    (v : SliceView) (T : RawTy) (L j r : String) (copy : List RawStmt) :
    exprPotentials w ((ElabAgree.sliceCopyBody v T L j r copy).flatMap
      (RawStmt.flatMapDeep RawStmt.exprs)) =
      max (exprPotential w v.len)
        (exprPotentials w (copy.flatMap (RawStmt.flatMapDeep RawStmt.exprs))) := by
  simp [ElabAgree.sliceCopyBody, List.flatMap_append, RawStmt.flatMapDeep,
    RawStmt.exprs, RawLoopSpec.exprs, exprPotentials_append, exprPotentials,
    exprPotential, ha, hu, hlt, had]

/-- At the actual element-copy arguments, the complete wrapper's expression
projection depends only on the opened view's length and offset. -/
theorem sliceCopyBody_potential_of_copy [FreshNames] (w : ExprWeights)
    (ha : w.atom = 0) (hu : w.unary = 0)
    (hlt : w.binary .lt = 0) (had : w.binary .add = 0)
    (v : SliceView) (T : RawTy) (L j r : String) (E : Ty) (ws : List (String × Nat))
    (sc : ElabScope) (st st' : ECtx × Nat) (m m' : CallMemo) (copy : List RawStmt)
    (hcopy : (((sliceElementCopy E ws (.index (.name v.base) (sliceAdd v.off (.name j)))
      (.index (.name r) (.name j))).run sc).run st).run m = .ok ((copy, st'), m')) :
    exprPotentials w ((ElabAgree.sliceCopyBody v T L j r copy).flatMap
      (RawStmt.flatMapDeep RawStmt.exprs)) = max (exprPotential w v.len) (exprPotential w v.off) := by
  have hc := sliceElementCopy_potential_max w ha hu hlt had E ws _ _
    sc st st' m m' copy hcopy
  have hadd := sliceAdd_potential_max w ha had v.off (.name j)
  have keep : exprPotentials w (copy.flatMap (RawStmt.flatMapDeep RawStmt.exprs)) =
      exprPotential w v.off := by simpa [exprPotential, ha, hu, hadd] using hc
  rw [sliceCopyBody_potential w ha hu hlt had, keep]

/-- Both successful opening forms pay for the production wrapper's at-most-two
loops and its expression projection. Descriptor bounds may retain arbitrary
potential. The opening prelude is not covered; this is a local syntax-budget
decrease, not a concrete all-call rank or a scope/stability theorem. -/
theorem sliceCopyBody_budget_lt [FreshNames] (w : ExprWeights)
    (ha : w.atom = 0) (hu : w.unary = 0) (hsub : w.binary .sub = 0)
    (hlt : w.binary .lt = 0) (had : w.binary .add = 0)
    (reserve : 2 < w.call "#sliceCopy")
    (t : String) (view : RawExpr) (v : SliceView) (pre : List RawStmt)
    (hopen : inlineSliceOpen t view = .ok (v, pre))
    (T : RawTy) (L j r : String) (E : Ty) (ws : List (String × Nat))
    (sc : ElabScope) (st st' : ECtx × Nat) (m m' : CallMemo) (copy : List RawStmt)
    (hcopy : (((sliceElementCopy E ws (.index (.name v.base) (sliceAdd v.off (.name j)))
      (.index (.name r) (.name j))).run sc).run st).run m = .ok ((copy, st'), m')) :
    ElabLoopMeasure.listCount (ElabAgree.sliceCopyBody v T L j r copy) +
      exprPotentials w ((ElabAgree.sliceCopyBody v T L j r copy).flatMap
        (RawStmt.flatMapDeep RawStmt.exprs)) < exprPotential w (.call "#sliceCopy" [view]) := by
  obtain ⟨count, _⟩ := ElabAgree.sliceCopyBody_measure_of_copy sc v T L j r E ws copy
    ⟨st, m, st', m', hcopy⟩
  have keep := sliceCopyBody_potential_of_copy w ha hu hlt had v T L j r E ws
    sc st st' m m' copy hcopy
  have bound : max (exprPotential w v.len) (exprPotential w v.off) ≤ exprPotential w view := by
    rcases ElabCallHeight.inlineSliceOpen_cases t view v pre hopen with ⟨rfl, _⟩ | ⟨b, i, k, rfl⟩
    · have hlen := sliceSub_potential_max w ha hsub v.fin v.off
      simp only [SliceView.len, hlen, exprPotential, exprPotentials, ha, Nat.max_zero,
        Nat.zero_max]
      omega
    · obtain ⟨off, _, len⟩ := inlineSliceOpen_raw_potential_zero w ha hu hsub t b i k v pre hopen
      simp [off, len]
  simp only [exprPotential, exprPotentials, Nat.max_zero] at ⊢
  omega

/-- Each actual statement request in that wrapper inherits the strict budget
bound. This does not claim that the same budget decreases on other knot arms. -/
theorem sliceCopyBody_member_budget_lt [FreshNames] (w : ExprWeights)
    (ha : w.atom = 0) (hu : w.unary = 0) (hsub : w.binary .sub = 0)
    (hlt : w.binary .lt = 0) (had : w.binary .add = 0)
    (reserve : 2 < w.call "#sliceCopy")
    (t : String) (view : RawExpr) (v : SliceView) (pre : List RawStmt)
    (hopen : inlineSliceOpen t view = .ok (v, pre))
    (T : RawTy) (L j r : String) (E : Ty) (ws : List (String × Nat))
    (sc : ElabScope) (st st' : ECtx × Nat) (m m' : CallMemo) (copy : List RawStmt)
    (hcopy : (((sliceElementCopy E ws (.index (.name v.base) (sliceAdd v.off (.name j)))
      (.index (.name r) (.name j))).run sc).run st).run m = .ok ((copy, st'), m'))
    (s : RawStmt) (hs : s ∈ ElabAgree.sliceCopyBody v T L j r copy) :
    ElabLoopMeasure.stmtCount s + exprPotentials w (s.flatMapDeep RawStmt.exprs) <
      exprPotential w (.call "#sliceCopy" [view]) := by
  have total := sliceCopyBody_budget_lt w ha hu hsub hlt had reserve
    t view v pre hopen T L j r E ws sc st st' m m' copy hcopy
  have count := (ElabV2.mem_le hs).1
  have exprs := potentials_le w (s.flatMapDeep RawStmt.exprs)
    (exprPotentials w ((ElabAgree.sliceCopyBody v T L j r copy).flatMap
      (RawStmt.flatMapDeep RawStmt.exprs))) (fun e he =>
        argument_le w (List.mem_flatMap.mpr ⟨s, hs, he⟩))
  omega

/-- Binding one slice bound appends at most its initializer to the prelude.
It creates no loop and needs no zero-weight assumptions. This is a local
producer step, not a bound for the recursive slice-opening callbacks. -/
theorem bindBound_prelude_budget (w : ExprWeights) (t base sfx : String)
    (x : RawExpr) (ss : Array RawStmt) :
    ElabLoopMeasure.listCount (ElabSliceOpen.bindBound t base sfx x ss).2.toList =
      ElabLoopMeasure.listCount ss.toList ∧
    exprPotentials w ((ElabSliceOpen.bindBound t base sfx x ss).2.toList.flatMap
      (RawStmt.flatMapDeep RawStmt.exprs)) ≤
      max (exprPotentials w (ss.toList.flatMap (RawStmt.flatMapDeep RawStmt.exprs)))
        (exprPotential w x) := by
  unfold ElabSliceOpen.bindBound
  split
  · exact ⟨rfl, Nat.le_max_left _ _⟩
  · simp [Array.toList_push, List.flatMap_append, ElabLoopMeasure.listCount_append,
      ElabLoopMeasure.listCount, ElabLoopMeasure.stmtCount, RawStmt.flatMapDeep,
      RawStmt.exprs, exprPotentials_append, exprPotentials]

/-- Literal bytes, including the checked-power panic payload, need only the
bytes-call and atom reserves, independently of payload length. -/
theorem bytesLit_potential_le (w : ExprWeights) (bs : List Nat) :
    exprPotential w (.bytesLit bs) ≤ w.call bytesLitName + w.atom := by
  have nums : exprPotentials w (bs.map RawExpr.num) ≤ w.atom := by
    induction bs with
    | nil => simp [exprPotentials]
    | cons n ns ih =>
      simp only [List.map_cons, exprPotentials, exprPotential]
      omega
  simpa only [RawExpr.bytesLit, exprPotential] using
    Nat.add_le_add_left nums (w.call bytesLitName)

/-- Actual captured operands have bounded potential, including negative numeric
and byte literals. No positivity or fixed fresh-name instance is required. -/
theorem captureAtom_potential_le (w : ExprWeights) (e : RawExpr)
    (h : ElabCaptureProof.CaptureAtom e) :
    exprPotential w e ≤ max w.unary (w.call bytesLitName) + w.atom := by
  rcases ElabCaptureProof.captureAtom_cases e h with
    ⟨n, rfl⟩ | ⟨n, rfl⟩ | ⟨b, rfl⟩ | ⟨x, rfl⟩ | ⟨bs, rfl⟩
  · simp only [exprPotential]; omega
  · simp only [exprPotential]; omega
  · simp only [exprPotential]; omega
  · simp only [exprPotential]; omega
  · have hb := bytesLit_potential_le w bs
    omega

/-- The production capture computation supplies the atom premise at its actual
scope, context and memo, rather than assuming anything about the hoist output. -/
theorem forceArg_potential_le [FreshNames] (w : ExprWeights) (C : Contract)
    (e : RawExpr) (p : PrimTy) (sc : ElabScope) (st st' : ECtx × Nat)
    (m m' : CallMemo) (out : SProg C × RawExpr)
    (h : (((forceArg C e (some p)).run sc).run st).run m = .ok ((out, st'), m')) :
    exprPotential w out.2 ≤ max w.unary (w.call bytesLitName) + w.atom :=
  captureAtom_potential_le w out.2
    (ElabCaptureProof.forceArg_captureAtom C e p sc st st' m m' out h)

/-- The exact guarded power body has zero expression potential when the
operations it introduces have zero reserves. The source power reserve is free. -/
theorem powerBody_potential_zero (w : ExprWeights)
    (ha : w.atom = 0) (hu : w.unary = 0) (hb : w.call bytesLitName = 0)
    (hle : w.binary .le = 0) (heq : w.binary .eqB = 0)
    (hlt : w.binary .lt = 0) (hmul : w.binary .mul = 0)
    (hadd : w.binary .add = 0) (ht : w.ternary = 0)
    (a b : RawExpr) (ss : List RawStmt)
    (hatom : ElabCaptureProof.CaptureAtom a) (hbatom : ElabCaptureProof.CaptureAtom b)
    (hbody : ElabAgree.PowerBody a b ss) :
    exprPotentials w (ss.flatMap (RawStmt.flatMapDeep RawStmt.exprs)) = 0 := by
  have ea := captureAtom_potential_le w a hatom
  have eb := captureAtom_potential_le w b hbatom
  have ep := bytesLit_potential_le w ((Semantics.encodePanic 0x11).map UInt8.toNat)
  simp only [ha, hu, hb, Nat.max_self, Nat.zero_add] at ea eb ep
  have ea : exprPotential w a = 0 := Nat.eq_zero_of_le_zero ea
  have eb : exprPotential w b = 0 := Nat.eq_zero_of_le_zero eb
  have ep : exprPotential w (.bytesLit ((Semantics.encodePanic 0x11).map UInt8.toNat)) = 0 :=
    Nat.eq_zero_of_le_zero ep
  cases hbody
  simp only [List.flatMap_cons, List.flatMap_nil, RawStmt.flatMapDeep,
    RawStmt.exprs, RawLoopSpec.exprs, Option.toList, List.nil_append,
    List.cons_append, List.append_nil, exprPotentials, exprPotential,
    ha, hle, heq, hlt, hmul, hadd, ht, ea, eb, ep,
    Nat.zero_add, Nat.max_self]

/-- Actual successful operand capture pays for the guarded power body's one
loop and zero expression potential, in either evaluation order. This is a local
syntax budget; it does not assert global knot-rank or prelude preservation. -/
theorem powerBody_budget_lt_of_capture [FreshNames] (w : ExprWeights)
    (ha : w.atom = 0) (hu : w.unary = 0) (hb : w.call bytesLitName = 0)
    (hle : w.binary .le = 0) (heq : w.binary .eqB = 0)
    (hlt : w.binary .lt = 0) (hmul : w.binary .mul = 0)
    (hadd : w.binary .add = 0) (ht : w.ternary = 0) (reserve : 1 < w.binary .pow)
    (C : Contract) (rc : ElabRec C) (sc : ElabScope) (a b : RawExpr)
    (captured : SProg C × List RawExpr) (first last : RawExpr) (ss : List RawStmt)
    (hout : ElabAgree.Out sc (eagerArgsWith C rc.hoist
      (if C.evalOrder.binaryLeftToRight then [a, b] else [b, a]) false
      [some .uint, some .uint]) captured)
    (hpair : captured.2 = [first, last])
    (hbody : let operands := if C.evalOrder.binaryLeftToRight then (first, last) else (last, first)
      ElabAgree.PowerBody operands.1 operands.2 ss) :
    ElabLoopMeasure.listCount ss +
      exprPotentials w (ss.flatMap (RawStmt.flatMapDeep RawStmt.exprs)) <
      exprPotential w (.binop .pow a b) := by
  obtain ⟨st, m, st', m', hrun⟩ := hout
  have atoms : ∃ x y, captured.2 = [x, y] ∧
      ElabCaptureProof.CaptureAtom x ∧ ElabCaptureProof.CaptureAtom y := by
    split at hrun
    · exact ElabCaptureProof.eagerArgs_pair_captureAtoms C rc.hoist a b .uint .uint
        sc st st' m m' captured hrun
    · exact ElabCaptureProof.eagerArgs_pair_captureAtoms C rc.hoist b a .uint .uint
        sc st st' m m' captured hrun
  obtain ⟨x, y, hxy, hx, hy⟩ := atoms
  rw [hpair] at hxy
  simp only [List.cons.injEq, and_true] at hxy
  obtain ⟨rfl, rfl⟩ := hxy
  dsimp only at hbody
  split at hbody
  · have count := hbody.loopCount
    have pot := powerBody_potential_zero w ha hu hb hle heq hlt hmul hadd ht
      first last ss hx hy hbody
    simp only [exprPotential]
    omega
  · have count := hbody.loopCount
    have pot := powerBody_potential_zero w ha hu hb hle heq hlt hmul hadd ht
      last first ss hy hx hbody
    simp only [exprPotential]
    omega

/-- Either original binary operand decreases in potential followed by node
count, even when the operator reserve is zero. This local syntactic edge does
not cover transformed callback inputs or instantiate the full knot rank. -/
theorem binary_operand_potential_nodes_lt (w : ExprWeights) (op : BinOp)
    (a b child : RawExpr) (hchild : child = a ∨ child = b) :
    WellFoundedRelation.rel (exprPotential w child, child.nodes)
      (exprPotential w (.binop op a b), (RawExpr.binop op a b).nodes) := by
  have hp : exprPotential w child ≤ exprPotential w (.binop op a b) := by
    rcases hchild with rfl | rfl <;> simp only [exprPotential] <;> omega
  have hn : child.nodes < (RawExpr.binop op a b).nodes := by
    rcases hchild with rfl | rfl <;> simp only [RawExpr.nodes] <;> omega
  rcases Nat.lt_or_eq_of_le hp with hp | hp
  · exact Prod.Lex.left _ _ hp
  · rw [hp]
    exact Prod.Lex.right _ hn

/-- An original call argument decreases in potential followed by node count,
including calls with zero reserve and duplicated arguments. This is a local
syntax fact, not a bound for transformed arguments or reached callback states. -/
theorem call_argument_potential_nodes_lt (w : ExprWeights) (f : String)
    (args : List RawExpr) (child : RawExpr) (hchild : child ∈ args) :
    WellFoundedRelation.rel (exprPotential w child, child.nodes)
      (exprPotential w (.call f args), (RawExpr.call f args).nodes) := by
  have ha := argument_le w hchild
  have hn : child.nodes < (RawExpr.call f args).nodes := by
    have hmem := RawExpr.nodes_lt_of_mem hchild
    simp only [RawExpr.nodes]
    omega
  have hp : exprPotential w child ≤ exprPotential w (.call f args) := by
    simp only [exprPotential]; omega
  rcases Nat.lt_or_eq_of_le hp with hp | hp
  · exact Prod.Lex.left _ _ hp
  · rw [hp]
    exact Prod.Lex.right _ hn

/-- Every immediate original syntax child has at most its parent's potential.
Reserves may be zero; no transformed callback output is covered. -/
theorem part_potential_le (w : ExprWeights) (e child : RawExpr)
    (h : child ∈ e.parts) : exprPotential w child ≤ exprPotential w e := by
  cases e <;> simp [RawExpr.parts] at h <;>
    first
    | (have := argument_le w h; simp only [exprPotential]; omega)
    | (rcases h with rfl | rfl | rfl <;> simp only [exprPotential] <;> omega)
    | (rcases h with rfl | rfl <;> simp only [exprPotential] <;> omega)
    | (subst h; simp only [exprPotential]; omega)

/-- Immediate original syntax children decrease lexicographically for arbitrary
natural reserves. This does not assert decrease for rewritten recursive inputs. -/
theorem part_potential_nodes_lt (w : ExprWeights) (e child : RawExpr)
    (h : child ∈ e.parts) :
    WellFoundedRelation.rel (exprPotential w child, child.nodes)
      (exprPotential w e, e.nodes) := by
  have hp := part_potential_le w e child h
  have hn := RawExpr.measure_nodes.part e child h
  rcases Nat.lt_or_eq_of_le hp with hp | hp
  · exact Prod.Lex.left _ _ hp
  · rw [hp]
    exact Prod.Lex.right _ hn

/-- A member statement's source-loop and deep-expression budget is bounded
by the whole list budget; no reserve or production-run assumptions are needed. -/
theorem stmt_budget_le_list (w : ExprWeights) (ss : List RawStmt)
    (s : RawStmt) (hs : s ∈ ss) :
    ElabLoopMeasure.stmtCount s + exprPotentials w (s.flatMapDeep RawStmt.exprs) ≤
      ElabLoopMeasure.listCount ss +
        exprPotentials w (ss.flatMap (RawStmt.flatMapDeep RawStmt.exprs)) := by
  have count := (ElabV2.mem_le hs).1
  have exprs := potentials_le w (s.flatMapDeep RawStmt.exprs)
    (exprPotentials w (ss.flatMap (RawStmt.flatMapDeep RawStmt.exprs)))
    (fun e he => argument_le w (List.mem_flatMap.mpr ⟨s, hs, he⟩))
  omega

/-- Each statement of the exact generated power body inherits the strict local
budget after the actual successful capture, in either evaluation order. This
excludes capture preludes and does not instantiate the global knot rank. -/
theorem powerBody_member_budget_lt_of_capture [FreshNames] (w : ExprWeights)
    (ha : w.atom = 0) (hu : w.unary = 0) (hb : w.call bytesLitName = 0)
    (hle : w.binary .le = 0) (heq : w.binary .eqB = 0)
    (hlt : w.binary .lt = 0) (hmul : w.binary .mul = 0)
    (hadd : w.binary .add = 0) (ht : w.ternary = 0) (reserve : 1 < w.binary .pow)
    (C : Contract) (rc : ElabRec C) (sc : ElabScope) (a b : RawExpr)
    (captured : SProg C × List RawExpr) (first last : RawExpr) (ss : List RawStmt)
    (hout : ElabAgree.Out sc (eagerArgsWith C rc.hoist
      (if C.evalOrder.binaryLeftToRight then [a, b] else [b, a]) false
      [some .uint, some .uint]) captured)
    (hpair : captured.2 = [first, last])
    (hbody : let operands := if C.evalOrder.binaryLeftToRight then (first, last) else (last, first)
      ElabAgree.PowerBody operands.1 operands.2 ss)
    (s : RawStmt) (hs : s ∈ ss) :
    ElabLoopMeasure.stmtCount s + exprPotentials w (s.flatMapDeep RawStmt.exprs) <
      exprPotential w (.binop .pow a b) :=
  Nat.lt_of_le_of_lt (stmt_budget_le_list w ss s hs)
    (powerBody_budget_lt_of_capture w ha hu hb hle heq hlt hmul hadd ht reserve
      C rc sc a b captured first last ss hout hpair hbody)

/-- Ordinary capture preserves potential when names have zero reserve.
This bounds its returned expression, not its emitted program. -/
theorem captureExpr_potential_bound [FreshNames] (w : ExprWeights) (ha : w.atom = 0)
    (C : Contract) (e : RawExpr) :
    ElabControlProof.Obs (captureExpr C e) (fun out => exprPotential w out.2 ≤ exprPotential w e) := by
  intro sc st m out st' m' h
  rcases ElabCallArgsGood.captureExpr_shape C e sc st m out st' m' h with h | ⟨x, h⟩
  · rw [h]; exact Nat.le_refl _
  · rw [h]; simp only [exprPotential, ha]; exact Nat.zero_le _

/-- Effect-aware capture preserves returned-expression potential at zero atom
reserve, without constraining the later effects or operator reserves. -/
theorem captureBefore_potential_bound [FreshNames] (w : ExprWeights) (ha : w.atom = 0)
    (C : Contract) (e : RawExpr) (later : List RawExpr) :
    ElabControlProof.Obs (captureBefore C e later)
      (fun out => exprPotential w out.2 ≤ exprPotential w e) := by
  intro sc st m out st' m' h
  rcases ElabCallArgsGood.captureBefore_shape C e later sc st m out st' m' h with h | ⟨x, h⟩
  · rw [h]; exact Nat.le_refl _
  · rw [h]; simp only [exprPotential, ha]; exact Nat.zero_le _

open ElabControlProof in
/-- Narrow capture preserves returned-expression potential at zero atom reserve.
The successful observation keeps the actual scope, state and memo. -/
theorem narrowCapture_potential_bound [FreshNames] (w : ExprWeights) (ha : w.atom = 0)
    (C : Contract) (e : RawExpr) :
    Obs (narrowCapture C e) (fun out => exprPotential w out.2 ≤ exprPotential w e) := by
  unfold narrowCapture
  repeat' first
    | (apply obs_pure; exact Nat.le_refl _)
    | (apply obs_pure; simp only [exprPotential, ha]; exact Nat.zero_le _)
    | exact obs_throw
    | (with_reducible apply obs_any; intro x)
    | split

/-- Forced argument capture preserves returned-expression potential, including
its unannotated fallback. Successful observations retain actual state and memo. -/
theorem forceArg_potential_bound [FreshNames] (w : ExprWeights) (ha : w.atom = 0)
    (C : Contract) (e : RawExpr) (expected : Option PrimTy) :
    ElabControlProof.Obs (forceArg C e expected)
      (fun out => exprPotential w out.2 ≤ exprPotential w e) := by
  open ElabControlProof in
    simp only [forceArg]
    change Obs (if (e.isLit || e.bytesLit?.isSome || (e matches .bool _)) = true
      then _ else _) _
    by_cases he : (e.isLit || e.bytesLit?.isSome || (e matches .bool _)) = true
    · rw [if_pos he]
      apply obs_pure
      exact Nat.le_refl _
    · rw [if_neg he]
      simp only [pure_bind]
      apply obs_any
      intro ⟨Γ, t⟩
      cases t <;> try (rename_i T _; cases T)
      all_goals
        repeat' first
        | exact captureExpr_potential_bound w ha C e
        | (apply obs_pure; simp only [exprPotential, ha]; exact Nat.zero_le _)
        | (with_reducible apply obs_any; intro value)
        | split

open ElabControlProof in
/-- Operand preparation composes hoist-output nonincrease with actual capture.
Only returned expressions are bounded; emitted programs remain separate. -/
theorem pair_output_potentials [FreshNames] (w : ExprWeights) (hz : w.atom = 0)
    (C : Contract)
    (H : RawExpr → ElabM (SProg C × RawExpr)) (a b : RawExpr)
    (ha : Obs (H a) (fun out => exprPotential w out.2 ≤ exprPotential w a))
    (hb : Obs (H b) (fun out => exprPotential w out.2 ≤ exprPotential w b)) :
    Obs (hoistPairWith C H a b)
      (fun out => exprPotential w out.2.1 ≤ exprPotential w a ∧ exprPotential w out.2.2 ≤ exprPotential w b) := by
  unfold hoistPairWith
  refine obs_bind ha ?_
  rintro ⟨P, first⟩ hfirst
  apply obs_any
  intro scope
  apply obs_any
  intro context
  extract_lets powerData finish
  have hf : ∀ out : SProg C × RawExpr, exprPotential w out.2 ≤ exprPotential w first →
      Obs (finish out) (fun out => exprPotential w out.2.1 ≤ exprPotential w a ∧ exprPotential w out.2.2 ≤ exprPotential w b) := by
    rintro ⟨Pc, held⟩ hheld
    simp -zeta only [finish]
    apply obs_any
    intro context
    extract_lets tail
    have ht : ∀ out : SProg C × RawExpr, exprPotential w out.2 ≤ exprPotential w b →
        Obs (tail out) (fun out => exprPotential w out.2.1 ≤ exprPotential w a ∧ exprPotential w out.2.2 ≤ exprPotential w b) := by
      rintro ⟨Q, last⟩ hlast
      apply obs_pure
      exact ⟨Nat.le_trans hheld hfirst, hlast⟩
    clear_value tail
    split
    · exact obs_bind hb ht
    · exact obs_bind (obs_pure (Nat.le_refl _)) ht
  clear_value finish
  split
  · exact obs_bind (captureExpr_potential_bound w hz C first) hf
  · exact obs_bind (captureBefore_potential_bound w hz C first [b]) hf

open ElabControlProof in
/-- Binary preparation preserves potential under either evaluation order,
assuming each operand hoist preserves its own returned-expression potential. -/
theorem binop_output_potential [FreshNames] (w : ExprWeights) (hz : w.atom = 0)
    (C : Contract)
    (H : RawExpr → ElabM (SProg C × RawExpr)) (op : BinOp) (a b : RawExpr)
    (ha : Obs (H a) (fun out => exprPotential w out.2 ≤ exprPotential w a))
    (hb : Obs (H b) (fun out => exprPotential w out.2 ≤ exprPotential w b)) :
    Obs (hoistBinopWith C H op a b)
      (fun out => exprPotential w out.2 ≤ exprPotential w (.binop op a b)) := by
  unfold hoistBinopWith
  extract_lets ltr finish
  split
  · rename_i he
    refine obs_bind (pair_output_potentials w hz C H a b ha hb) ?_
    rintro ⟨P, first, last⟩ ⟨hf, hl⟩
    simp only [finish, he, ↓reduceIte]
    apply obs_pure
    simp only at hf hl
    simp only [exprPotential]
    omega
  · rename_i he
    refine obs_bind (pair_output_potentials w hz C H b a hb ha) ?_
    rintro ⟨P, first, last⟩ ⟨hf, hl⟩
    simp only [finish, he]
    apply obs_pure
    simp only at hf hl
    simp only [Bool.false_eq_true, ↓reduceIte, exprPotential]
    omega


/-- The statement slice of a joint budget: expression reserves may pay for
source loops generated by hoisting. The structural coordinate still separates
zero-reserve children. This alone is not a rank for the whole elaborator knot. -/
def statementBudgetRank (w : ExprWeights) (C : Contract) (sc : ElabScope)
    (s : RawStmt) : (Nat × Nat × Nat) × Nat × Nat :=
  (sc.callRank C,
    ElabLoopMeasure.stmtCount s + exprPotentials w (s.flatMapDeep RawStmt.exprs),
    CalleeKernel.stmtWeight s)

/-- Transport the exact statement-child export to the additive budget. Loop
count and potential are combined only after using potential nonincrease;
lexicographic descent alone would not justify adding those coordinates. -/
theorem statementBudgetRank_child (w : ExprWeights) (C : Contract)
    {sc sc' : ElabScope} {s child : RawStmt} {b : List RawStmt}
    (hs : sc'.callRank C = sc.callRank C ∨
      WellFoundedRelation.rel (sc'.callRank C) (sc.callRank C))
    (hb : b ∈ s.blocks) (hc : child ∈ b) :
    WellFoundedRelation.rel (statementBudgetRank w C sc' child)
      (statementBudgetRank w C sc s) := by
  have hp := statement_child_potential_le w hb hc
  have hd := statementRank_child w C hs hb hc
  unfold statementRank at hd
  unfold statementBudgetRank
  rcases Prod.lex_def.mp hd with hscope | ⟨hscope, hsyntax⟩
  · exact Prod.Lex.left _ _ hscope
  · dsimp only at hscope hsyntax
    rw [hscope]
    apply Prod.Lex.right
    rcases Prod.lex_def.mp hsyntax with hcount | ⟨hcount, hpotential⟩
    · exact Prod.Lex.left _ _ (Nat.add_lt_add_of_lt_of_le hcount hp)
    · dsimp only at hcount hpotential
      rw [hcount]
      rcases Prod.lex_def.mp hpotential with hpot | ⟨hpot, hweight⟩
      · exact Prod.Lex.left _ _ (Nat.add_lt_add_left hpot _)
      · dsimp only at hpot hweight
        rw [hpot]
        exact Prod.Lex.right _ hweight

/-- A bound for the fixed checked-power template after operand capture.
It is independent of the source power reserve, so that reserve can pay for
this body without forcing arithmetic or ternary reserves to vanish. -/
def powerBodyPotentialBudget (w : ExprWeights) : Nat :=
  max w.unary (w.call bytesLitName) + w.atom + w.binary .le + w.binary .eqB +
    w.binary .lt + w.binary .mul + w.binary .add + w.ternary

/-- Captured atoms bound the exact power template for arbitrary weights.
The panic literal stays abstract; no encoded-byte enumeration is needed. -/
theorem powerBody_potential_le_budget (w : ExprWeights) (a b : RawExpr)
    (ss : List RawStmt) (ha : ElabCaptureProof.CaptureAtom a)
    (hb : ElabCaptureProof.CaptureAtom b) (hbody : ElabAgree.PowerBody a b ss) :
    exprPotentials w (ss.flatMap (RawStmt.flatMapDeep RawStmt.exprs)) ≤
      powerBodyPotentialBudget w := by
  have ea := captureAtom_potential_le w a ha
  have eb := captureAtom_potential_le w b hb
  have ep := bytesLit_potential_le w ((Semantics.encodePanic 0x11).map UInt8.toNat)
  cases hbody
  simp only [List.flatMap_cons, List.flatMap_nil, RawStmt.flatMapDeep,
    RawStmt.exprs, RawLoopSpec.exprs, Option.toList, List.nil_append,
    List.cons_append, List.append_nil, exprPotentials]
  generalize exprPotential w (.bytesLit ((Semantics.encodePanic 0x11).map UInt8.toNat)) =
    panicPotential at ep ⊢
  simp only [exprPotential, powerBodyPotentialBudget, Nat.max_le]
  repeat' apply And.intro
  all_goals omega

/-- A sufficient reserve for the generated power body, including its loop.
All other reserves remain arbitrary; this bounds the body, not its preludes. -/
theorem powerBody_budget_lt_of_atoms (w : ExprWeights)
    (reserve : 1 + powerBodyPotentialBudget w < w.binary .pow)
    (a b : RawExpr) (ss : List RawStmt) (ha : ElabCaptureProof.CaptureAtom a)
    (hb : ElabCaptureProof.CaptureAtom b) (hbody : ElabAgree.PowerBody a b ss) :
    ElabLoopMeasure.listCount ss +
      exprPotentials w (ss.flatMap (RawStmt.flatMapDeep RawStmt.exprs)) <
      exprPotential w (.binop .pow a b) := by
  have hp := powerBody_potential_le_budget w a b ss ha hb hbody
  have hc := hbody.loopCount
  simp only [exprPotential]
  omega

/-- Actual successful operand capture supplies the atom bounds in either
production evaluation order. No zero-reserve restriction is imposed. The
separate capture prelude remains outside this generated-body obligation. -/
theorem powerBody_budget_lt_of_capture_general [FreshNames] (w : ExprWeights)
    (reserve : 1 + powerBodyPotentialBudget w < w.binary .pow)
    (C : Contract) (rc : ElabRec C) (sc : ElabScope) (a b : RawExpr)
    (captured : SProg C × List RawExpr) (first last : RawExpr) (ss : List RawStmt)
    (hout : ElabAgree.Out sc (eagerArgsWith C rc.hoist
      (if C.evalOrder.binaryLeftToRight then [a, b] else [b, a]) false
      [some .uint, some .uint]) captured)
    (hpair : captured.2 = [first, last])
    (hbody : let operands := if C.evalOrder.binaryLeftToRight then (first, last) else (last, first)
      ElabAgree.PowerBody operands.1 operands.2 ss) :
    ElabLoopMeasure.listCount ss +
      exprPotentials w (ss.flatMap (RawStmt.flatMapDeep RawStmt.exprs)) <
      exprPotential w (.binop .pow a b) := by
  obtain ⟨st, m, st', m', hrun⟩ := hout
  have atoms : ∃ x y, captured.2 = [x, y] ∧
      ElabCaptureProof.CaptureAtom x ∧ ElabCaptureProof.CaptureAtom y := by
    split at hrun
    · exact ElabCaptureProof.eagerArgs_pair_captureAtoms C rc.hoist a b .uint .uint
        sc st st' m m' captured hrun
    · exact ElabCaptureProof.eagerArgs_pair_captureAtoms C rc.hoist b a .uint .uint
        sc st st' m m' captured hrun
  obtain ⟨x, y, hxy, hx, hy⟩ := atoms
  rw [hpair] at hxy
  simp only [List.cons.injEq, and_true] at hxy
  obtain ⟨rfl, rfl⟩ := hxy
  dsimp only at hbody
  split at hbody
  · have hp := powerBody_potential_le_budget w first last ss hx hy hbody
    have hc := hbody.loopCount
    simp only [exprPotential]
    omega
  · have hp := powerBody_potential_le_budget w last first ss hy hx hbody
    have hc := hbody.loopCount
    simp only [exprPotential]
    omega

/-- A positive source-loop reserve can pay for expressions introduced by
lowering. Existing statement ranks and their exact child export are unchanged. -/
def statementLoopBudgetRank (loopCost : Nat) (w : ExprWeights) (C : Contract)
    (sc : ElabScope) (s : RawStmt) : (Nat × Nat × Nat) × Nat × Nat :=
  (sc.callRank C,
    loopCost * ElabLoopMeasure.stmtCount s +
      exprPotentials w (s.flatMapDeep RawStmt.exprs),
    CalleeKernel.stmtWeight s)

/-- Increasing the loop reserve preserves descent for every raw child block,
including zero expression reserves. Positivity is needed only for loop descent. -/
theorem statementLoopBudgetRank_child (loopCost : Nat) (hloop : 0 < loopCost)
    (w : ExprWeights) (C : Contract) {sc sc' : ElabScope}
    {s child : RawStmt} {b : List RawStmt}
    (hs : sc'.callRank C = sc.callRank C ∨
      WellFoundedRelation.rel (sc'.callRank C) (sc.callRank C))
    (hb : b ∈ s.blocks) (hc : child ∈ b) :
    WellFoundedRelation.rel (statementLoopBudgetRank loopCost w C sc' child)
      (statementLoopBudgetRank loopCost w C sc s) := by
  have hp := statement_child_potential_le w hb hc
  have hd := statementRank_child w C hs hb hc
  unfold statementRank at hd
  unfold statementLoopBudgetRank
  rcases Prod.lex_def.mp hd with hscope | ⟨hscope, hsyntax⟩
  · exact Prod.Lex.left _ _ hscope
  · dsimp only at hscope hsyntax
    rw [hscope]
    apply Prod.Lex.right
    rcases Prod.lex_def.mp hsyntax with hcount | ⟨hcount, hpotential⟩
    · exact Prod.Lex.left _ _ (Nat.add_lt_add_of_lt_of_le
        (Nat.mul_lt_mul_of_pos_left hcount hloop) hp)
    · dsimp only at hcount hpotential
      rw [hcount]
      rcases Prod.lex_def.mp hpotential with hpot | ⟨hpot, hweight⟩
      · exact Prod.Lex.left _ _ (Nat.add_lt_add_left hpot _)
      · dsimp only at hpot hweight
        rw [hpot]
        exact Prod.Lex.right _ hweight

/-- A member inherits the list budget for any source-loop cost, including zero. -/
theorem stmt_loopBudget_le_list (loopCost : Nat) (w : ExprWeights)
    (ss : List RawStmt) (s : RawStmt) (hs : s ∈ ss) :
    loopCost * ElabLoopMeasure.stmtCount s +
      exprPotentials w (s.flatMapDeep RawStmt.exprs) ≤
    loopCost * ElabLoopMeasure.listCount ss +
      exprPotentials w (ss.flatMap (RawStmt.flatMapDeep RawStmt.exprs)) := by
  have count := Nat.mul_le_mul_left loopCost (ElabV2.mem_le hs).1
  have exprs := potentials_le w (s.flatMapDeep RawStmt.exprs)
    (exprPotentials w (ss.flatMap (RawStmt.flatMapDeep RawStmt.exprs)))
    (fun e he => argument_le w (List.mem_flatMap.mpr ⟨s, hs, he⟩))
  exact Nat.add_le_add count exprs

/-- Actual operand capture supplies the atom invariant in both evaluation
orders. This bounds precisely the generated body; capture preludes stay separate. -/
theorem powerBody_loopBudget_lt_of_capture [FreshNames] (loopCost : Nat)
    (w : ExprWeights)
    (reserve : loopCost + powerBodyPotentialBudget w < w.binary .pow)
    (C : Contract) (rc : ElabRec C) (sc : ElabScope) (a b : RawExpr)
    (captured : SProg C × List RawExpr) (first last : RawExpr) (ss : List RawStmt)
    (hout : ElabAgree.Out sc (eagerArgsWith C rc.hoist
      (if C.evalOrder.binaryLeftToRight then [a, b] else [b, a]) false
      [some .uint, some .uint]) captured)
    (hpair : captured.2 = [first, last])
    (hbody : let operands := if C.evalOrder.binaryLeftToRight then (first, last) else (last, first)
      ElabAgree.PowerBody operands.1 operands.2 ss) :
    loopCost * ElabLoopMeasure.listCount ss +
      exprPotentials w (ss.flatMap (RawStmt.flatMapDeep RawStmt.exprs)) <
      exprPotential w (.binop .pow a b) := by
  obtain ⟨st, m, st', m', hrun⟩ := hout
  have atoms : ∃ x y, captured.2 = [x, y] ∧
      ElabCaptureProof.CaptureAtom x ∧ ElabCaptureProof.CaptureAtom y := by
    split at hrun
    · exact ElabCaptureProof.eagerArgs_pair_captureAtoms C rc.hoist a b .uint .uint
        sc st st' m m' captured hrun
    · exact ElabCaptureProof.eagerArgs_pair_captureAtoms C rc.hoist b a .uint .uint
        sc st st' m m' captured hrun
  obtain ⟨x, y, hxy, hx, hy⟩ := atoms
  rw [hpair] at hxy
  simp only [List.cons.injEq, and_true] at hxy
  obtain ⟨rfl, rfl⟩ := hxy
  dsimp only at hbody
  split at hbody <;>
    have hp := powerBody_potential_le_budget w _ _ ss (by assumption) (by assumption) hbody
  all_goals rw [hbody.loopCount, Nat.mul_one]; simp only [exprPotential]; omega

/-- The slice body pays up to two weighted loop units, for both successful
opening forms. These are the retained zero-operation reserve assumptions;
view expressions may still carry arbitrary potential. Prelude bounds are separate. -/
theorem sliceCopyBody_loopBudget_lt [FreshNames] (loopCost : Nat) (w : ExprWeights)
    (ha : w.atom = 0) (hu : w.unary = 0) (hsub : w.binary .sub = 0)
    (hlt : w.binary .lt = 0) (had : w.binary .add = 0)
    (reserve : loopCost * 2 < w.call "#sliceCopy")
    (t : String) (view : RawExpr) (v : SliceView) (pre : List RawStmt)
    (hopen : inlineSliceOpen t view = .ok (v, pre))
    (T : RawTy) (L j r : String) (E : Ty) (ws : List (String × Nat))
    (sc : ElabScope) (st st' : ECtx × Nat) (m m' : CallMemo) (copy : List RawStmt)
    (hcopy : (((sliceElementCopy E ws (.index (.name v.base) (sliceAdd v.off (.name j)))
      (.index (.name r) (.name j))).run sc).run st).run m = .ok ((copy, st'), m')) :
    loopCost * ElabLoopMeasure.listCount (ElabAgree.sliceCopyBody v T L j r copy) +
      exprPotentials w ((ElabAgree.sliceCopyBody v T L j r copy).flatMap
        (RawStmt.flatMapDeep RawStmt.exprs)) < exprPotential w (.call "#sliceCopy" [view]) := by
  obtain ⟨count, _⟩ := ElabAgree.sliceCopyBody_measure_of_copy sc v T L j r E ws copy
    ⟨st, m, st', m', hcopy⟩
  have weightedCount := Nat.mul_le_mul_left loopCost count
  have keep := sliceCopyBody_potential_of_copy w ha hu hlt had v T L j r E ws
    sc st st' m m' copy hcopy
  have bound : max (exprPotential w v.len) (exprPotential w v.off) ≤ exprPotential w view := by
    rcases ElabCallHeight.inlineSliceOpen_cases t view v pre hopen with ⟨rfl, _⟩ | ⟨b, i, k, rfl⟩
    · have hlen := sliceSub_potential_max w ha hsub v.fin v.off
      simp only [SliceView.len, hlen, exprPotential, exprPotentials, ha, Nat.max_zero,
        Nat.zero_max]
      omega
    · obtain ⟨off, _, len⟩ := inlineSliceOpen_raw_potential_zero w ha hu hsub t b i k v pre hopen
      simp [off, len]
  simp only [exprPotential, exprPotentials, Nat.max_zero]
  omega

/-- Include named statement-call wrappers among their expression roots.
Taking a maximum charges arguments once and does not combine unrelated siblings. -/
def statementCallExprs (s : RawStmt) : List RawExpr :=
  match s with
  | .call (.name f) args => .call f args :: s.exprs
  | _ => s.exprs

/-- The weighted statement component with local named-call root credit.
This does not yet rank every entry of the elaborator knot. -/
def statementCallBudgetRank (loopCost : Nat) (w : ExprWeights) (C : Contract)
    (sc : ElabScope) (s : RawStmt) : (Nat × Nat × Nat) × Nat × Nat :=
  (sc.callRank C, loopCost * ElabLoopMeasure.stmtCount s +
    exprPotentials w (s.flatMapDeep statementCallExprs), CalleeKernel.stmtWeight s)

/-- The augmented roots preserve every child descent, even at loop cost zero. -/
theorem statementCallBudgetRank_child (loopCost : Nat) (w : ExprWeights)
    (C : Contract) {sc sc' : ElabScope} {s child : RawStmt} {b : List RawStmt}
    (hs : sc'.callRank C = sc.callRank C ∨
      WellFoundedRelation.rel (sc'.callRank C) (sc.callRank C))
    (hb : b ∈ s.blocks) (hc : child ∈ b) :
    WellFoundedRelation.rel (statementCallBudgetRank loopCost w C sc' child)
      (statementCallBudgetRank loopCost w C sc s) := by
  have hp : exprPotentials w (child.flatMapDeep statementCallExprs) ≤
      exprPotentials w (s.flatMapDeep statementCallExprs) := by
    apply potentials_le
    intro e he
    apply argument_le
    rw [RawStmt.flatMapDeep_eq]
    exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr
      ⟨b, hb, List.mem_flatMap.mpr ⟨child, hc, he⟩⟩))
  have hm := ElabV2.mem_le hc
  have hb' := ElabV2.block_le hb
  have count := Nat.mul_le_mul_left loopCost (Nat.le_trans hm.1 hb'.1)
  have budget := Nat.add_le_add count hp
  unfold statementCallBudgetRank
  rcases hs with hs | hs
  · rw [hs]
    apply Prod.Lex.right
    rcases Nat.lt_or_eq_of_le budget with hbudget | hbudget
    · exact Prod.Lex.left _ _ hbudget
    · rw [hbudget]
      exact Prod.Lex.right _ (Nat.lt_of_le_of_lt hm.2.2 hb'.2.2)
  · exact Prod.Lex.left _ _ hs

/-- Every actual array-literal allocation or indexed write fits below the
source call's potential when its reserve pays for the introduced index target.
No positivity is imposed on the other weights or on the loop cost. -/
theorem arrayWritten_callBudget_lt (loopCost : Nat) (w : ExprWeights)
    (reserve : w.unary + w.atom < w.call "#array") (C : Contract)
    (sc : ElabScope) (T : RawTy) (args : List RawExpr) (x : String)
    (s : RawStmt)
    (hs : s ∈ .declMemory (.fixed T args.length) x none ::
      args.zipIdx.map (fun (a, i) => RawStmt.assign (.index (.name x) (.num i)) a)) :
    (statementCallBudgetRank loopCost w C sc s).2.1 <
      exprPotential w (.call "#array" args) := by
  simp only [List.mem_cons, List.mem_map] at hs
  rcases hs with rfl | ⟨⟨a, i⟩, hi, rfl⟩
  · simp [statementCallBudgetRank, ElabLoopMeasure.stmtCount,
      RawStmt.flatMapDeep, statementCallExprs, RawStmt.exprs, exprPotentials,
      exprPotential] <;> omega
  · have ha := argument_le w (List.fst_mem_of_mem_zipIdx hi)
    change exprPotential w a ≤ exprPotentials w args at ha
    simp [statementCallBudgetRank, ElabLoopMeasure.stmtCount,
      RawStmt.flatMapDeep, statementCallExprs, RawStmt.exprs, exprPotentials,
      exprPotential] <;> omega

/-- The dynamic bytes allocation and every literal write have the same fixed
unary budget, including the first callback for an empty recognized literal.
Recognition is supplied by the actual-arm consumer, not assumed for other calls. -/
theorem bytesWritten_callBudget_lt (loopCost : Nat) (w : ExprWeights)
    (f : String) (reserve : w.unary + w.atom < w.call f) (C : Contract)
    (sc : ElabScope) (args : List RawExpr) (bs : List Nat) (x : String)
    (s : RawStmt)
    (hs : s ∈ .declMemory (.named "bytes") x
        (some (.newArr (.named "bytes") (.num bs.length))) ::
      bs.zipIdx.map (fun (b, i) => RawStmt.assign (.index (.name x) (.num i)) (.num b))) :
    (statementCallBudgetRank loopCost w C sc s).2.1 <
      exprPotential w (.call f args) := by
  simp only [List.mem_cons, List.mem_map] at hs
  rcases hs with rfl | ⟨⟨b, i⟩, _, rfl⟩ <;>
    simp [statementCallBudgetRank, ElabLoopMeasure.stmtCount,
      RawStmt.flatMapDeep, statementCallExprs, RawStmt.exprs, exprPotentials,
      exprPotential] <;> omega

/-- Each selected short-circuit statement fits below its source operator once
the operator reserve pays the generated test and the left output is bounded.
The output invariant is explicit; it is not inferred from callback success. -/
theorem shortCircuitWritten_callBudget_lt (loopCost : Nat) (w : ExprWeights)
    (op : BinOp) (reserve : w.unary + w.atom < w.binary op)
    (C : Contract) (sc : ElabScope) (a captured b : RawExpr) (x : String)
    (hcaptured : exprPotential w captured ≤ exprPotential w a) (s : RawStmt)
    (hs : s ∈ [RawStmt.decl (.named "bool") x (some captured),
      .ite (if op == .and then .name x else .unop .not (.name x))
        [.assign (.name x) b] []]) :
    (statementCallBudgetRank loopCost w C sc s).2.1 <
      exprPotential w (.binop op a b) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · simp [statementCallBudgetRank, ElabLoopMeasure.stmtCount,
      RawStmt.flatMapDeep, statementCallExprs, RawStmt.exprs,
      exprPotentials, exprPotential] <;> omega
  · by_cases hop : op == .and <;>
      simp [hop, statementCallBudgetRank, ElabLoopMeasure.stmtCount,
        ElabLoopMeasure.listCount, RawStmt.flatMapDeep, statementCallExprs,
        RawStmt.exprs, exprPotentials, exprPotential] <;> omega


/-- The IR struct prepass requests one declaration for each original argument.
Both primitive and reference declarations fit below the source constructor. -/
theorem structInput_callBudget_lt (loopCost : Nat) (w : ExprWeights)
    (f : String) (reserve : 0 < w.call f) (C : Contract) (sc : ElabScope)
    (args : List RawExpr) (a : RawExpr) (ha : a ∈ args) (T : RawTy) (x : String)
    (s : RawStmt) (hs : s = .decl T x (some a) ∨ s = .declMemory T x (some a)) :
    (statementCallBudgetRank loopCost w C sc s).2.1 <
      exprPotential w (.call f args) := by
  have harg := argument_le w ha
  rcases hs with rfl | rfl <;>
    simp [statementCallBudgetRank, ElabLoopMeasure.stmtCount,
      RawStmt.flatMapDeep, statementCallExprs, RawStmt.exprs,
      exprPotentials, exprPotential] <;> omega

/-- The final struct allocation and field writes fit below their constructor.
This covers any field metadata and does not assume the field/value lengths agree. -/
theorem structWritten_callBudget_lt {α : Type} (loopCost : Nat) (w : ExprWeights)
    (f : String) (reserve : w.unary + w.atom < w.call f) (C : Contract)
    (sc : ElabScope) (flds : List (String × α)) (args : List RawExpr) (x : String)
    (s : RawStmt)
    (hs : s ∈ .declMemory (.named f) x none ::
      (flds.zip args).map (fun ((g, _), a) => RawStmt.assign (.field (.name x) g) a)) :
    (statementCallBudgetRank loopCost w C sc s).2.1 <
      exprPotential w (.call f args) := by
  simp only [List.mem_cons, List.mem_map] at hs
  rcases hs with rfl | ⟨⟨⟨g, ty⟩, a⟩, hi, rfl⟩
  · simp [statementCallBudgetRank, ElabLoopMeasure.stmtCount,
      RawStmt.flatMapDeep, statementCallExprs, RawStmt.exprs,
      exprPotentials, exprPotential] <;> omega
  · have ha := argument_le w (List.of_mem_zip hi).2
    simp [statementCallBudgetRank, ElabLoopMeasure.stmtCount,
      RawStmt.flatMapDeep, statementCallExprs, RawStmt.exprs,
      exprPotentials, exprPotential] <;> omega


/-- Requirement wrappers reserve one ternary step for their generated branch.
The earlier call-root extractor remains unchanged. -/
def requirementExprs (s : RawStmt) : List RawExpr :=
  match s with
  | .requireReason c m => .ternary c m m :: statementCallExprs s
  | .requireMsg c _ => .ternary c (.bool true) (.bool false) :: statementCallExprs s
  | _ => statementCallExprs s

/-- An additive statement component for requirement helper re-entry.
This is not yet a measure for all entries of the elaborator knot. -/
def requirementRank (loopCost : Nat) (w : ExprWeights) (C : Contract)
    (sc : ElabScope) (s : RawStmt) : (Nat × Nat × Nat) × Nat × Nat :=
  (sc.callRank C, loopCost * ElabLoopMeasure.stmtCount s +
    exprPotentials w (s.flatMapDeep requirementExprs), CalleeKernel.stmtWeight s)

/-- Deep requirement credit preserves every block-child descent, including
zero loop cost and zero expression reserves. -/
theorem requirementRank_child (loopCost : Nat) (w : ExprWeights)
    (C : Contract) {sc sc' : ElabScope} {s child : RawStmt} {b : List RawStmt}
    (hs : sc'.callRank C = sc.callRank C ∨
      WellFoundedRelation.rel (sc'.callRank C) (sc.callRank C))
    (hb : b ∈ s.blocks) (hc : child ∈ b) :
    WellFoundedRelation.rel (requirementRank loopCost w C sc' child)
      (requirementRank loopCost w C sc s) := by
  have hp : exprPotentials w (child.flatMapDeep requirementExprs) ≤
      exprPotentials w (s.flatMapDeep requirementExprs) := by
    apply potentials_le
    intro e he
    apply argument_le
    rw [RawStmt.flatMapDeep_eq]
    exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr
      ⟨b, hb, List.mem_flatMap.mpr ⟨child, hc, he⟩⟩))
  have hm := ElabV2.mem_le hc
  have hb' := ElabV2.block_le hb
  have count := Nat.mul_le_mul_left loopCost (Nat.le_trans hm.1 hb'.1)
  have budget := Nat.add_le_add count hp
  unfold requirementRank
  rcases hs with hs | hs
  · rw [hs]
    apply Prod.Lex.right
    rcases Nat.lt_or_eq_of_le budget with hbudget | hbudget
    · exact Prod.Lex.left _ _ hbudget
    · rw [hbudget]
      exact Prod.Lex.right _ (Nat.lt_of_le_of_lt hm.2.2 hb'.2.2)
  · exact Prod.Lex.left _ _ hs

/-- The exact reason-preserving requirement rewrite consumes its reserve.
This compares the helper's input, not an earlier preprocessed knot input. -/
theorem requirementRank_reason (loopCost : Nat) (w : ExprWeights)
    (reserve : 0 < w.ternary) (C : Contract) (sc : ElabScope) (c m : RawExpr) :
    WellFoundedRelation.rel
      (requirementRank loopCost w C sc (.ite c [] [.revertReason m]))
      (requirementRank loopCost w C sc (.requireReason c m)) := by
  apply Prod.Lex.right
  apply Prod.Lex.left
  change (_ : Nat) < _
  simp [requirementRank, requirementExprs, statementCallExprs,
    ElabLoopMeasure.stmtCount, ElabLoopMeasure.listCount,
    RawStmt.flatMapDeep, RawStmt.exprs, exprPotentials, exprPotential] <;> omega

/-- Both frame-sensitive message rewrites consume the same requirement reserve.
No choice of frame flags is excluded. -/
theorem requirementRank_message (loopCost : Nat) (w : ExprWeights)
    (reserve : 0 < w.ternary) (C : Contract) (sc : ElabScope)
    (c : RawExpr) (m : String) (s : RawStmt)
    (hs : s = .ite c [] [.revertMsg m] ∨ s = .require c) :
    WellFoundedRelation.rel (requirementRank loopCost w C sc s)
      (requirementRank loopCost w C sc (.requireMsg c m)) := by
  apply Prod.Lex.right
  apply Prod.Lex.left
  change (_ : Nat) < _
  rcases hs with rfl | rfl <;>
    simp [requirementRank, requirementExprs, statementCallExprs,
      ElabLoopMeasure.stmtCount, ElabLoopMeasure.listCount,
      RawStmt.flatMapDeep, RawStmt.exprs, exprPotentials, exprPotential] <;> omega


/-- A successful signed wrapping-add rewrite pays for both possible word
operators and its casts. Literal sign changes and arbitrary weights are retained. -/
theorem narrowWrapNode_addW_potential [FreshNames] (w : ExprWeights)
    (C : Contract) (unc : Bool) (Γ : ECtx) (a b out : RawExpr) (n : Nat)
    (typed : intTyOf C Γ (.binop .addW a b) = some (.int, n))
    (success : narrowWrapNode C unc Γ (.binop .addW a b) = .ok out) :
    exprPotential w out ≤ w.call (tyName .int n) +
      max (w.binary .addW) (w.binary .subW) + w.call "uint" + w.atom +
      max (exprPotential w a) (exprPotential w b) := by
  have bound : ElabNarrowBounds.Obs (narrowWrapNode C unc Γ (.binop .addW a b))
      (fun result => exprPotential w result ≤ w.call (tyName .int n) +
        max (w.binary .addW) (w.binary .subW) + w.call "uint" + w.atom +
        max (exprPotential w a) (exprPotential w b)) := by
    unfold narrowWrapNode
    rw [typed]
    dsimp only
    simp only [Bool.and_eq_true, beq_iff_eq, reduceCtorEq, and_false,
      Bool.false_eq_true, Bool.true_eq_false, ite_false, ite_true, pure_bind]
    repeat' first
      | split
      | contradiction
      | (with_reducible apply ElabNarrowBounds.obs_pure
         simp only [exprPotential, exprPotentials, Nat.max_zero]
         omega)
      | (with_reducible apply ElabNarrowBounds.obs_any; intro value)
  exact bound out success

/-- A successful signed wrapping-subtraction rewrite pays for both possible word
operators and its casts. Literal sign changes and arbitrary weights are retained. -/
theorem narrowWrapNode_subW_potential [FreshNames] (w : ExprWeights)
    (C : Contract) (unc : Bool) (Γ : ECtx) (a b out : RawExpr) (n : Nat)
    (typed : intTyOf C Γ (.binop .subW a b) = some (.int, n))
    (success : narrowWrapNode C unc Γ (.binop .subW a b) = .ok out) :
    exprPotential w out ≤ w.call (tyName .int n) +
      max (w.binary .addW) (w.binary .subW) + w.call "uint" + w.atom +
      max (exprPotential w a) (exprPotential w b) := by
  have bound : ElabNarrowBounds.Obs (narrowWrapNode C unc Γ (.binop .subW a b))
      (fun result => exprPotential w result ≤ w.call (tyName .int n) +
        max (w.binary .addW) (w.binary .subW) + w.call "uint" + w.atom +
        max (exprPotential w a) (exprPotential w b)) := by
    unfold narrowWrapNode
    rw [typed]
    dsimp only
    simp only [Bool.and_eq_true, beq_iff_eq, reduceCtorEq, and_false,
      Bool.false_eq_true, Bool.true_eq_false, ite_false, ite_true, pure_bind]
    repeat' first
      | split
      | contradiction
      | (with_reducible apply ElabNarrowBounds.obs_pure
         simp only [exprPotential, exprPotentials, Nat.max_zero]
         omega)
      | (with_reducible apply ElabNarrowBounds.obs_any; intro value)
  exact bound out success

/-- Tuple targets and RHS receive separate credit so a large target cannot
mask the ternary RHS decrease. Other roots retain requirement/call credit. -/
def tupleRootBudget (w : ExprWeights) : RawStmt → Nat
  | .tupleAssign ts rhs => exprPotentials w (ts.filterMap id) + exprPotential w rhs
  | s => exprPotentials w (requirementExprs s)

/-- The maximum local budget over every statement block, with no pruning. -/
def tupleDeepBudget (w : ExprWeights) (s : RawStmt) : Nat :=
  (s.flatMapDeep fun t => [tupleRootBudget w t]).foldr max 0

private theorem budgetMax_le (xs : List Nat) (n : Nat)
    (h : ∀ x ∈ xs, x ≤ n) : xs.foldr max 0 ≤ n := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have hx := h x (List.mem_cons_self ..)
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.foldr_cons]
    omega

private theorem le_budgetMax {x : Nat} {xs : List Nat}
    (h : x ∈ xs) : x ≤ xs.foldr max 0 := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    simp only [List.mem_cons] at h
    simp only [List.foldr_cons]
    rcases h with rfl | h
    · omega
    · have := ih h; omega

/-- A tuple-aware component, still not an all-entry knot measure. -/
def tupleBudgetRank (loopCost : Nat) (w : ExprWeights) (C : Contract)
    (sc : ElabScope) (s : RawStmt) : (Nat × Nat × Nat) × Nat × Nat :=
  (sc.callRank C, loopCost * ElabLoopMeasure.stmtCount s + tupleDeepBudget w s,
    CalleeKernel.stmtWeight s)

/-- Every block child decreases, even with zero reserves and zero loop cost. -/
theorem tupleBudgetRank_child (loopCost : Nat) (w : ExprWeights)
    (C : Contract) {sc sc' : ElabScope} {s child : RawStmt} {b : List RawStmt}
    (hs : sc'.callRank C = sc.callRank C ∨
      WellFoundedRelation.rel (sc'.callRank C) (sc.callRank C))
    (hb : b ∈ s.blocks) (hc : child ∈ b) :
    WellFoundedRelation.rel (tupleBudgetRank loopCost w C sc' child)
      (tupleBudgetRank loopCost w C sc s) := by
  have hp : tupleDeepBudget w child ≤ tupleDeepBudget w s := by
    apply budgetMax_le
    intro n hn
    apply le_budgetMax
    rw [RawStmt.flatMapDeep_eq]
    exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr
      ⟨b, hb, List.mem_flatMap.mpr ⟨child, hc, hn⟩⟩))
  have hm := ElabV2.mem_le hc
  have hb' := ElabV2.block_le hb
  have count := Nat.mul_le_mul_left loopCost (Nat.le_trans hm.1 hb'.1)
  have budget := Nat.add_le_add count hp
  unfold tupleBudgetRank
  rcases hs with hs | hs
  · rw [hs]
    apply Prod.Lex.right
    rcases Nat.lt_or_eq_of_le budget with hbudget | hbudget
    · exact Prod.Lex.left _ _ hbudget
    · rw [hbudget]
      exact Prod.Lex.right _ (Nat.lt_of_le_of_lt hm.2.2 hb'.2.2)
  · exact Prod.Lex.left _ _ hs

/-- The exact ternary tuple helper output is smaller regardless of target
potential. Original-entry preprocessing and other tuple arms remain separate. -/
theorem tupleBudgetRank_ternary (loopCost : Nat) (w : ExprWeights)
    (reserve : 0 < w.ternary) (C : Contract) (sc : ElabScope)
    (ts : List (Option RawExpr)) (c a b : RawExpr) :
    WellFoundedRelation.rel
      (tupleBudgetRank loopCost w C sc (.ite c [.tupleAssign ts a] [.tupleAssign ts b]))
      (tupleBudgetRank loopCost w C sc (.tupleAssign ts (.ternary c a b))) := by
  apply Prod.Lex.right
  apply Prod.Lex.left
  change (_ : Nat) < _
  simp [tupleBudgetRank, tupleDeepBudget, tupleRootBudget, requirementExprs,
    statementCallExprs, ElabLoopMeasure.stmtCount, ElabLoopMeasure.listCount,
    RawStmt.flatMapDeep, RawStmt.exprs, exprPotentials, exprPotential] <;> omega

/-- Compound statement roots retain their operator reserve; all earlier tuple,
requirement and named-call root conventions remain available unchanged. -/
def compoundRootBudget (w : ExprWeights) : RawStmt → Nat
  | .opAssign op a b => exprPotential w (.opAssign op a b)
  | s => tupleRootBudget w s

/-- The compound-aware maximum still traverses every source block. -/
def compoundDeepBudget (w : ExprWeights) (s : RawStmt) : Nat :=
  (s.flatMapDeep fun t => [compoundRootBudget w t]).foldr max 0

/-- A statement component for compound helper re-entry, not an all-entry rank. -/
def compoundBudgetRank (loopCost : Nat) (w : ExprWeights) (C : Contract)
    (sc : ElabScope) (s : RawStmt) : (Nat × Nat × Nat) × Nat × Nat :=
  (sc.callRank C, loopCost * ElabLoopMeasure.stmtCount s + compoundDeepBudget w s,
    CalleeKernel.stmtWeight s)

/-- Every block child decreases, with arbitrary weights and zero reserves allowed. -/
theorem compoundBudgetRank_child (loopCost : Nat) (w : ExprWeights)
    (C : Contract) {sc sc' : ElabScope} {s child : RawStmt} {b : List RawStmt}
    (hs : sc'.callRank C = sc.callRank C ∨
      WellFoundedRelation.rel (sc'.callRank C) (sc.callRank C))
    (hb : b ∈ s.blocks) (hc : child ∈ b) :
    WellFoundedRelation.rel (compoundBudgetRank loopCost w C sc' child)
      (compoundBudgetRank loopCost w C sc s) := by
  have hp : compoundDeepBudget w child ≤ compoundDeepBudget w s := by
    apply budgetMax_le
    intro n hn
    apply le_budgetMax
    rw [RawStmt.flatMapDeep_eq]
    exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr
      ⟨b, hb, List.mem_flatMap.mpr ⟨child, hc, hn⟩⟩))
  have hm := ElabV2.mem_le hc
  have hb' := ElabV2.block_le hb
  have count := Nat.mul_le_mul_left loopCost (Nat.le_trans hm.1 hb'.1)
  have budget := Nat.add_le_add count hp
  unfold compoundBudgetRank
  rcases hs with hs | hs
  · rw [hs]
    apply Prod.Lex.right
    rcases Nat.lt_or_eq_of_le budget with hbudget | hbudget
    · exact Prod.Lex.left _ _ hbudget
    · rw [hbudget]
      exact Prod.Lex.right _ (Nat.lt_of_le_of_lt hm.2.2 hb'.2.2)
  · exact Prod.Lex.left _ _ hs

/-- The retained finite reserve witness, now named for concrete signed re-entry.
Other actual-call and preprocessing obligations are not claimed for these weights. -/
def signedCompoundWeights : ExprWeights where
  atom := 0
  unary := 0
  binary := fun op => if op == .pow then 10 else if op == .and || op == .or then 1 else 0
  ternary := 1
  assignment := 1
  compound := fun _ => 13
  call := fun _ => 6
  named := 0
  tuple := 0

/-- Both successful signed wrapping helper rewrites strictly decrease with the
concrete reserves, without an assumed bound on the resulting expression. -/
theorem compoundBudgetRank_signed [FreshNames] (loopCost : Nat) (C : Contract)
    (sc : ElabScope) (Γ : ECtx) (op : BinOp) (a b out : RawExpr) (n : Nat)
    (hop : op = .addW ∨ op = .subW)
    (typed : intTyOf C Γ (.binop op a b) = some (.int, n))
    (success : narrowWrapNode C sc.unchecked Γ (.binop op a b) = .ok out) :
    WellFoundedRelation.rel
      (compoundBudgetRank loopCost signedCompoundWeights C sc (.assign a out))
      (compoundBudgetRank loopCost signedCompoundWeights C sc (.opAssign op a b)) := by
  have bound : exprPotential signedCompoundWeights out ≤
      12 + max (exprPotential signedCompoundWeights a) (exprPotential signedCompoundWeights b) := by
    rcases hop with rfl | rfl
    · simpa [signedCompoundWeights] using narrowWrapNode_addW_potential
        signedCompoundWeights C sc.unchecked Γ a b out n typed success
    · simpa [signedCompoundWeights] using narrowWrapNode_subW_potential
        signedCompoundWeights C sc.unchecked Γ a b out n typed success
  apply Prod.Lex.right
  apply Prod.Lex.left
  change (_ : Nat) < _
  simp only [compoundBudgetRank, compoundDeepBudget, compoundRootBudget, tupleRootBudget,
    requirementExprs, statementCallExprs, RawStmt.flatMapDeep, RawStmt.exprs,
    ElabLoopMeasure.stmtCount, List.append_nil, List.foldr_cons, List.foldr_nil,
    exprPotentials, exprPotential, Nat.max_zero, Nat.mul_zero, Nat.zero_add]
  change max (exprPotential signedCompoundWeights a) (exprPotential signedCompoundWeights out) <
    13 + max (exprPotential signedCompoundWeights a) (exprPotential signedCompoundWeights b)
  omega

/-- The actual block arm preserves the compound reserve while clearing top mode. -/
example (loopCost : Nat) (w : ExprWeights) (C : Contract) (sc : ElabScope)
    (ss : List RawStmt) (child : RawStmt) (h : child ∈ ss) :
    WellFoundedRelation.rel
      (compoundBudgetRank loopCost w C {sc with top := false} child)
      (compoundBudgetRank loopCost w C sc (.block ss)) :=
  compoundBudgetRank_child loopCost w C (ElabV2.callRank_branch C sc)
    (by simp [RawStmt.blocks]) h

/-- The concrete compound component also pays for tuple ternary dispatch.
Target potential is unrestricted and cannot mask the RHS decrease. -/
theorem compoundBudgetRank_ternary (loopCost : Nat) (C : Contract) (sc : ElabScope)
    (ts : List (Option RawExpr)) (c a b : RawExpr) :
    WellFoundedRelation.rel
      (compoundBudgetRank loopCost signedCompoundWeights C sc
        (.ite c [.tupleAssign ts a] [.tupleAssign ts b]))
      (compoundBudgetRank loopCost signedCompoundWeights C sc
        (.tupleAssign ts (.ternary c a b))) := by
  apply Prod.Lex.right
  apply Prod.Lex.left
  change (_ : Nat) < _
  simp [compoundDeepBudget, compoundRootBudget, tupleRootBudget, requirementExprs,
    statementCallExprs, ElabLoopMeasure.stmtCount, ElabLoopMeasure.listCount,
    RawStmt.flatMapDeep, RawStmt.exprs, exprPotentials, exprPotential,
    signedCompoundWeights] <;> omega

/-- Reason-preserving requirement re-entry decreases under the same concrete
component as signed compound and tuple helper re-entry. -/
theorem compoundBudgetRank_reason (loopCost : Nat) (C : Contract) (sc : ElabScope)
    (c m : RawExpr) :
    WellFoundedRelation.rel
      (compoundBudgetRank loopCost signedCompoundWeights C sc (.ite c [] [.revertReason m]))
      (compoundBudgetRank loopCost signedCompoundWeights C sc (.requireReason c m)) := by
  apply Prod.Lex.right
  apply Prod.Lex.left
  change (_ : Nat) < _
  simp [compoundDeepBudget, compoundRootBudget, tupleRootBudget, requirementExprs,
    statementCallExprs, ElabLoopMeasure.stmtCount, ElabLoopMeasure.listCount,
    RawStmt.flatMapDeep, RawStmt.exprs, exprPotentials, exprPotential,
    signedCompoundWeights] <;> omega

/-- Both frame-sensitive message rewrites use the same concrete reserves;
no frame flag is excluded. -/
theorem compoundBudgetRank_message (loopCost : Nat) (C : Contract) (sc : ElabScope)
    (c : RawExpr) (m : String) (s : RawStmt)
    (hs : s = .ite c [] [.revertMsg m] ∨ s = .require c) :
    WellFoundedRelation.rel
      (compoundBudgetRank loopCost signedCompoundWeights C sc s)
      (compoundBudgetRank loopCost signedCompoundWeights C sc (.requireMsg c m)) := by
  apply Prod.Lex.right
  apply Prod.Lex.left
  change (_ : Nat) < _
  rcases hs with rfl | rfl <;>
    simp [compoundDeepBudget, compoundRootBudget, tupleRootBudget, requirementExprs,
      statementCallExprs, ElabLoopMeasure.stmtCount, ElabLoopMeasure.listCount,
      RawStmt.flatMapDeep, RawStmt.exprs, exprPotentials, exprPotential,
      signedCompoundWeights] <;> omega

/-- Joint local compatibility: these distinct helper rewrites decrease in one
concrete component. Original-input preprocessing and the all-entry rank remain open. -/
example (loopCost : Nat) (C : Contract) (sc : ElabScope)
    (ts : List (Option RawExpr)) (c a b reason : RawExpr) (message : String) :
    let r := compoundBudgetRank loopCost signedCompoundWeights C sc
    WellFoundedRelation.rel (r (.ite c [.tupleAssign ts a] [.tupleAssign ts b]))
      (r (.tupleAssign ts (.ternary c a b))) ∧
    WellFoundedRelation.rel (r (.ite c [] [.revertReason reason])) (r (.requireReason c reason)) ∧
    WellFoundedRelation.rel (r (.ite c [] [.revertMsg message])) (r (.requireMsg c message)) ∧
    WellFoundedRelation.rel (r (.require c)) (r (.requireMsg c message)) :=
  ⟨compoundBudgetRank_ternary loopCost C sc ts c a b,
    compoundBudgetRank_reason loopCost C sc c reason,
    compoundBudgetRank_message loopCost C sc c message _ (.inl rfl),
    compoundBudgetRank_message loopCost C sc c message _ (.inr rfl)⟩

/-- The nonempty initializer lowering shape decreases in the same concrete
component as compound, tuple and requirement re-entry. This is a raw-shape
comparison; preprocessing correspondence for arbitrary initializers is separate. -/
theorem compoundBudgetRank_for_eval (C : Contract) (sc : ElabScope)
    (es : List RawExpr) :
    WellFoundedRelation.rel
      (compoundBudgetRank 2 signedCompoundWeights C sc
        (.block [.eval es, .loop {} (.bool true) []]))
      (compoundBudgetRank 2 signedCompoundWeights C sc
        (.forLoop {} [.eval es] none [] [])) := by
  apply Prod.Lex.right
  apply Prod.Lex.left
  change (_ : Nat) < _
  simp [compoundDeepBudget, compoundRootBudget, tupleRootBudget, requirementExprs,
    statementCallExprs, ElabLoopMeasure.stmtCount, ElabLoopMeasure.listCount,
    RawStmt.flatMapDeep, RawStmt.exprs, RawLoopSpec.exprs,
    exprPotentials, exprPotential, signedCompoundWeights]

/-- The exact documented forT/blk shapes now descend under the common
component; the artificial reverse callback remains a negative control. -/
example (C : Contract) (sc : ElabScope) :
    WellFoundedRelation.rel
      (compoundBudgetRank 2 signedCompoundWeights C sc
        (.block [.eval [], .loop {} (.bool true) []]))
      (compoundBudgetRank 2 signedCompoundWeights C sc
        (.forLoop {} [.eval []] none [] [])) :=
  compoundBudgetRank_for_eval C sc []

/-- Actual array allocation/write templates use the common concrete component;
its fixed reserve is discharged, including for an empty source literal. -/
theorem compoundBudgetRank_array (C : Contract) (sc : ElabScope) (T : RawTy)
    (args : List RawExpr) (x : String) (s : RawStmt)
    (hs : s ∈ .declMemory (.fixed T args.length) x none ::
      args.zipIdx.map (fun (a, i) => RawStmt.assign (.index (.name x) (.num i)) a)) :
    (compoundBudgetRank 2 signedCompoundWeights C sc s).2.1 <
      exprPotential signedCompoundWeights (.call "#array" args) := by
  have bound := arrayWritten_callBudget_lt 2 signedCompoundWeights (by decide) C sc T args x s hs
  simp only [List.mem_cons, List.mem_map] at hs
  rcases hs with rfl | ⟨⟨a, i⟩, hi, rfl⟩ <;>
    simpa [compoundBudgetRank, compoundDeepBudget, compoundRootBudget, tupleRootBudget,
      requirementExprs, statementCallBudgetRank, statementCallExprs, RawStmt.flatMapDeep,
      RawStmt.exprs, exprPotentials] using bound

/-- Dynamic bytes allocations and every literal write share the same discharged
concrete reserve. Recognition and reader correspondence remain with the actual arm. -/
theorem compoundBudgetRank_bytes (C : Contract) (sc : ElabScope) (f : String)
    (args : List RawExpr) (bs : List Nat) (x : String) (s : RawStmt)
    (hs : s ∈ .declMemory (.named "bytes") x
        (some (.newArr (.named "bytes") (.num bs.length))) ::
      bs.zipIdx.map (fun (b, i) => RawStmt.assign (.index (.name x) (.num i)) (.num b))) :
    (compoundBudgetRank 2 signedCompoundWeights C sc s).2.1 <
      exprPotential signedCompoundWeights (.call f args) := by
  have bound := bytesWritten_callBudget_lt 2 signedCompoundWeights f (by change (0 : Nat) < 6; decide) C sc args bs x s hs
  simp only [List.mem_cons, List.mem_map] at hs
  rcases hs with rfl | ⟨⟨b, i⟩, hi, rfl⟩ <;>
    simpa [compoundBudgetRank, compoundDeepBudget, compoundRootBudget, tupleRootBudget,
      requirementExprs, statementCallBudgetRank, statementCallExprs, RawStmt.flatMapDeep,
      RawStmt.exprs, exprPotentials] using bound

/-- Empty literals still allocate and their allocation fits the common reserve. -/
example (C : Contract) (sc : ElabScope) (T : RawTy) (x : String) :
    (compoundBudgetRank 2 signedCompoundWeights C sc (.declMemory (.fixed T 0) x none)).2.1 <
      exprPotential signedCompoundWeights (.call "#array" []) ∧
    (compoundBudgetRank 2 signedCompoundWeights C sc
      (.declMemory (.named "bytes") x (some (.newArr (.named "bytes") (.num 0))))).2.1 <
      exprPotential signedCompoundWeights (.call "bytes" []) :=
  ⟨compoundBudgetRank_array C sc T [] x _ (by simp),
    compoundBudgetRank_bytes C sc "bytes" [] [] x _ (by simp)⟩

end Solidity.ElabV3

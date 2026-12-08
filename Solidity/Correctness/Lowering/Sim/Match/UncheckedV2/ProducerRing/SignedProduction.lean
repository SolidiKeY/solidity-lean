import Solidity.Correctness.Lowering.Sim.Match.UncheckedV2.ProducerRing
import Solidity.Correctness.Elab.Total

/-! Signed production helper composition. Public receipt selection still requires
the reviewed unconditional elabStmtP equation bridge. -/
namespace Solidity.Correctness.Lowering.Sim.UncheckedV2.ProducerRing
open Solidity.Goals.Shrink.Lowering Solidity.Lowering.G16.Arithmetic Solidity.Lowering.V07
local instance : FreshNames := productionNames

/-- Actual operand scheduling inserts no extra capture between the two uint
conversions generated for signed ring arithmetic. This is an equation of the
existing helper for any callback, including the public hoister; it does not
identify the opaque public call callback with a replacement. -/
theorem hoistPair_uint_names (K : Contract)
    (h : RawExpr → ElabM (SProg K × RawExpr))
    (a b : String) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    hoistPairWith K h (.call "uint" [.name a]) (.call "uint" [.name b]) sc st memo =
      (do let (P, a') ← h (.call "uint" [.name a])
          let (Q, b') ← h (.call "uint" [.name b])
          pure (P ++ Q, a', b')) sc st memo := by
  have hc : castTy? "uint" = some (.uint, 256) := by
    unfold castTy?
    rw [Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.narrowTy?_mk]
    decide +kernel
  have power (sc' : ElabScope) (Γ : ECtx) :
      powerDataNeeded K sc' Γ (.call "uint" [.name b]) = false := by
    simp [powerDataNeeded, RawExpr.any]
  have narrow (Γ : ECtx) : hasNarrow K Γ (.call "uint" [.name b]) = false := by
    simp [hasNarrow, RawExpr.any, checkedNarrow?]
  have inc : (RawExpr.call "uint" [.name b]).hasIncDec = false := by
    simp [RawExpr.hasIncDec, RawExpr.any, hc]
  have cast : (RawExpr.call "uint" [.name b]).hasCast = true := by
    simp [RawExpr.hasCast, RawExpr.any, hc]
  simp only [hoistPairWith, power, captureBefore, narrow, inc, cast,
    List.any_cons, List.any_nil, List.append_nil, Bool.or_false, Bool.false_or,
    Bool.and_false, Bool.or_true,
    Bool.false_eq_true, ↓reduceIte,
    bind, pure, read, readThe, MonadReaderOf.read, ReaderT.read,
    ctx, get, getThe, MonadStateOf.get, ReaderT.bind, StateT.bind,
    ReaderT.pure, StateT.pure, StateT.get, liftM,
    monadLift, MonadLift.monadLift, Except.bind, Except.pure]

/-- The actual binary helper follows the contract's evaluation order while
retaining subtraction's left/right positions. All callback errors and states
are preserved by the equation; no callback success premise is imposed. -/
theorem hoistBinop_uint_names (K : Contract)
    (h : RawExpr → ElabM (SProg K × RawExpr)) (op : RingOp) (a b : String) :
    hoistBinopWith K h (rawOp op) (.call "uint" [.name a]) (.call "uint" [.name b]) =
      (if K.evalOrder.binaryLeftToRight then
        do let (P, a') ← h (.call "uint" [.name a])
           let (Q, b') ← h (.call "uint" [.name b])
           pure (P ++ Q, .binop (rawOp op) a' b')
      else
        do let (P, b') ← h (.call "uint" [.name b])
           let (Q, a') ← h (.call "uint" [.name a])
           pure (P ++ Q, .binop (rawOp op) a' b')) := by
  have pair (a b : String) :
      hoistPairWith K h (.call "uint" [.name a]) (.call "uint" [.name b]) =
        (do let (P, a') ← h (.call "uint" [.name a])
            let (Q, b') ← h (.call "uint" [.name b])
            pure (P ++ Q, a', b')) := by
    funext sc st memo
    exact hoistPair_uint_names K h a b sc st memo
  unfold hoistBinopWith
  cases K.evalOrder.binaryLeftToRight <;>
    simp only [Bool.false_eq_true, ↓reduceIte, pair, bind_assoc, pure_bind]

/-- Composition of the two actual operand-capture calls, retaining either
freshness failure and every returned state component. Instantiating `a,b` in
the contract's scheduled order is separate from public call selection. -/
theorem castCapture_signed_pair (K : Contract) (Γ : ECtx) (a b : String) (bits k : Nat)
    (separate : Var.ofName (toString (Var.fresh "se" k)) ≠ Var.ofName b)
    (ha : Semantics.lookupBy a Γ = some (.val .int bits))
    (hb : Semantics.lookupBy b Γ = some (.val .int bits))
    (ia ib : Idx Γ.toNCtx.ctx (.val .int))
    (hta : Γ.toNCtx.lookupTy (Var.ofName a) = some (.val .int))
    (hia : Γ.toNCtx.idx (Var.ofName a) (.val .int) = .ok ia)
    (htb : Γ.toNCtx.lookupTy (Var.ofName b) = some (.val .int))
    (hib : Γ.toNCtx.idx (Var.ofName b) (.val .int) = .ok ib)
    (sc : ElabScope) (memo : CallMemo) :
    let x := Var.fresh "se" k
    let y := Var.fresh "se" (k + 1)
    let after : ECtx := (toString x, .val .uint 256) :: Γ
    (do let (P, a') ← castCapture K "uint" (.name a)
        let (Q, b') ← castCapture K "uint" (.name b)
        pure (P ++ Q, a', b')) sc (Γ, k) memo =
      (do checkFresh K Γ (toString x)
          checkFresh K after (toString y)
          pure ((([SStmt.of Γ.toNCtx (.declLocal .uint x (some
            (.unop .toUint rfl rfl (.simple (.local ia))))),
            SStmt.of after.toNCtx (.declLocal .uint y (some
              (.unop .toUint rfl rfl (.simple (.local (.there ib))))))],
            .name (toString x), .name (toString y)),
            ((toString y, .val .uint 256) :: after, k + 2)), memo)) := by
  dsimp only
  simp only [bind, pure, ReaderT.bind, StateT.bind, ReaderT.pure, StateT.pure]
  rw [castCapture_signed_operand K Γ a bits k ha ia hta hia sc memo]
  cases fresh : checkFresh K Γ (toString (Var.fresh "se" k)) with
  | error error => simp only [fresh, bind, Except.bind]
  | ok unitValue =>
    cases unitValue
    simp only [fresh, bind, Except.bind, pure, Except.pure]
    rw [castCapture_signed_operand_after_word K Γ (toString (Var.fresh "se" k)) b
      bits (k + 1) separate hb ib htb hib sc memo]
    dsimp only
    cases checkFresh K ((toString (Var.fresh "se" k), .val .uint 256) :: Γ)
      (toString (Var.fresh "se" (k + 1))) <;>
      simp only [bind, Except.bind, pure, Except.pure] <;> rfl

/-- A scalar capture preserves a differently parsed local, including its raw
width and exact intrinsic slot. This does not infer parsing separation from
raw freshness. -/
private theorem local_after_scalar (Γ : ECtx) (capture name : String)
    (p q : PrimTy) (bits width : Nat)
    (separate : Var.ofName capture ≠ Var.ofName name)
    (raw : Semantics.lookupBy name Γ = some (.val p bits))
    (i : Idx Γ.toNCtx.ctx (.val p))
    (typed : Γ.toNCtx.lookupTy (Var.ofName name) = some (.val p))
    (indexed : Γ.toNCtx.idx (Var.ofName name) (.val p) = .ok i) :
    let after : ECtx := (capture, .val q width) :: Γ
    Semantics.lookupBy name after = some (.val p bits) ∧
      after.toNCtx.lookupTy (Var.ofName name) = some (.val p) ∧
      after.toNCtx.idx (Var.ofName name) (.val p) = .ok (.there i) := by
  have different : name ≠ capture := fun h => separate (congrArg Var.ofName h.symm)
  refine ⟨?_, ?_, ?_⟩
  · simp [Semantics.lookupBy, different, raw]
  · change (if Var.ofName capture = Var.ofName name then _ else _) = _
    simp only [separate, ↓reduceIte]
    exact typed
  · change NCtx.idx ((Var.ofName capture, .val q) :: Γ.toNCtx) (Var.ofName name) (.val p) = _
    simp only [NCtx.idx, NCtx.find, separate, ↓reduceDIte] at indexed ⊢
    cases h : Γ.toNCtx.find (Var.ofName name) (.val p) <;> simp_all [Except.map]

/-- Actual final signed writeback after the three retained captures. Only the
original destination representation and explicit parsed-name separation are
premises; all four post-capture lookups are derived. Context, counter, memo
and the destination's three-position shift are retained exactly. -/
theorem elabStmt1_signed_writeback (K : Contract) (Γ : ECtx)
    (destination first second result : String) (bits k : Nat)
    (separate : ∀ name ∈ [first, second, result], Var.ofName name ≠ Var.ofName destination)
    (raw : Semantics.lookupBy destination Γ = some (.val .int bits))
    (id : Idx Γ.toNCtx.ctx (.val .int))
    (typed : Γ.toNCtx.lookupTy (Var.ofName destination) = some (.val .int))
    (indexed : Γ.toNCtx.idx (Var.ofName destination) (.val .int) = .ok id)
    (sc : ElabScope) (memo : CallMemo) :
    let after : ECtx := (result, .val .int bits) :: (second, .val .uint 256) ::
      (first, .val .uint 256) :: Γ
    elabStmt1 K (.assign (.name destination) (.name result)) sc (after, k) memo =
      .ok (([SStmt.of after.toNCtx (.assignLocal (.there (.there (.there id)))
        (.simple (.local .here)))], (after, k)), memo) := by
  obtain ⟨raw1, type1, index1⟩ := local_after_scalar Γ first destination .int .uint bits 256
    (separate first (by simp)) raw id typed indexed
  obtain ⟨raw2, type2, index2⟩ := local_after_scalar ((first, .val .uint 256) :: Γ)
    second destination .int .uint bits 256 (separate second (by simp))
    raw1 (.there id) type1 index1
  obtain ⟨raw3, type3, index3⟩ := local_after_scalar
    ((second, .val .uint 256) :: (first, .val .uint 256) :: Γ)
    result destination .int .int bits bits (separate result (by simp))
    raw2 (.there (.there id)) type2 index2
  apply elabStmt1_named_assign K _ destination result .int bits k raw3 _
    (.there (.there (.there id))) .here type3 index3
  all_goals simp [Semantics.lookupBy, ECtx.toNCtx, LocalTy.toLTy, NCtx.lookupTy,
    NCtx.idx, NCtx.find, Except.map]

/-- Transparent notation for this fixed composition of existing helpers.
This does not identify the public producer or its receipt selection. -/
abbrev signedComponentRun (K : Contract) (Γ : ECtx)
    (destination a b : String) (bits k : Nat) (op : RingOp) (ltr : Bool)
    (sc : ElabScope) (memo : CallMemo) :=
  ((do let (P, u, v) ← (do
           let (P, u) ← castCapture K "uint" (.name (if ltr then a else b))
           let (Q, v) ← castCapture K "uint" (.name (if ltr then b else a))
           pure (P ++ Q, u, v))
         let (Q, r) ← castCapture K (tyName .int bits)
           (.binop (rawOp op) (if ltr then u else v) (if ltr then v else u))
         let R ← elabStmt1 K (.assign (.name destination) r)
         pure (P ++ Q ++ R)) sc (Γ, k) memo >>= fun out => do
      let program ← SProg.chain Γ.toNCtx.names Γ.toNCtx.ctx out.1.1
      pure ((program, out.1.2), out.2))

/-- Complete composition of the actual capture, writeback and placement helpers.
The public receipt must still select these calls; this equation does not assume
that selection or an emitted-program equality. Every freshness refusal and
both returned compiler-state layers are retained exactly. -/
theorem signed_component_chain (K : Contract) (Γ : ECtx)
    (destination a b : String) (bits k : Nat)
    (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256) (op : RingOp) (ltr : Bool)
    (separateDest : ∀ j ∈ [k, k + 1, k + 2],
      Var.ofName (toString (Var.fresh "se" j)) ≠ Var.ofName destination)
    (separateSecond : Var.ofName (toString (Var.fresh "se" k)) ≠
      Var.ofName (if ltr then b else a))
    (hd : Semantics.lookupBy destination Γ = some (.val .int bits))
    (ha : Semantics.lookupBy a Γ = some (.val .int bits))
    (hb : Semantics.lookupBy b Γ = some (.val .int bits))
    (id ia ib : Idx Γ.toNCtx.ctx (.val .int))
    (htd : Γ.toNCtx.lookupTy (Var.ofName destination) = some (.val .int))
    (hid : Γ.toNCtx.idx (Var.ofName destination) (.val .int) = .ok id)
    (hta : Γ.toNCtx.lookupTy (Var.ofName a) = some (.val .int))
    (hia : Γ.toNCtx.idx (Var.ofName a) (.val .int) = .ok ia)
    (htb : Γ.toNCtx.lookupTy (Var.ofName b) = some (.val .int))
    (hib : Γ.toNCtx.idx (Var.ofName b) (.val .int) = .ok ib)
    (sc : ElabScope) (memo : CallMemo) :
    let x := Var.fresh "se" k
    let y := Var.fresh "se" (k + 1)
    let z := Var.fresh "se" (k + 2)
    let Γ1 : ECtx := (toString x, .val .uint 256) :: Γ
    let Γ2 : ECtx := (toString y, .val .uint 256) :: Γ1
    let Γ3 : ECtx := (toString z, .val .int bits) :: Γ2
    ((do let (P, u, v) ← (do
           let (P, u) ← castCapture K "uint" (.name (if ltr then a else b))
           let (Q, v) ← castCapture K "uint" (.name (if ltr then b else a))
           pure (P ++ Q, u, v))
         let (Q, r) ← castCapture K (tyName .int bits)
           (.binop (rawOp op) (if ltr then u else v) (if ltr then v else u))
         let R ← elabStmt1 K (.assign (.name destination) r)
         pure (P ++ Q ++ R)) sc (Γ, k) memo >>= fun out => do
      let program ← SProg.chain Γ.toNCtx.names Γ.toNCtx.ctx out.1.1
      pure ((program, out.1.2), out.2)) =
      (do checkFresh K Γ (toString x)
          checkFresh K Γ1 (toString y)
          checkFresh K Γ2 (toString z)
          pure ((⟨.val .int :: .val .uint :: .val .uint :: Γ.toNCtx.ctx,
            if ltr then signedCapturesLTR bits op x y z id ia ib
            else signedCaptures bits op x y z id ia ib⟩, (Γ3, k + 3)), memo)) := by
  have pair := castCapture_signed_pair K Γ (if ltr then a else b) (if ltr then b else a)
    bits k separateSecond (by cases ltr <;> assumption) (by cases ltr <;> assumption)
    (if ltr then ia else ib) (if ltr then ib else ia)
    (by cases ltr <;> assumption) (by cases ltr <;> assumption)
    (by cases ltr <;> assumption) (by cases ltr <;> assumption) sc memo
  have writeback := elabStmt1_signed_writeback K Γ destination
    (toString (Var.fresh "se" k)) (toString (Var.fresh "se" (k + 1)))
    (toString (Var.fresh "se" (k + 2))) bits (k + 3) (by
      intro name member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl
      · exact separateDest k (by simp)
      · exact separateDest (k + 1) (by simp)
      · exact separateDest (k + 2) (by simp)) hd id htd hid sc memo
  have parse (j : Nat) : Var.ofName (toString (Var.fresh "se" j)) = .fresh "se" j := by
    change (match FreshNames.parse (FreshNames.name "se" j) with
      | some (base, n) => Var.fresh base n | none => Var.user _) = _
    rw [FreshNames.roundTrip "se" (by simp) j]
  dsimp only
  simp only [bind, pure, ReaderT.bind, StateT.bind, ReaderT.pure, StateT.pure] at pair ⊢
  rw [pair]
  cases checkFresh K Γ (toString (Var.fresh "se" k)) with
  | error error => simp only [Except.bind]
  | ok firstUnit =>
    cases firstUnit
    simp only [Except.bind, Except.pure]
    cases checkFresh K ((toString (Var.fresh "se" k), .val .uint 256) :: Γ)
        (toString (Var.fresh "se" (k + 1))) with
    | error error => rfl
    | ok secondUnit =>
      cases secondUnit
      dsimp only
      have outer := castCapture_signed_ring_after_words K Γ bits k valid op ltr sc memo
      dsimp only at outer
      have name_ite (x y : String) : (RawExpr.name (if ltr then x else y)) =
          (if ltr then RawExpr.name x else RawExpr.name y) := by cases ltr <;> rfl
      rw [name_ite, name_ite] at outer
      rw [outer]
      cases checkFresh K
          ((toString (Var.fresh "se" (k + 1)), .val .uint 256) ::
            (toString (Var.fresh "se" k), .val .uint 256) :: Γ)
          (toString (Var.fresh "se" (k + 2))) with
      | error error => simp only [bind, Except.bind]
      | ok thirdUnit =>
        cases thirdUnit
        simp only [bind, Except.bind, pure, Except.pure]
        rw [writeback]
        have chain := chain_scopedCaptures (C := K) Γ.toNCtx ltr bits op
          (.fresh "se" k) (.fresh "se" (k + 1)) (.fresh "se" (k + 2)) id ia ib
        simp only [scopedCaptures, SStmt.of, ECtx.toNCtx, List.map_cons, LocalTy.toLTy,
          List.cons_append, List.nil_append] at chain ⊢
        rw [parse k, parse (k + 1), parse (k + 2)]
        rw [chain]

/-- The actual signed helper composition and resolved Source block agree at
complete states. Compiler refusals remain explicit, and the schedule is the
contract's actual binary order. Public receipt selection is still separate. -/
theorem LocalRing.signed_component_simulates (C : Source.Ctx)
    (L : List (String × Source.STy)) (K : Contract) (Γ : ECtx)
    (destination a b : String) (bits k : Nat)
    (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256) (op : RingOp)
    (member : LocalRing C L (SignedWidthCasts.ty bits valid) destination a b)
    (separateDest : ∀ j ∈ [k, k + 1, k + 2],
      Var.ofName (toString (Var.fresh "se" j)) ≠ Var.ofName destination)
    (separateSecond : Var.ofName (toString (Var.fresh "se" k)) ≠
      Var.ofName (if K.evalOrder.binaryLeftToRight then b else a))
    (hd : Semantics.lookupBy destination Γ = some (.val .int bits))
    (ha : Semantics.lookupBy a Γ = some (.val .int bits))
    (hb : Semantics.lookupBy b Γ = some (.val .int bits))
    (id ia ib : Idx Γ.toNCtx.ctx (.val .int))
    (htd : Γ.toNCtx.lookupTy (Var.ofName destination) = some (.val .int))
    (hid : Γ.toNCtx.idx (Var.ofName destination) (.val .int) = .ok id)
    (hta : Γ.toNCtx.lookupTy (Var.ofName a) = some (.val .int))
    (hia : Γ.toNCtx.idx (Var.ofName a) (.val .int) = .ok ia)
    (htb : Γ.toNCtx.lookupTy (Var.ofName b) = some (.val .int))
    (hib : Γ.toNCtx.idx (Var.ofName b) (.val .int) = .ok ib)
    (sc : ElabScope) (memo : CallMemo)
    (G : Source.Glob C.env) (F : Source.Fr) (nps : Nat) (ph : Option (Source.Ph C.env))
    (src : Source.EMState C.env (Source.tysOf L)) (tgt : State K Γ.toNCtx.ctx)
    (m : ContextMap (Source.tysOf L) Γ.toNCtx.ctx)
    (related : m.Related (fun τ u => diagramV3.valRel τ u) src.1 tgt.env)
    (glob : diagramV3.globRel src.2 tgt) (frame : FrameRel G F tgt)
    (destMap : m.slot (Source.Idx.ofGet? _ member.destIndex member.destType) = ⟨.val .int, id⟩)
    (leftMap : m.slot (Source.Idx.ofGet? _ member.leftIndex member.leftType) = ⟨.val .int, ia⟩)
    (rightMap : m.slot (Source.Idx.ofGet? _ member.rightIndex member.rightType) = ⟨.val .int, ib⟩)
    (x y : Int)
    (hx : (SignedWidthCasts.ty bits valid).lo ≤ x ∧ x ≤ (SignedWidthCasts.ty bits valid).hi)
    (hy : (SignedWidthCasts.ty bits valid).lo ≤ y ∧ y ≤ (SignedWidthCasts.ty bits valid).hi)
    (readA : src.1.get (Source.Idx.ofGet? _ member.leftIndex member.leftType) = .int x hx)
    (readB : src.1.get (Source.Idx.ofGet? _ member.rightIndex member.rightType) = .int y hy) :
    let Γ1 : ECtx := (toString (Var.fresh "se" k), .val .uint 256) :: Γ
    let Γ2 : ECtx := (toString (Var.fresh "se" (k + 1)), .val .uint 256) :: Γ1
    let Γ3 : ECtx := (toString (Var.fresh "se" (k + 2)), .val .int bits) :: Γ2
    ∃ program : Prog K Γ.toNCtx.ctx (.val .int :: .val .uint :: .val .uint :: Γ.toNCtx.ctx),
      signedComponentRun K Γ destination a b bits k op K.evalOrder.binaryLeftToRight sc memo =
        (do checkFresh K Γ (toString (Var.fresh "se" k))
            checkFresh K Γ1 (toString (Var.fresh "se" (k + 1)))
            checkFresh K Γ2 (toString (Var.fresh "se" (k + 2)))
            pure ((⟨_, program⟩, (Γ3, k + 3)), memo)) ∧
      (let thin : Thin Γ.toNCtx.ctx (.val .int :: .val .uint :: .val .uint :: Γ.toNCtx.ctx) :=
         .drop (.drop (.drop .refl))
       let run := fun n => (Source.execS G F n nps ph
         (.block (member.derivation op).toR) src.1).run (.nil, src.2)
       (∀ n, (run n).1 ≠ .error .timeout →
         diagramV3.Final m thin (run n) (program.runF (diagramV3.fuel n) tgt)) ∧
       (∀ n n', n ≤ n' → (run n).1 ≠ .error .timeout → run n' = run n) ∧
       (∀ n, program.runF n tgt ≠ .error .diverge →
         ∃ j, diagramV3.Final m thin (run j) (program.runF n tgt)) ∧
       (∀ n, ∃ post, program.runF n tgt = .ok post ∧ FrameRel G F post.st)) := by
  let program : Prog K Γ.toNCtx.ctx (.val .int :: .val .uint :: .val .uint :: Γ.toNCtx.ctx) :=
    if K.evalOrder.binaryLeftToRight then
    signedCapturesLTR bits op (.fresh "se" k) (.fresh "se" (k + 1)) (.fresh "se" (k + 2)) id ia ib
    else signedCaptures bits op (.fresh "se" k) (.fresh "se" (k + 1)) (.fresh "se" (k + 2)) id ia ib
  refine ⟨program, signed_component_chain K Γ destination a b bits k valid op
    K.evalOrder.binaryLeftToRight separateDest separateSecond hd ha hb id ia ib
    htd hid hta hia htb hib sc memo, ?_⟩
  rw [member.resolved]
  let si := fun choose : Bool => if choose then
    Source.Idx.ofGet? _ member.leftIndex member.leftType else
    Source.Idx.ofGet? _ member.rightIndex member.rightType
  let ti := fun choose : Bool => if choose then ia else ib
  have mapped (choose : Bool) : m.slot (si choose) = ⟨.val .int, ti choose⟩ := by
    cases choose
    · exact rightMap
    · exact leftMap
  cases order : K.evalOrder.binaryLeftToRight <;> simp only [program, order, ↓reduceIte]
  · exact signedCaptures_simulates G F nps ph src tgt m related glob frame bits valid op
      si ti mapped (Source.Idx.ofGet? _ member.destIndex member.destType) id destMap true false
      x y hx hy readA readB (.fresh "se" k) (.fresh "se" (k + 1)) (.fresh "se" (k + 2))
      (.inl (integer_implicit C _))
  · exact signedCapturesLTR_simulates G F nps ph src tgt m related glob frame bits valid op
      si ti mapped (Source.Idx.ofGet? _ member.destIndex member.destType) id destMap true false
      x y hx hy readA readB (.fresh "se" k) (.fresh "se" (k + 1)) (.fresh "se" (k + 2))
      (.inl (integer_implicit C _))

private theorem public_hoist_name (K : Contract) (x : String) :
    hoist K (.name x) = pure ([], .name x) := rfl

/-- Actual operand scheduling for a wrapping ring operation on local names.
No capture, counter change or memo change is introduced in either order. -/
theorem hoistBinop_ring_names (K : Contract) (op : RingOp) (a b : String)
    (sc : ElabScope) (Γ : ECtx) (k : Nat) (memo : CallMemo) :
    hoistBinopWith K (hoist K) (rawOp op) (.name a) (.name b) sc (Γ, k) memo =
      .ok ((([], .binop (rawOp op) (.name a) (.name b)), (Γ, k)), memo) := by
  have read_run {α : Type} (f : ElabScope → ElabM α) :
      ((read : ElabM ElabScope) >>= f) sc (Γ, k) memo = f sc sc (Γ, k) memo := rfl
  have ctx_run {α : Type} (f : ECtx → ElabM α) :
      (ctx >>= f) sc (Γ, k) memo = f Γ sc (Γ, k) memo := rfl
  have hn (Γ : ECtx) (x : String) : hasNarrow K Γ (.name x) = false := by
    simp only [hasNarrow, RawExpr.any, checkedNarrow?, Option.isSome_none, Bool.or_self]
  cases order : K.evalOrder.binaryLeftToRight <;>
    simp only [hoistBinopWith, hoistPairWith, order, Bool.false_eq_true, ↓reduceIte,
      public_hoist_name, pure_bind]
  all_goals
    simp only [powerDataNeeded, captureBefore, hn, read_run, ctx_run,
      RawExpr.hasIncDec, RawExpr.any, List.any_cons, List.any_nil, Bool.or_self,
      Bool.and_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte, pure_bind,
      List.nil_append, bind_assoc, Bool.false_or, ite_self]
    rfl

private theorem ring_checkedNarrow_none (K : Contract) (Γ : ECtx)
    (op : RingOp) (a b : String) :
    checkedNarrow? K Γ (.binop (rawOp op) (.name a) (.name b)) = none := by
  cases typed : intTyOf K Γ (.binop (rawOp op) (.name a) (.name b)) with
  | none => cases op <;> simp only [rawOp] at typed ⊢ <;> simp [checkedNarrow?, typed]
  | some ty =>
    rcases ty with ⟨p, n⟩
    cases op <;> simp only [rawOp] at typed ⊢ <;> simp [checkedNarrow?, typed]

/-- The actual public structural hoister preserves the wrapping local ring.
This equation needs no recursive statement or call-producer identification. -/
theorem hoist_ring_names (K : Contract) (op : RingOp) (a b : String)
    (sc : ElabScope) (Γ : ECtx) (k : Nat) (memo : CallMemo) :
    hoist K (.binop (rawOp op) (.name a) (.name b)) sc (Γ, k) memo =
      .ok ((([], .binop (rawOp op) (.name a) (.name b)), (Γ, k)), memo) := by
  have pair := hoistBinop_ring_names K op a b sc Γ k memo
  have hn := fun Γ => ring_checkedNarrow_none K Γ op a b
  rw [ElabHoist.hoist_structural_eq K _ rfl]
  have hf : (liftM (RawExpr.binop (rawOp op) (.name a) (.name b)).foldConst :
      ElabM RawExpr) = pure (.binop (rawOp op) (.name a) (.name b)) := by cases op <;> rfl
  unfold hoistWith
  extract_lets
  rw [hf]
  simp -zeta only [pure_bind]
  have short : (rawOp op).shortCircuits = false := by cases op <;> rfl
  have power : (rawOp op == .pow) = false := by cases op <;> rfl
  simp -zeta only [power, short, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  change ((do let (P, e) ← hoistBinopWith K (hoist K) (rawOp op) (.name a) (.name b)
              let (Q, e) ← narrowCapture K e
              pure (P ++ Q, e)) sc (Γ, k) memo) = _
  simp only [bind, ReaderT.bind, StateT.bind, pair, Except.bind, narrowCapture, hn]
  rfl

/-- The actual top-level hoister preserves the modulus generated by unsigned
narrowing, including both binary schedules and all named-operand aliases. -/
theorem hoistTop_ring_modulus (K : Contract) (op : RingOp) (a b : String) (modulus : Nat)
    (sc : ElabScope) (Γ : ECtx) (k : Nat) (memo : CallMemo) :
    hoistTopWith K (hoist K)
      (.binop .mod (.binop (rawOp op) (.name a) (.name b)) (.num modulus)) sc (Γ, k) memo =
      .ok ((([], .binop .mod (.binop (rawOp op) (.name a) (.name b)) (.num modulus)),
        (Γ, k)), memo) := by
  have ring : hoist K (.binop (rawOp op) (.name a) (.name b)) =
      pure ([], .binop (rawOp op) (.name a) (.name b)) := by
    funext sc st memo
    exact hoist_ring_names K op a b sc st.1 st.2 memo
  have num : hoist K (.num modulus) = pure ([], .num modulus) := by
    have folded : (RawExpr.num modulus).foldConst = .ok (.num modulus) := by
      simp [RawExpr.foldConst, RawExpr.constRat?, Int.not_lt.mpr (Int.natCast_nonneg modulus)]
      rfl
    have hf : (liftM (RawExpr.num modulus).foldConst : ElabM RawExpr) = pure (.num modulus) := by
      rw [folded]; rfl
    rw [ElabHoist.hoist_structural_eq K _ rfl]
    unfold hoistWith
    extract_lets
    rw [hf]
    simp -zeta only [pure_bind]
  have hn := fun Γ => ring_checkedNarrow_none K Γ op a b
  have narrow (Γ : ECtx) : hasNarrow K Γ (.binop (rawOp op) (.name a) (.name b)) = false := by
    simp only [hasNarrow, RawExpr.any]
    rw [hn]
    simp [checkedNarrow?]
  have numberNarrow (Γ : ECtx) : hasNarrow K Γ (.num modulus) = false := by
    simp [hasNarrow, RawExpr.any, checkedNarrow?]
  have read_run {α : Type} (f : ElabScope → ElabM α) :
      ((read : ElabM ElabScope) >>= f) sc (Γ, k) memo = f sc sc (Γ, k) memo := rfl
  have ctx_run {α : Type} (f : ECtx → ElabM α) :
      (ctx >>= f) sc (Γ, k) memo = f Γ sc (Γ, k) memo := rfl
  have hf : (liftM (RawExpr.binop .mod (.binop (rawOp op) (.name a) (.name b))
      (.num modulus)).foldConst : ElabM RawExpr) =
      pure (.binop .mod (.binop (rawOp op) (.name a) (.name b)) (.num modulus)) := by
    cases op <;> rfl
  simp only [hoistTopWith, hf, pure_bind, read_run, ctx_run, BinOp.shortCircuits]
  cases order : K.evalOrder.binaryLeftToRight <;>
    simp only [hoistBinopWith, hoistPairWith, order, Bool.false_eq_true, ↓reduceIte,
      ring, num, pure_bind]
  all_goals
    cases op <;> simp only [rawOp] at ring narrow ⊢
    all_goals
      simp [powerDataNeeded, captureBefore, narrow, numberNarrow, read_run, ctx_run,
        RawExpr.hasIncDec, RawExpr.any, bind_assoc]
      rfl

/-- The actual top-level hoister preserves either unsigned preprocessing shape. -/
theorem hoistTop_unsigned_ring (K : Contract) (op : RingOp) (a b : String) (bits : Nat)
    (sc : ElabScope) (Γ : ECtx) (k : Nat) (memo : CallMemo) :
    let r : RawExpr := if 256 ≤ bits then .binop (rawOp op) (.name a) (.name b)
      else .binop .mod (.binop (rawOp op) (.name a) (.name b)) (.num (2 ^ bits))
    hoistTopWith K (hoist K) r sc (Γ, k) memo = .ok ((([], r), (Γ, k)), memo) := by
  dsimp only
  split
  · have top : hoistTopWith K (hoist K) (.binop (rawOp op) (.name a) (.name b)) =
        hoistBinopWith K (hoist K) (rawOp op) (.name a) (.name b) := by cases op <;> rfl
    rw [top]
    exact hoistBinop_ring_names K op a b sc Γ k memo
  · exact hoistTop_ring_modulus K op a b (2 ^ bits) sc Γ k memo

/-- Actual public statement hoisting of the unsigned preprocessing result.
Only the destination's intrinsic scalar representation is needed for shape
selection; no emitted-program or callback equality is a premise. -/
theorem hoistStmt_unsigned_ring (K : Contract) (op : RingOp) (d a b : String) (bits : Nat)
    (Γ : ECtx) (id : Idx Γ.toNCtx.ctx (.val .uint))
    (htd : Γ.toNCtx.lookupTy (Var.ofName d) = some (.val .uint))
    (hid : Γ.toNCtx.idx (Var.ofName d) (.val .uint) = .ok id)
    (sc : ElabScope) (k : Nat) (memo : CallMemo) :
    let r : RawExpr := if 256 ≤ bits then .binop (rawOp op) (.name a) (.name b)
      else .binop .mod (.binop (rawOp op) (.name a) (.name b)) (.num (2 ^ bits))
    hoistStmt K (.assign (.name d) r) sc (Γ, k) memo =
      .ok ((([], .assign (.name d) r), (Γ, k)), memo) := by
  have top := hoistTop_unsigned_ring K op a b bits sc Γ k memo
  have hs : synth K Γ.toNCtx (.name d) = .ok (.val .uint (.simple (.local id))) := by
    rw [synth, htd]
    simp only [hid, bind, Except.bind, pure, Except.pure]
  have run_bind {α β : Type} (x : ElabM α) (f : α → ElabM β) sc st m :
      (x >>= f) sc st m = (do let ((v, st'), m') ← x sc st m; f v sc st' m') := rfl
  have hg (sc : ElabScope) (st : ECtx × Nat) (m : CallMemo) :
      (get : ElabM (ECtx × Nat)) sc st m = .ok ((st, st), m) := rfl
  have hn (sc : ElabScope) (st : ECtx × Nat) (m : CallMemo) :
      nctx sc st m = .ok ((st.1.toNCtx, st), m) := rfl
  have bind_ok {α β : Type} (x : α) (f : α → Except String β) :
      (Except.ok x >>= f) = f x := rfl
  dsimp only at top ⊢
  by_cases wide : 256 ≤ bits
  all_goals simp only [wide, ↓reduceIte] at top ⊢
  all_goals
    change (do let _ ← nctx
               hoistAssignWith K (hoist K) (.name d) _) sc (Γ, k) memo = _
  all_goals
    simp only [nctx, bind_assoc, pure_bind]
    unfold hoistAssignWith
    run_tac do
      let goal ← Lean.Elab.Tactic.getMainGoal
      let type ← Lean.Meta.deltaExpand (← goal.getType)
        (fun n => n.toString.endsWith ".hoistAssignPartsWith")
      Lean.Elab.Tactic.replaceMainGoal [← goal.replaceTargetDefEq type]
    simp only [RawExpr.hasIncDec, RawExpr.any, ↓reduceIte, pure_bind, bind_assoc,
      public_hoist_name]
    simp only [run_bind, hg, top, hn, bind_ok, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    run_tac do
      let goal ← Lean.Elab.Tactic.getMainGoal
      let type ← Lean.Meta.deltaExpand (← goal.getType)
        (fun n => n.toString.endsWith ".hoistAssignPartsWith.shape")
      Lean.Elab.Tactic.replaceMainGoal [← goal.replaceTargetDefEq type]
    simp only [hs]
    rfl

section
variable (C : Source.Ctx)
    (L : List (String × Source.STy)) (K : Contract) (Γ : ECtx)
    (destination a b : String) (bits k : Nat)
    (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256) (op : RingOp)
    (member : LocalRing C L (UnsignedNarrowing.ty bits valid) destination a b)
    (hd : Semantics.lookupBy destination Γ = some (.val .uint bits))
    (ha : Semantics.lookupBy a Γ = some (.val .uint bits))
    (hb : Semantics.lookupBy b Γ = some (.val .uint bits))
    (id ia ib : Idx Γ.toNCtx.ctx (.val .uint))
    (htd : Γ.toNCtx.lookupTy (Var.ofName destination) = some (.val .uint))
    (hid : Γ.toNCtx.idx (Var.ofName destination) (.val .uint) = .ok id)
    (hta : Γ.toNCtx.lookupTy (Var.ofName a) = some (.val .uint))
    (hia : Γ.toNCtx.idx (Var.ofName a) (.val .uint) = .ok ia)
    (htb : Γ.toNCtx.lookupTy (Var.ofName b) = some (.val .uint))
    (hib : Γ.toNCtx.idx (Var.ofName b) (.val .uint) = .ok ib)
    (sc : ElabScope) (memo : CallMemo)
include hd ha hb htd hid hta hia htb hib

/-- The actual public hoister is included between preprocessing and assignment
elaboration before chaining. Public statement-receipt selection remains open. -/
theorem preprocess_hoist_unsigned_assignment_chain :
    ((narrowPure K true Γ (.binop (rawOp op) (.name a) (.name b)) >>= fun r =>
      (do let (P, s) ← hoistStmt K (.assign (.name destination) r)
          let Q ← elabStmt1 K s
          pure (P ++ Q)) sc (Γ, k) memo) >>= fun out => do
        let program ← SProg.chain Γ.toNCtx.names Γ.toNCtx.ctx out.1.1
        pure ((program, out.1.2), out.2)) =
      .ok ((⟨Γ.toNCtx.ctx, .cons (.assignLocal id
        (wrappingValue (UnsignedNarrowing.ty bits valid) op
          (.simple (.local ia)) (.simple (.local ib)))) .nil⟩, (Γ, k)), memo) := by
  have assigned := preprocess_unsigned_assignment K Γ destination a b bits k valid op
    hd ha hb id ia ib htd hid hta hia htb hib sc memo
  have hoisted := hoistStmt_unsigned_ring K op destination a b bits Γ id htd hid sc k memo
  rw [narrow_unsigned_local_ring K Γ op a b bits ha hb] at assigned ⊢
  simp only [bind, Except.bind] at assigned
  simp only [bind, Except.bind, ReaderT.bind, StateT.bind, hoisted, assigned,
    pure, ReaderT.pure, StateT.pure, Except.pure, List.nil_append]
  rw [chain_assignment]

variable (G : Source.Glob C.env) (F : Source.Fr) (nps : Nat) (ph : Option (Source.Ph C.env))
    (src : Source.EMState C.env (Source.tysOf L)) (tgt : State K Γ.toNCtx.ctx)
    (m : ContextMap (Source.tysOf L) Γ.toNCtx.ctx)
    (related : m.Related (fun τ u => diagramV3.valRel τ u) src.1 tgt.env)
    (glob : diagramV3.globRel src.2 tgt) (frame : FrameRel G F tgt)
    (destMap : m.slot (Source.Idx.ofGet? _ member.destIndex member.destType) = ⟨.val .uint, id⟩)
    (leftMap : m.slot (Source.Idx.ofGet? _ member.leftIndex member.leftType) = ⟨.val .uint, ia⟩)
    (rightMap : m.slot (Source.Idx.ofGet? _ member.rightIndex member.rightType) = ⟨.val .uint, ib⟩)
    (x y : Int)
    (hx : (UnsignedNarrowing.ty bits valid).lo ≤ x ∧ x ≤ (UnsignedNarrowing.ty bits valid).hi)
    (hy : (UnsignedNarrowing.ty bits valid).lo ≤ y ∧ y ≤ (UnsignedNarrowing.ty bits valid).hi)
    (readA : src.1.get (Source.Idx.ofGet? _ member.leftIndex member.leftType) = .int x hx)
    (readB : src.1.get (Source.Idx.ofGet? _ member.rightIndex member.rightType) = .int y hy)
include related glob frame destMap leftMap rightMap readA readB

/-- Complete Source-state agreement for the actual unsigned helper sequence,
now including public statement hoisting. The public elabStmtP receipt bridge
is still separate; no alternate statement entry is adopted. -/
theorem LocalRing.unsigned_hoisted_component_simulates :
    ∃ program : Prog K Γ.toNCtx.ctx Γ.toNCtx.ctx,
      ((narrowPure K true Γ (.binop (rawOp op) (.name a) (.name b)) >>= fun r =>
        (do let (P, s) ← hoistStmt K (.assign (.name destination) r)
            let Q ← elabStmt1 K s
            pure (P ++ Q)) sc (Γ, k) memo) >>= fun out => do
          let placed ← SProg.chain Γ.toNCtx.names Γ.toNCtx.ctx out.1.1
          pure ((placed, out.1.2), out.2)) =
        .ok ((⟨Γ.toNCtx.ctx, program⟩, (Γ, k)), memo) ∧
      (let run := fun n => (Source.execS G F n nps ph
        (.block (member.derivation op).toR) src.1).run (.nil, src.2)
       (∀ n, (run n).1 ≠ .error .timeout →
         diagramV3.Final m .refl (run n) (program.runF (diagramV3.fuel n) tgt)) ∧
       (∀ n n', n ≤ n' → (run n).1 ≠ .error .timeout → run n' = run n) ∧
       (∀ n, program.runF n tgt ≠ .error .diverge →
         ∃ j, diagramV3.Final m .refl (run j) (program.runF n tgt)) ∧
       FrameRel G F (tgt.setLocal id (integerValue (UnsignedNarrowing.ty bits valid)
         ((UnsignedNarrowing.ty bits valid).wrap (op.calculate x y))
         ((UnsignedNarrowing.ty bits valid).wrap_mem (op.calculate x y))))) := by
  obtain ⟨program, produced, agreement⟩ := member.unsigned_component_simulates C L K Γ
    destination a b bits k valid op hd ha hb id ia ib htd hid hta hia htb hib sc memo
    G F nps ph src tgt m related glob frame destMap leftMap rightMap x y hx hy readA readB
  have direct := preprocess_unsigned_assignment_chain K Γ destination a b bits k valid op
    hd ha hb id ia ib htd hid hta hia htb hib sc memo
  have hoisted := preprocess_hoist_unsigned_assignment_chain K Γ destination a b bits k valid op
    hd ha hb id ia ib htd hid hta hia htb hib sc memo
  exact ⟨program, hoisted.trans (direct.symm.trans produced), agreement⟩

end

/-- The resolved ring block attached to the exact standalone request input.
Spelling and context representation remain separate explicit obligations. -/
def LocalRing.requestBody {C L t dest left right}
    (member : LocalRing C L t dest left right) (op : RingOp) (r : Total.Request) : Body :=
  ⟨C.env, C.rets, C.inModifier, .body, Source.tysOf L,
    ⟨r.input.raw, .block (member.derivation op).toR, r.input.returnSlots,
      r.input.scope, r.input.before⟩, .loop⟩

/-- Retain the actual pipeline output, including its existential output context,
placement names, elaboration parts and both complete state layers. -/
def requestEmitted (r : Total.Request) (o : Total.ProductionOutput)
    (after : Checker.Snapshot) (parts : SProg r.contract)
    (program : Blk r.contract r.context.ctx) : Emitted :=
  ⟨r.contract, r.context.ctx,
    ⟨o.raw, o.after, r.elabScope o, r.elabState o, after, parts,
      r.context.names, program⟩⟩

/-- An actual standalone pipeline receipt gives the frozen production relation
for this Source body. Raw/Source compatibility is a separate association obligation.
This does not identify the emitted program with either simulated helper output:
that identification still requires the unconditional public elaborator bridge. -/
theorem LocalRing.request_pipeline {C L t dest left right}
    (member : LocalRing C L t dest left right) (op : RingOp)
    (r : Total.Request) (o : Total.ProductionOutput) (after : Checker.Snapshot)
    (parts : SProg r.contract) (program : Blk r.contract r.context.ctx)
    (names : r.input.names = productionNames) (standalone : r.callee = none)
    (slots : r.input.returnSlots = none)
    (receipt : r.pipeline o after parts program) :
    Production (member.requestBody op r) (requestEmitted r o after parts program) := by
  have lowered : Lowered (member.requestBody op r) (requestEmitted r o after parts program) := by
    refine ⟨slots, ?_⟩
    have h := receipt.1
    simpa [Total.Request.success, standalone, Total.SuccessfulProductionRun,
      slots, names, LocalRing.requestBody, requestEmitted, lowerAt] using h
  have elaborated : Checker.ElaborationReceipt
      (requestEmitted r o after parts program).output := by
    simpa [Total.SuccessfulElaboration, names, requestEmitted,
      Checker.ElaborationReceipt] using receipt.2
  have threaded : Threaded (member.requestBody op r) (requestEmitted r o after parts program) := by
    simp [Threaded, LocalRing.requestBody, requestEmitted, Total.Request.elabState,
      Total.Request.elabScope, standalone]
  exact ⟨lowered, elaborated, threaded⟩

/-- An actual standalone pipeline receipt gives the frozen production relation
for this Source body and preserves the wrapped ring input through lowering.
This does not identify the emitted program with either simulated helper output:
that identification still requires the unconditional public elaborator bridge. -/
theorem LocalRing.request_production {C L t dest left right}
    (member : LocalRing C L t dest left right) (op : RingOp)
    (r : Total.Request) (o : Total.ProductionOutput) (after : Checker.Snapshot)
    (parts : SProg r.contract) (program : Blk r.contract r.context.ctx)
    (names : r.input.names = productionNames) (standalone : r.callee = none)
    (slots : r.input.returnSlots = none)
    (raw : r.input.raw = [.unchecked [originalAssignment op dest left right]])
    (receipt : r.pipeline o after parts program) :
    Production (member.requestBody op r) (requestEmitted r o after parts program) ∧
      o.raw = r.input.raw ∧ o.after = r.input.before := by
  have produced := member.request_pipeline op r o after parts program names standalone slots receipt
  exact ⟨produced,
    lowered_unchecked_assignment _ _ op dest left right rfl raw produced.1⟩

/-- Association for an already-unchecked caller, not the distinct checked
caller with an explicit raw unchecked wrapper. Complete decoder context,
placement and storage representations are explicit; spelling and the resolved
block are derived from fragment membership. No emitted-program shape is assumed. -/
theorem LocalRing.unchecked_request_association {C L t dest left right}
    (member : LocalRing C L t dest left right) (op : RingOp) (r : Total.Request)
    (u : Emitted) (m : ContextMap (Source.tysOf L) u.Γ)
    (unchecked : r.input.scope.unchecked = true)
    (raw : r.input.raw = [rawAssignment op dest left right])
    (placement : u.Γ = (request (member.requestBody op r) u).context.ctx)
    (placementNames : u.output.names = (request (member.requestBody op r) u).context.names)
    (aligned : Aligned m) (storage : StorageTyped C.env u.C)
    (plain : Total.Decode.plain (wrapped (request (member.requestBody op r) u)
      [originalAssignment op dest left right]) = true)
    (context : Total.Decode.tables1.context (wrapped (request (member.requestBody op r) u)
      [originalAssignment op dest left right]) = some C)
    (locals : Total.Decode.tables1.locals r.input.before.locals.1 = some L) :
    AssocV3 (member.requestBody op r) u m := by
  refine Or.inr ⟨placement, placementNames, aligned, storage, unchecked, Or.inl ?_⟩
  refine ⟨[originalAssignment op dest left right],
    ⟨C.env, C.rets, C.inModifier, .body, Source.tysOf L, Source.tysOf L,
      (member.derivation op).toR⟩, ?_, ?_, rfl⟩
  · change uncheckStmts _ = .ok r.input.raw
    rw [raw]
    exact uncheck_assignment op dest left right
  · exact member.spells_request op Total.Decode.tables1 _ plain context locals rfl

/-- The same actual standalone pipeline supplies production and association for
an already-unchecked caller. Placement is derived from the receipt adapter;
only Source representation conditions remain hypotheses. This still does not
select the public elaborator's emitted assignment or prove its simulation. -/
theorem LocalRing.unchecked_pipeline_associated {C L t dest left right}
    (member : LocalRing C L t dest left right) (op : RingOp)
    (r : Total.Request) (o : Total.ProductionOutput) (after : Checker.Snapshot)
    (parts : SProg r.contract) (program : Blk r.contract r.context.ctx)
    (names : r.input.names = productionNames) (standalone : r.callee = none)
    (slots : r.input.returnSlots = none) (unchecked : r.input.scope.unchecked = true)
    (raw : r.input.raw = [rawAssignment op dest left right])
    (receipt : r.pipeline o after parts program)
    (m : ContextMap (Source.tysOf L) r.context.ctx)
    (aligned : Aligned m) (storage : StorageTyped C.env r.contract)
    (plain : Total.Decode.plain (wrapped r [originalAssignment op dest left right]) = true)
    (context : Total.Decode.tables1.context (wrapped r [originalAssignment op dest left right]) = some C)
    (locals : Total.Decode.tables1.locals r.input.before.locals.1 = some L) :
    Production (member.requestBody op r) (requestEmitted r o after parts program) ∧
      AssocV3 (member.requestBody op r) (requestEmitted r o after parts program) m := by
  have same : request (member.requestBody op r) (requestEmitted r o after parts program) = r := by
    cases r with | mk contract input callee =>
      cases input
      simp_all [request, LocalRing.requestBody, requestEmitted, siteCallee]
  refine ⟨member.request_pipeline op r o after parts program names standalone slots receipt,
    member.unchecked_request_association op r (requestEmitted r o after parts program) m
      unchecked raw ?_ ?_ aligned storage ?_ ?_ locals⟩
  · rw [same]; rfl
  · rw [same]; rfl
  · simpa only [same] using plain
  · simpa only [same] using context

end Solidity.Correctness.Lowering.Sim.UncheckedV2.ProducerRing

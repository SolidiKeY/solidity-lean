import Solidity.Correctness.Lowering.Sim.Match.UncheckedV2.ProducerRing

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

end Solidity.Correctness.Lowering.Sim.UncheckedV2.ProducerRing

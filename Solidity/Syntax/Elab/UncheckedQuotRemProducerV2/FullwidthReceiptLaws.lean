import Solidity.Syntax.Elab.UncheckedQuotRemProducerV2.FullwidthCaptureLaws

/-! Fullwidth expression closure and guarded placement laws; complete public statement
receipts and Source/frozen-output correspondence remain separate obligations. -/
namespace Solidity.UncheckedQuotRemProducerV2
variable (C : Contract) [FreshNames]
/-- The literal sign factor has no narrowing trigger in any raw context. -/
theorem sign_factor_hasNarrow (Γ : ECtx) (b : String) :
    hasNarrow C Γ (.ternary (.binop .eqB (.name b) (.unop .neg (.num 1)))
      (.num (2 ^ 256 - 1)) (.num 1)) = false := by
  have tl : intTyOf C Γ (.unop .neg (.num 1)) = none := rfl
  have tc : intTyOf C Γ (.binop .eqB (.name b) (.unop .neg (.num 1))) = some (.bool,256) := rfl
  simp only [hasNarrow, RawExpr.any, checkedNarrow?, tl, tc]
  rfl

/-- The generated uint call has no narrow trigger under the original full widths. -/
theorem fullwidth_uint_hasNarrow (Γ : ECtx) (a b : String)
    (ha : Semantics.lookupBy a Γ = some (.val .int 256))
    (hb : Semantics.lookupBy b Γ = some (.val .int 256)) :
    hasNarrow C Γ (.call "uint" [.binop .div (.name a)
      (.ternary (.binop .eqB (.name b) (.unop .neg (.num 1)))
        (.unop .neg (.name b)) (.name b))]) = false := by
  have tq := fullwidth_quotient_type C Γ a b ha hb
  have tb := raw_name_type C Γ b .int 256 [] hb
  have tn : intTyOf C Γ (.unop .neg (.name b)) = some (.int,256) := tb
  have tl : intTyOf C Γ (.unop .neg (.num 1)) = none := rfl
  have tc : intTyOf C Γ (.binop .eqB (.name b) (.unop .neg (.num 1))) = some (.bool,256) := rfl
  simp only [hasNarrow, RawExpr.any, checkedNarrow?, tq, tn, tl, tc, List.attach_cons, List.attach_nil, List.any_cons, List.any_nil, List.any_map]
  rfl

/-- A last sign factor inserts no intervening capture and does not invoke h. -/
theorem hoistPair_word_factor (h : RawExpr → ElabM (SProg C × RawExpr))
    (e : RawExpr) (b : String) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    let factor := RawExpr.ternary (.binop .eqB (.name b) (.unop .neg (.num 1)))
      (.num (2 ^ 256 - 1)) (.num 1)
    hoistPairWith C h e factor sc st memo =
      (do let (P,e') ← h e; pure (P,e',factor)) sc st memo := by
  dsimp only
  have power (sc' : ElabScope) (Γ : ECtx) :
      powerDataNeeded C sc' Γ (.ternary (.binop .eqB (.name b) (.unop .neg (.num 1)))
        (.num (2 ^ 256 - 1)) (.num 1)) = false := by
    simp [powerDataNeeded, RawExpr.any]
  simp only [hoistPairWith, power, captureBefore, sign_factor_hasNarrow,
    RawExpr.hasIncDec, RawExpr.hasCast, RawExpr.hasIdxLen, RawExpr.any,
    List.any_cons, List.any_nil, List.append_nil, Bool.or_false,
    Bool.and_false,
    Bool.false_eq_true, ↓reduceIte,
    bind, pure, read, readThe, MonadReaderOf.read, ReaderT.read,
    ctx, get, getThe, MonadStateOf.get, ReaderT.bind, StateT.bind,
    ReaderT.pure, StateT.pure, StateT.get, liftM,
    monadLift, MonadLift.monadLift, Except.bind, Except.pure]

/-- Word multiplication contributes no final narrow capture in any raw context. -/
theorem narrowCapture_mulW (Γ : ECtx) (a b : RawExpr)
    (k : Nat) (sc : ElabScope) (memo : CallMemo) :
    narrowCapture C (.binop .mulW a b) sc (Γ,k) memo =
      .ok ((([],.binop .mulW a b),(Γ,k)),memo) := by
  have cn : checkedNarrow? C Γ (.binop .mulW a b) = none := by
    unfold checkedNarrow?
    cases intTyOf C Γ (.binop .mulW a b) with
    | none => rfl
    | some pn =>
      rcases pn with ⟨p,n⟩
      simp [show (BinOp.mulW == BinOp.div) = false from rfl]
  have cr {α : Type} (f : ECtx → ElabM α) :
      (ctx >>= f) sc (Γ,k) memo = f Γ sc (Γ,k) memo := rfl
  simp only [narrowCapture,cr,cn]
  rfl

/-- Internal pair factoring retains the actual first-factor equation explicitly. -/
theorem hoistPair_factor_uint_with (h : RawExpr → ElabM (SProg C × RawExpr)) (Γ : ECtx) (k : Nat) (sc : ElabScope) (memo : CallMemo) (a b : String)
    (ha : Semantics.lookupBy a Γ = some (.val .int 256))
    (hb : Semantics.lookupBy b Γ = some (.val .int 256))
    (fr : h (.ternary (.binop .eqB (.name b) (.unop .neg (.num 1)))
      (.num (2 ^ 256 - 1)) (.num 1)) sc (Γ,k) memo =
        .ok ((([],.ternary (.binop .eqB (.name b) (.unop .neg (.num 1)))
          (.num (2 ^ 256 - 1)) (.num 1)),(Γ,k)),memo)) :
    let factor := RawExpr.ternary (.binop .eqB (.name b) (.unop .neg (.num 1)))
      (.num (2 ^ 256 - 1)) (.num 1)
    let word := RawExpr.call "uint" [.binop .div (.name a)
      (.ternary (.binop .eqB (.name b) (.unop .neg (.num 1)))
        (.unop .neg (.name b)) (.name b))]
    hoistPairWith C h factor word sc (Γ,k) memo =
      (do let (P,e) ← h word
          pure (P,factor,e)) sc (Γ,k) memo := by
  dsimp only
  let factor := RawExpr.ternary (.binop .eqB (.name b) (.unop .neg (.num 1)))
    (.num (2 ^ 256 - 1)) (.num 1)
  let word := RawExpr.call "uint" [.binop .div (.name a)
    (.ternary (.binop .eqB (.name b) (.unop .neg (.num 1)))
      (.unop .neg (.name b)) (.name b))]
  change hoistPairWith C h factor word sc (Γ,k) memo = (do let (P,e) ← h word; pure (P,factor,e)) sc (Γ,k) memo
  have br {α β : Type} (act : ElabM α) (f : α → ElabM β) :
      (act >>= f) sc (Γ,k) memo = (do let ((v,st),m) ← act sc (Γ,k) memo; f v sc st m) := rfl
  have rr {α : Type} (f : ElabScope → ElabM α) :
      (read >>= f) sc (Γ,k) memo = f sc sc (Γ,k) memo := rfl
  have cr {α : Type} (f : ECtx → ElabM α) :
      (ctx >>= f) sc (Γ,k) memo = f Γ sc (Γ,k) memo := rfl
  have pw : powerDataNeeded C sc Γ word = false := by simp [word, powerDataNeeded, RawExpr.any, List.attach_cons, List.attach_nil]
  have nw : hasNarrow C Γ word = false := fullwidth_uint_hasNarrow C Γ a b ha hb
  have ct : castTy? "uint" = some (.uint,256) := by
    change castTy? ⟨['u','i','n','t']⟩ = _
    unfold castTy? narrowTy?
    simp only [Correctness.Lowering.Total.FunctionTypeParserLaws.startsWith_lit]
    simp only [show ("uint" : String).length = 4 from rfl]
    simp only [show ['u','i','n','t'].take 4 = "uint".data from rfl,
      decide_true, if_true, Correctness.Lowering.Total.FunctionTypeParserLaws.Str.drop_mk]
    rw [Correctness.Lowering.Total.FunctionTypeRoundTrip.toNat?_mk]
    decide +kernel
  have inc : word.hasIncDec = false := by simp [word, RawExpr.hasIncDec, RawExpr.any, ct, List.attach_cons, List.attach_nil]
  have cast : word.hasCast = true := by simp [word, RawExpr.hasCast, RawExpr.any, ct]
  unfold hoistPairWith
  rw [br,fr]
  simp only [bind, Except.bind]
  simp only [pw, captureBefore, nw, inc, cast, List.any_cons, List.any_nil,
    Bool.or_false, Bool.false_or, Bool.and_false, Bool.or_true, Bool.true_or, Bool.false_eq_true,
    if_false, if_true, List.nil_append,
    bind, pure, read, readThe, MonadReaderOf.read, ReaderT.read,
    ctx, get, getThe, MonadStateOf.get, ReaderT.bind, StateT.bind,
    ReaderT.pure, StateT.pure, StateT.get, liftM,
    monadLift, MonadLift.monadLift, Except.bind, Except.pure]

  rfl

/-- Internal binary factoring retains the actual first-factor equation explicitly. -/
theorem hoistBinop_fullwidth_with (h : RawExpr → ElabM (SProg C × RawExpr)) (Γ : ECtx) (k : Nat) (sc : ElabScope) (memo : CallMemo) (a b : String)
    (ha : Semantics.lookupBy a Γ = some (.val .int 256))
    (hb : Semantics.lookupBy b Γ = some (.val .int 256))
    (fr : h (.ternary (.binop .eqB (.name b) (.unop .neg (.num 1)))
      (.num (2 ^ 256 - 1)) (.num 1)) sc (Γ,k) memo =
        .ok ((([],.ternary (.binop .eqB (.name b) (.unop .neg (.num 1)))
          (.num (2 ^ 256 - 1)) (.num 1)),(Γ,k)),memo)) :
    let factor := RawExpr.ternary (.binop .eqB (.name b) (.unop .neg (.num 1)))
      (.num (2 ^ 256 - 1)) (.num 1)
    let word := RawExpr.call "uint" [.binop .div (.name a)
      (.ternary (.binop .eqB (.name b) (.unop .neg (.num 1)))
        (.unop .neg (.name b)) (.name b))]
    hoistBinopWith C h .mulW word factor sc (Γ,k) memo =
      (do let (P,e) ← h word
          pure (P,RawExpr.binop .mulW e factor)) sc (Γ,k) memo := by
  dsimp only
  let factor := RawExpr.ternary (.binop .eqB (.name b) (.unop .neg (.num 1)))
    (.num (2 ^ 256 - 1)) (.num 1)
  let word := RawExpr.call "uint" [.binop .div (.name a)
    (.ternary (.binop .eqB (.name b) (.unop .neg (.num 1)))
      (.unop .neg (.name b)) (.name b))]
  change hoistBinopWith C h .mulW word factor sc (Γ,k) memo = (do let (P,e) ← h word; pure (P,RawExpr.binop .mulW e factor)) sc (Γ,k) memo
  have br {α β : Type} (act : ElabM α) (f : α → ElabM β) :
      (act >>= f) sc (Γ,k) memo = (do let ((v,st),m) ← act sc (Γ,k) memo; f v sc st m) := rfl
  have left := hoistPair_word_factor C h word b sc (Γ,k) memo
  have right := hoistPair_factor_uint_with C h Γ k sc memo a b ha hb fr
  change hoistPairWith C h word factor sc (Γ,k) memo = _ at left
  change hoistPairWith C h factor word sc (Γ,k) memo = _ at right
  unfold hoistBinopWith
  cases order : C.evalOrder.binaryLeftToRight
  all_goals simp only [Bool.false_eq_true, if_false, if_true]
  all_goals rw [br]
  · rw [right]
    simp only [br]
    cases h word sc (Γ,k) memo <;> rfl
  · rw [left]
    simp only [br]
    cases h word sc (Γ,k) memo <;> rfl

/-- A first sign factor closes structurally before the actual uint call. -/
theorem hoistPair_factor_uint (stmt : RawStmt → ElabM (SProg C))
    (depth : Nat) (Γ : ECtx) (k : Nat) (sc : ElabScope) (memo : CallMemo) (a b : String)
    (ha : Semantics.lookupBy a Γ = some (.val .int 256))
    (hb : Semantics.lookupBy b Γ = some (.val .int 256)) :
    let factor := RawExpr.ternary (.binop .eqB (.name b) (.unop .neg (.num 1)))
      (.num (2 ^ 256 - 1)) (.num 1)
    let word := RawExpr.call "uint" [.binop .div (.name a)
      (.ternary (.binop .eqB (.name b) (.unop .neg (.num 1)))
        (.unop .neg (.name b)) (.name b))]
    hoistPairWith C (hoistDepth C stmt (depth+2)) factor word sc (Γ,k) memo =
      (do let (P,e) ← hoistDepth C stmt (depth+2) word
          pure (P,factor,e)) sc (Γ,k) memo := by
  exact hoistPair_factor_uint_with C (hoistDepth C stmt (depth+2)) Γ k sc memo a b ha hb
    (fullwidth_sign_factor_hoistDepth C stmt (depth+1) Γ k sc memo b)

/-- Both actual binary schedules reduce to the uint call while preserving product positions. -/
theorem hoistBinop_fullwidth_product (stmt : RawStmt → ElabM (SProg C))
    (depth : Nat) (Γ : ECtx) (k : Nat) (sc : ElabScope) (memo : CallMemo) (a b : String)
    (ha : Semantics.lookupBy a Γ = some (.val .int 256))
    (hb : Semantics.lookupBy b Γ = some (.val .int 256)) :
    let factor := RawExpr.ternary (.binop .eqB (.name b) (.unop .neg (.num 1)))
      (.num (2 ^ 256 - 1)) (.num 1)
    let word := RawExpr.call "uint" [.binop .div (.name a)
      (.ternary (.binop .eqB (.name b) (.unop .neg (.num 1)))
        (.unop .neg (.name b)) (.name b))]
    hoistBinopWith C (hoistDepth C stmt (depth+2)) .mulW word factor sc (Γ,k) memo =
      (do let (P,e) ← hoistDepth C stmt (depth+2) word
          pure (P,RawExpr.binop .mulW e factor)) sc (Γ,k) memo := by
  exact hoistBinop_fullwidth_with C (hoistDepth C stmt (depth+2)) Γ k sc memo a b ha hb
    (fullwidth_sign_factor_hoistDepth C stmt (depth+1) Γ k sc memo b)

/-- The structural product derives factor closure and reaches only its actual call fallback. -/
theorem structural_fullwidth_product
    (record : (RawExpr → ElabM (SProg C × RawExpr)) → ElabRec C)
    (stmts : List RawStmt → ElabM (SProg C))
    (fallback : RawExpr → ElabM (SProg C × RawExpr)) (depth : Nat)
    (Γ : ECtx) (k : Nat) (sc : ElabScope) (memo : CallMemo) (a b : String)
    (ha : Semantics.lookupBy a Γ = some (.val .int 256))
    (hb : Semantics.lookupBy b Γ = some (.val .int 256)) :
    let factor := RawExpr.ternary (.binop .eqB (.name b) (.unop .neg (.num 1)))
      (.num (2 ^ 256 - 1)) (.num 1)
    let word := RawExpr.call "uint" [.binop .div (.name a)
      (.ternary (.binop .eqB (.name b) (.unop .neg (.num 1)))
        (.unop .neg (.name b)) (.name b))]
    ElabHoist.hoistFuel C record stmts fallback (depth+5) (.binop .mulW word factor)
      sc (Γ,k) memo =
      (do let (P,e) ← fallback word; pure (P,RawExpr.binop .mulW e factor)) sc (Γ,k) memo := by
  dsimp only
  let factor := RawExpr.ternary (.binop .eqB (.name b) (.unop .neg (.num 1)))
    (.num (2 ^ 256 - 1)) (.num 1)
  let word := RawExpr.call "uint" [.binop .div (.name a)
    (.ternary (.binop .eqB (.name b) (.unop .neg (.num 1)))
      (.unop .neg (.name b)) (.name b))]
  let h := ElabHoist.hoistFuel C record stmts fallback (depth+4)
  change (do
    let _ ← read
    let (P,e) ← hoistBinopWith C h .mulW word factor
    let (Q,e) ← narrowCapture C e
    pure (P++Q,e)) sc (Γ,k) memo = _
  have fr : h factor sc (Γ,k) memo = .ok ((([],factor),(Γ,k)),memo) :=
    structural_sign_factor C record stmts fallback depth Γ k sc memo b
  have call : h word = fallback word := rfl
  have pair := hoistBinop_fullwidth_with C h Γ k sc memo a b ha hb fr
  change hoistBinopWith C h .mulW word factor sc (Γ,k) memo =
    (do let (P,e) ← h word; pure (P,RawExpr.binop .mulW e factor)) sc (Γ,k) memo at pair
  have br {α β : Type} (act : ElabM α) (f : α → ElabM β) (st : ECtx × Nat) (m : CallMemo) :
      (act >>= f) sc st m = (do let ((v,st'),m') ← act sc st m; f v sc st' m') := rfl
  have rr {α : Type} (f : ElabScope → ElabM α) :
      (read >>= f) sc (Γ,k) memo = f sc sc (Γ,k) memo := rfl
  rw [rr,br,pair]
  simp only [br,call]
  cases hr : fallback word sc (Γ,k) memo with
  | error err => rfl
  | ok out =>
    rcases out with ⟨⟨⟨P,e⟩,⟨Γ',k'⟩⟩,m'⟩
    simp only [bind,Except.bind]
    simp only [pure,ReaderT.pure,StateT.pure,Except.pure]
    rw [narrowCapture_mulW]
    simp only [List.append_nil]
    rfl

/-- The actual candidate product uses its nineteen-node structural budget. -/
theorem fullwidth_product_hoistDepth (stmt : RawStmt → ElabM (SProg C))
    (depth : Nat) (Γ : ECtx) (k : Nat) (sc : ElabScope) (memo : CallMemo) (a b : String)
    (ha : Semantics.lookupBy a Γ = some (.val .int 256))
    (hb : Semantics.lookupBy b Γ = some (.val .int 256)) :
    let factor := RawExpr.ternary (.binop .eqB (.name b) (.unop .neg (.num 1)))
      (.num (2 ^ 256 - 1)) (.num 1)
    let word := RawExpr.call "uint" [.binop .div (.name a)
      (.ternary (.binop .eqB (.name b) (.unop .neg (.num 1)))
        (.unop .neg (.name b)) (.name b))]
    hoistDepth C stmt (depth+2) (.binop .mulW word factor) sc (Γ,k) memo =
      (do let (P,e) ← hoistDepth C stmt (depth+2) word
          pure (P,RawExpr.binop .mulW e factor)) sc (Γ,k) memo := by
  dsimp only
  conv =>
    lhs
    rw [hoistDepth_succ]
    unfold hoistWithCallbacks ElabHoist.namedStructural ElabHoist.hoistStructural
  simp only [RawExpr.nodes,RawExpr.nodesList]
  rw [structural_fullwidth_product C _ _ _ 14 Γ k sc memo a b ha hb]
  simp only [ElabHoist.namedClosure,hoistDepth_succ_call]

/-- The actual product candidate reaches the selected uint action with no assumed child run. -/
theorem fullwidth_product_action (stmt : RawStmt → ElabM (SProg C))
    (depth : Nat) (Γ : ECtx) (k : Nat) (sc : ElabScope) (memo : CallMemo) (a b : String)
    (ha : Semantics.lookupBy a Γ = some (.val .int 256))
    (hb : Semantics.lookupBy b Γ = some (.val .int 256))
    (ib : Idx Γ.toNCtx.ctx (.val .int))
    (htb : Γ.toNCtx.lookupTy (Var.ofName b) = some (.val .int))
    (hib : Γ.toNCtx.idx (Var.ofName b) (.val .int) = .ok ib) :
    let factor := RawExpr.ternary (.binop .eqB (.name b) (.unop .neg (.num 1)))
      (.num (2 ^ 256 - 1)) (.num 1)
    let q := RawExpr.binop .div (.name a)
      (.ternary (.binop .eqB (.name b) (.unop .neg (.num 1)))
        (.unop .neg (.name b)) (.name b))
    hoistDepth C stmt (depth+2) (.binop .mulW (.call "uint" [q]) factor) sc (Γ,k) memo =
      (do let (P,e) ← match Semantics.lookupBy "uint" C.enums with
            | some members => enumCapture C members.length q
            | none => castCapture C "uint" q
          pure (P,RawExpr.binop .mulW e factor)) sc (Γ,k) memo := by
  dsimp only
  rw [fullwidth_product_hoistDepth C stmt depth Γ k sc memo a b ha hb]
  have br {α β : Type} (act : ElabM α) (f : α → ElabM β) :
      (act >>= f) sc (Γ,k) memo = (do let ((v,st),m) ← act sc (Γ,k) memo; f v sc st m) := rfl
  rw [br,fullwidth_uint_hoist_action C stmt depth Γ k sc memo a b ha hb ib htb hib]
  cases Semantics.lookupBy "uint" C.enums <;> rfl

/-- The actual outer call reaches its node-derived twenty-layer argument and selected arm. -/
theorem hoist_fullwidth_outer (stmt : RawStmt → ElabM (SProg C))
    (Γ : ECtx) (k : Nat) (sc : ElabScope) (memo : CallMemo) (a b : String) :
    let factor := RawExpr.ternary (.binop .eqB (.name b) (.unop .neg (.num 1)))
      (.num (2 ^ 256 - 1)) (.num 1)
    let q := RawExpr.binop .div (.name a)
      (.ternary (.binop .eqB (.name b) (.unop .neg (.num 1)))
        (.unop .neg (.name b)) (.name b))
    let product := RawExpr.binop .mulW (.call "uint" [q]) factor
    hoist C stmt (.call "int" [product]) sc (Γ,k) memo =
      (do let (P,e) ← hoistDepth C stmt 20 product
          let (Q,r) ← match Semantics.lookupBy "int" C.enums with
            | some members => enumCapture C members.length e
            | none => castCapture C "int" e
          pure (P++Q,r)) sc (Γ,k) memo := by
  dsimp only
  let product := RawExpr.binop .mulW (.call "uint" [.binop .div (.name a)
    (.ternary (.binop .eqB (.name b) (.unop .neg (.num 1)))
      (.unop .neg (.name b)) (.name b))])
    (.ternary (.binop .eqB (.name b) (.unop .neg (.num 1)))
      (.num (2 ^ 256 - 1)) (.num 1))
  change hoistDepth C stmt (20+1) (.call "int" [product]) sc (Γ,k) memo = _
  have sel := select_int C sc product
  cases he : Semantics.lookupBy "int" C.enums with
  | none =>
    rw [he] at sel
    simpa only [he,ElabAgree.Conversion.Arm.capture] using
      hoistDepth_conversion C stmt 20 sc (Γ,k) memo "int" product .cast sel
  | some members =>
    rw [he] at sel
    simpa only [he,ElabAgree.Conversion.Arm.capture] using
      hoistDepth_conversion C stmt 20 sc (Γ,k) memo "int" product (.enum members.length) sel

/-- The actual full-width tree closes over both real selected capture actions. -/
theorem hoist_fullwidth_tree_closed (stmt : RawStmt → ElabM (SProg C))
    (Γ : ECtx) (k : Nat) (sc : ElabScope) (memo : CallMemo) (a b : String)
    (ha : Semantics.lookupBy a Γ = some (.val .int 256))
    (hb : Semantics.lookupBy b Γ = some (.val .int 256))
    (ib : Idx Γ.toNCtx.ctx (.val .int))
    (htb : Γ.toNCtx.lookupTy (Var.ofName b) = some (.val .int))
    (hib : Γ.toNCtx.idx (Var.ofName b) (.val .int) = .ok ib) :
    let factor := RawExpr.ternary (.binop .eqB (.name b) (.unop .neg (.num 1)))
      (.num (2 ^ 256 - 1)) (.num 1)
    let q := RawExpr.binop .div (.name a)
      (.ternary (.binop .eqB (.name b) (.unop .neg (.num 1)))
        (.unop .neg (.name b)) (.name b))
    hoist C stmt (.call "int" [.binop .mulW (.call "uint" [q]) factor]) sc (Γ,k) memo =
      (do let (P,w) ← (match Semantics.lookupBy "uint" C.enums with
            | some members => enumCapture C members.length q
            | none => castCapture C "uint" q)
          let e := RawExpr.binop .mulW w factor
          let (Q,r) ← (match Semantics.lookupBy "int" C.enums with
            | some members => enumCapture C members.length e
            | none => castCapture C "int" e)
          pure (P++Q,r)) sc (Γ,k) memo := by
  dsimp only
  rw [hoist_fullwidth_outer]
  have br {α β : Type} (act : ElabM α) (f : α → ElabM β) (st : ECtx × Nat) (m : CallMemo) :
      (act >>= f) sc st m = (do let ((v,st'),m') ← act sc st m; f v sc st' m') := rfl
  rw [br,fullwidth_product_action C stmt 18 Γ k sc memo a b ha hb ib htb hib]
  cases hu : Semantics.lookupBy "uint" C.enums
  all_goals simp only [br]
  all_goals simp only [bind_assoc]
  all_goals simp only [pure,ReaderT.pure,StateT.pure,Except.pure]
  all_goals cases Semantics.lookupBy "int" C.enums <;> simp only [br]
  all_goals rfl


/-- info: 'Solidity.UncheckedQuotRemProducerV2.sign_factor_hasNarrow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms sign_factor_hasNarrow
/-- info: 'Solidity.UncheckedQuotRemProducerV2.fullwidth_uint_hasNarrow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms fullwidth_uint_hasNarrow
/-- info: 'Solidity.UncheckedQuotRemProducerV2.hoistPair_word_factor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms hoistPair_word_factor
/-- info: 'Solidity.UncheckedQuotRemProducerV2.hoistPair_factor_uint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hoistPair_factor_uint
/-- info: 'Solidity.UncheckedQuotRemProducerV2.hoistBinop_fullwidth_product' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms hoistBinop_fullwidth_product
/-- info: 'Solidity.UncheckedQuotRemProducerV2.narrowCapture_mulW' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms narrowCapture_mulW
/-- info: 'Solidity.UncheckedQuotRemProducerV2.hoistPair_factor_uint_with' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms hoistPair_factor_uint_with
/-- info: 'Solidity.UncheckedQuotRemProducerV2.hoistBinop_fullwidth_with' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms hoistBinop_fullwidth_with
/-- info: 'Solidity.UncheckedQuotRemProducerV2.structural_fullwidth_product' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms structural_fullwidth_product
/-- info: 'Solidity.UncheckedQuotRemProducerV2.fullwidth_product_hoistDepth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms fullwidth_product_hoistDepth
/-- info: 'Solidity.UncheckedQuotRemProducerV2.fullwidth_product_action' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms fullwidth_product_action
/-- info: 'Solidity.UncheckedQuotRemProducerV2.hoist_fullwidth_outer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hoist_fullwidth_outer
/-- info: 'Solidity.UncheckedQuotRemProducerV2.hoist_fullwidth_tree_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms hoist_fullwidth_tree_closed
end Solidity.UncheckedQuotRemProducerV2

namespace Solidity.UncheckedQuotRemProducerV2
variable (C : Contract)

/-- Actual divisor-only instrumentation of the adjusted signed quotient capture. -/
theorem fullwidth_quotient_guard (Γ : NCtx) (x : Var)
    (ia ib : Idx Γ.ctx (.val .int)) :
    let divisor : Val C Γ.ctx .int :=
      .ternary (.binop .eqB rfl rfl (.simple (.local ib)) (.simple (.lit (-1) (by decide))))
        (.unop .neg rfl rfl (.simple (.local ib))) (.simple (.local ib))
    let value : Val C Γ.ctx .uint := .unop .toUint rfl rfl
      (.binop .div rfl rfl (.simple (.local ia)) divisor)
    guardStmt C (SStmt.of Γ (.declLocal .uint x (some value))) =
      [SStmt.of Γ (panicStmt 0x12 (.binop .neB rfl rfl divisor (.simple (.lit 0 (by decide))))),
       SStmt.of Γ (.declLocal .uint x (some value))] := by
  simp [guardStmt,SStmt.of,Stmt.panics,Val.panics,Val.mayHalt,Checked.divPG,
    Checked.pg,Checked.pgUnder,Checked.negRange,Checked.range,Checked.rangeI,
    BinOp.isArith,BinOp.ret,Checked.cmpI,Checked.litI]

/-- Neither actual word-product capture introduces an additional divisor guard. -/
theorem fullwidth_product_guards (Γ : NCtx) (y : Var)
    (iw : Idx Γ.ctx (.val .uint)) (ib : Idx Γ.ctx (.val .int))
    (m : Nat) (hm : PrimTy.uint.inRange (m : Int) = true) :
    let product : Val C Γ.ctx .uint := .binop .mulW rfl rfl (.simple (.local iw))
      (.ternary (.binop .eqB rfl rfl (.simple (.local ib)) (.simple (.lit (-1) (by decide))))
        (.simple (.lit (m : Int) hm)) (.simple (.lit 1 (by decide))))
    guardStmt C (SStmt.of Γ (.declLocal .uint y (some product))) =
      [SStmt.of Γ (.declLocal .uint y (some product))] ∧
    guardStmt C (SStmt.of Γ (.declLocal .int y (some (.unop .toInt rfl rfl product)))) =
      [SStmt.of Γ (.declLocal .int y (some (.unop .toInt rfl rfl product)))] := by
  simp [guardStmt,SStmt.of,Stmt.panics,Val.panics,Checked.divPG,Checked.pgUnder,Checked.pg,Checked.range,Checked.rangeU,
    BinOp.isArith]

/-- The selected enum membership statement retains its actual scope-dependent form. -/
theorem fullwidth_membership_guard (Γ : NCtx) (i : Idx Γ.ctx (.val .uint))
    (m : Nat) (hm : PrimTy.uint.inRange (m : Int) = true) (payload : Bool) :
    let c : Val C Γ.ctx .bool := .binop .lt rfl rfl (.simple (.local i)) (.simple (.lit (m : Int) hm))
    let guard : Stmt C Γ.ctx Γ.ctx := if payload then panicStmt 0x21 c else .assert c
    guardStmt C (SStmt.of Γ guard) = [SStmt.of Γ guard] := by
  cases payload <;> rfl

variable [FreshNames]

/-- Actual placement through one panic guard and two type-extending captures. -/
theorem chain_guard_two_captures (Γ : NCtx) (x y : Var) (p : PrimTy)
    (g : Val C Γ.ctx .bool) (u : Val C Γ.ctx .uint)
    (v : Val C (.val .uint::Γ.ctx) p)
    (dest : Idx (.val p::.val .uint::Γ.ctx) (.val p)) :
    let Γ1 : NCtx := (x,.val .uint)::Γ
    let Γ2 : NCtx := (y,.val p)::Γ1
    SProg.chain Γ.names Γ.ctx
      [SStmt.of Γ (panicStmt 0x12 g),SStmt.of Γ (.declLocal .uint x (some u)),
       SStmt.of Γ1 (.declLocal p y (some v)),SStmt.of Γ2 (.assignLocal dest (.simple (.local .here)))] =
      .ok ⟨Γ2.ctx,.cons (panicStmt 0x12 g) (.cons (.declLocal .uint x (some u))
        (.cons (.declLocal p y (some v)) (.cons (.assignLocal dest (.simple (.local .here))) .nil)))⟩ := by
  dsimp only
  have ng {Δ : Ctx} (names : List Var) (c : Val C Δ .bool) :
      (panicStmt 0x12 c).outNames names = names := rfl
  have nd {Δ : Ctx} (names : List Var) (q : PrimTy) (z : Var) (w : Val C Δ q) :
      (Stmt.declLocal q z (some w)).outNames names = z::names := rfl
  have na {Δ : Ctx} (names : List Var) (q : PrimTy) (i j : Idx Δ (.val q)) :
      (Stmt.assignLocal i (.simple (.local j)) : Stmt C Δ Δ).outNames names = names := rfl
  simp [SProg.chain,SStmt.place,ng,nd]
  rfl

/-- Actual enum placement retains its membership statement after the second capture. -/
theorem chain_guard_two_captures_enum (Γ : NCtx) (x y : Var)
    (g : Val C Γ.ctx .bool) (u : Val C Γ.ctx .uint)
    (v : Val C (.val .uint::Γ.ctx) .uint)
    (c : Val C (.val .uint::.val .uint::Γ.ctx) .bool) (payload : Bool)
    (dest : Idx (.val .uint::.val .uint::Γ.ctx) (.val .uint)) :
    let Γ1 : NCtx := (x,.val .uint)::Γ
    let Γ2 : NCtx := (y,.val .uint)::Γ1
    let member : Stmt C Γ2.ctx Γ2.ctx := if payload then panicStmt 0x21 c else .assert c
    SProg.chain Γ.names Γ.ctx
      [SStmt.of Γ (panicStmt 0x12 g),SStmt.of Γ (.declLocal .uint x (some u)),
       SStmt.of Γ1 (.declLocal .uint y (some v)),SStmt.of Γ2 member,
       SStmt.of Γ2 (.assignLocal dest (.simple (.local .here)))] =
      .ok ⟨Γ2.ctx,.cons (panicStmt 0x12 g) (.cons (.declLocal .uint x (some u))
        (.cons (.declLocal .uint y (some v)) (.cons member
          (.cons (.assignLocal dest (.simple (.local .here))) .nil))))⟩ := by
  dsimp only
  have ng {Δ : Ctx} (names : List Var) (code : Nat) (c : Val C Δ .bool) :
      (panicStmt code c).outNames names = names := rfl
  have nd {Δ : Ctx} (names : List Var) (q : PrimTy) (z : Var) (w : Val C Δ q) :
      (Stmt.declLocal q z (some w)).outNames names = z::names := rfl
  have na {Δ : Ctx} (names : List Var) (c : Val C Δ .bool) :
      (Stmt.assert c).outNames names = names := rfl
  cases payload <;> simp [SProg.chain,SStmt.place,ng,nd,na] <;> rfl

/-- The guarded primitive full-width capture sequence has its actual four-statement chain. -/
theorem chain_fullwidth_primitive (Γ : NCtx) (x y : Var)
    (ia ib : Idx Γ.ctx (.val .int))
    (dest : Idx (.val .int::.val .uint::Γ.ctx) (.val .int))
    (m : Nat) (hm : PrimTy.uint.inRange (m : Int) = true) :
    let Γ1 : NCtx := (x,.val .uint)::Γ
    let Γ2 : NCtx := (y,.val .int)::Γ1
    let divisor : Val C Γ.ctx .int :=
      .ternary (.binop .eqB rfl rfl (.simple (.local ib)) (.simple (.lit (-1) (by decide))))
        (.unop .neg rfl rfl (.simple (.local ib))) (.simple (.local ib))
    let word : Val C Γ.ctx .uint := .unop .toUint rfl rfl
      (.binop .div rfl rfl (.simple (.local ia)) divisor)
    let product : Val C Γ1.ctx .uint := .binop .mulW rfl rfl (.simple (.local .here))
      (.ternary (.binop .eqB rfl rfl (.simple (.local (.there ib))) (.simple (.lit (-1) (by decide))))
        (.simple (.lit (m : Int) hm)) (.simple (.lit 1 (by decide))))
    let signed : Val C Γ1.ctx .int := .unop .toInt rfl rfl product
    let guard := panicStmt 0x12 (.binop .neB rfl rfl divisor (.simple (.lit 0 (by decide))))
    SProg.chain Γ.names Γ.ctx (guardProg C
      [SStmt.of Γ (.declLocal .uint x (some word)),
       SStmt.of Γ1 (.declLocal .int y (some signed)),
       SStmt.of Γ2 (.assignLocal dest (.simple (.local .here)))]) =
      .ok ⟨Γ2.ctx,.cons guard (.cons (.declLocal .uint x (some word))
        (.cons (.declLocal .int y (some signed))
          (.cons (.assignLocal dest (.simple (.local .here))) .nil)))⟩ := by
  dsimp only
  unfold guardProg
  simp only [List.flatMap_cons,List.flatMap_nil]
  rw [fullwidth_quotient_guard C Γ x ia ib,
    (fullwidth_product_guards C ((x,.val .uint)::Γ) y .here (.there ib) m hm).2]
  have assign_guard : guardStmt C (SStmt.of ((y,.val .int)::(x,.val .uint)::Γ)
      (.assignLocal dest (.simple (.local .here)))) =
      [SStmt.of ((y,.val .int)::(x,.val .uint)::Γ)
        (.assignLocal dest (.simple (.local .here)))] := rfl
  rw [assign_guard]
  simpa only [List.append_nil,List.cons_append,List.nil_append] using
    chain_guard_two_captures C Γ x y .int
      (.binop .neB rfl rfl
        (.ternary (.binop .eqB rfl rfl (.simple (.local ib)) (.simple (.lit (-1) (by decide))))
          (.unop .neg rfl rfl (.simple (.local ib))) (.simple (.local ib)))
        (.simple (.lit 0 (by decide)))) _ _ dest

/-- The guarded enum sequence retains the membership statement in its five-statement chain. -/
theorem chain_fullwidth_enum (Γ : NCtx) (x y : Var)
    (ia ib : Idx Γ.ctx (.val .int))
    (dest : Idx (.val .uint::.val .uint::Γ.ctx) (.val .uint))
    (m n : Nat) (hm : PrimTy.uint.inRange (m : Int) = true)
    (hn : PrimTy.uint.inRange (n : Int) = true) (payload : Bool) :
    let Γ1 : NCtx := (x,.val .uint)::Γ
    let Γ2 : NCtx := (y,.val .uint)::Γ1
    let divisor : Val C Γ.ctx .int :=
      .ternary (.binop .eqB rfl rfl (.simple (.local ib)) (.simple (.lit (-1) (by decide))))
        (.unop .neg rfl rfl (.simple (.local ib))) (.simple (.local ib))
    let word : Val C Γ.ctx .uint := .unop .toUint rfl rfl
      (.binop .div rfl rfl (.simple (.local ia)) divisor)
    let product : Val C Γ1.ctx .uint := .binop .mulW rfl rfl (.simple (.local .here))
      (.ternary (.binop .eqB rfl rfl (.simple (.local (.there ib))) (.simple (.lit (-1) (by decide))))
        (.simple (.lit (m : Int) hm)) (.simple (.lit 1 (by decide))))
    let condition : Val C Γ2.ctx .bool :=
      .binop .lt rfl rfl (.simple (.local .here)) (.simple (.lit (n : Int) hn))
    let member : Stmt C Γ2.ctx Γ2.ctx := if payload then panicStmt 0x21 condition else .assert condition
    let guard := panicStmt 0x12 (.binop .neB rfl rfl divisor (.simple (.lit 0 (by decide))))
    SProg.chain Γ.names Γ.ctx (guardProg C
      [SStmt.of Γ (.declLocal .uint x (some word)),
       SStmt.of Γ1 (.declLocal .uint y (some product)),SStmt.of Γ2 member,
       SStmt.of Γ2 (.assignLocal dest (.simple (.local .here)))]) =
      .ok ⟨Γ2.ctx,.cons guard (.cons (.declLocal .uint x (some word))
        (.cons (.declLocal .uint y (some product)) (.cons member
          (.cons (.assignLocal dest (.simple (.local .here))) .nil))))⟩ := by
  dsimp only
  unfold guardProg
  simp only [List.flatMap_cons,List.flatMap_nil]
  rw [fullwidth_quotient_guard C Γ x ia ib,
    (fullwidth_product_guards C ((x,.val .uint)::Γ) y .here (.there ib) m hm).1,
    fullwidth_membership_guard C ((y,.val .uint)::(x,.val .uint)::Γ) .here n hn payload]
  have assign_guard : guardStmt C (SStmt.of ((y,.val .uint)::(x,.val .uint)::Γ)
      (.assignLocal dest (.simple (.local .here)))) =
      [SStmt.of ((y,.val .uint)::(x,.val .uint)::Γ)
        (.assignLocal dest (.simple (.local .here)))] := rfl
  rw [assign_guard]
  simpa only [List.append_nil,List.cons_append,List.nil_append] using
    chain_guard_two_captures_enum C Γ x y
      (.binop .neB rfl rfl
        (.ternary (.binop .eqB rfl rfl (.simple (.local ib)) (.simple (.lit (-1) (by decide))))
          (.unop .neg rfl rfl (.simple (.local ib))) (.simple (.local ib)))
        (.simple (.lit 0 (by decide)))) _ _ _ payload dest



end Solidity.UncheckedQuotRemProducerV2

/-- info: 'Solidity.UncheckedQuotRemProducerV2.fullwidth_quotient_guard' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.fullwidth_quotient_guard

/-- info: 'Solidity.UncheckedQuotRemProducerV2.fullwidth_product_guards' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.fullwidth_product_guards

/-- info: 'Solidity.UncheckedQuotRemProducerV2.fullwidth_membership_guard' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.fullwidth_membership_guard

/-- info: 'Solidity.UncheckedQuotRemProducerV2.chain_guard_two_captures' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.chain_guard_two_captures

/-- info: 'Solidity.UncheckedQuotRemProducerV2.chain_guard_two_captures_enum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.chain_guard_two_captures_enum

/-- info: 'Solidity.UncheckedQuotRemProducerV2.chain_fullwidth_primitive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.chain_fullwidth_primitive

/-- info: 'Solidity.UncheckedQuotRemProducerV2.chain_fullwidth_enum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.chain_fullwidth_enum

namespace Solidity.UncheckedQuotRemProducerV2
variable (C : Contract) [FreshNames]
/-- Align actual generated raw capture contexts with the derived guarded chain. -/
theorem chain_fullwidth_raw_primitive (Γ : ECtx) (k : Nat)
    (ia ib : Idx Γ.toNCtx.ctx (.val .int))
    (dest : Idx (.val .int::.val .uint::Γ.toNCtx.ctx) (.val .int))
    (m : Nat) (hm : PrimTy.uint.inRange (m : Int) = true) :
    let x := Var.fresh "se" k
    let y := Var.fresh "se" (k+1)
    let Γ1 : ECtx := (toString x,.val .uint 256)::Γ
    let Γ2 : ECtx := (toString y,.val .int 256)::Γ1
    let divisor : Val C Γ.toNCtx.ctx .int :=
      .ternary (.binop .eqB rfl rfl (.simple (.local ib)) (.simple (.lit (-1) (by decide))))
        (.unop .neg rfl rfl (.simple (.local ib))) (.simple (.local ib))
    let word : Val C Γ.toNCtx.ctx .uint := .unop .toUint rfl rfl
      (.binop .div rfl rfl (.simple (.local ia)) divisor)
    let product : Val C Γ1.toNCtx.ctx .uint := .binop .mulW rfl rfl (.simple (.local .here))
      (.ternary (.binop .eqB rfl rfl (.simple (.local (.there ib))) (.simple (.lit (-1) (by decide))))
        (.simple (.lit (m : Int) hm)) (.simple (.lit 1 (by decide))))
    let signed : Val C Γ1.toNCtx.ctx .int := .unop .toInt rfl rfl product
    let guard := panicStmt 0x12 (.binop .neB rfl rfl divisor (.simple (.lit 0 (by decide))))
    SProg.chain Γ.toNCtx.names Γ.toNCtx.ctx (guardProg C
      [SStmt.of Γ.toNCtx (.declLocal .uint x (some word)),
       SStmt.of Γ1.toNCtx (.declLocal .int y (some signed)),
       SStmt.of Γ2.toNCtx (.assignLocal dest (.simple (.local .here)))]) =
      .ok ⟨Γ2.toNCtx.ctx,.cons guard (.cons (.declLocal .uint x (some word))
        (.cons (.declLocal .int y (some signed))
          (.cons (.assignLocal dest (.simple (.local .here))) .nil)))⟩ := by
  dsimp only
  have parse (j : Nat) : Var.ofName (toString (Var.fresh "se" j)) = .fresh "se" j := by
    change (match FreshNames.parse (FreshNames.name "se" j) with
      | some (b, i) => Var.fresh b i | none => Var.user _) = _
    rw [FreshNames.roundTrip "se" (by simp) j]
  simp only [SStmt.of,ECtx.toNCtx,List.map_cons,LocalTy.toLTy]
  rw [parse k,parse (k+1)]
  have h := chain_fullwidth_primitive C Γ.toNCtx (.fresh "se" k) (.fresh "se" (k+1)) ia ib dest m hm
  dsimp only at h
  simpa only [SStmt.of,ECtx.toNCtx,List.map_cons,LocalTy.toLTy] using h

/-- Align actual generated raw capture contexts with the derived guarded chain. -/
theorem chain_fullwidth_raw_enum (Γ : ECtx) (k : Nat)
    (ia ib : Idx Γ.toNCtx.ctx (.val .int))
    (dest : Idx (.val .uint::.val .uint::Γ.toNCtx.ctx) (.val .uint))
    (m n : Nat) (hm : PrimTy.uint.inRange (m : Int) = true)
    (hn : PrimTy.uint.inRange (n : Int) = true) (payload : Bool) :
    let x := Var.fresh "se" k
    let y := Var.fresh "se" (k+1)
    let Γ1 : ECtx := (toString x,.val .uint 256)::Γ
    let Γ2 : ECtx := (toString y,.val .uint 256)::Γ1
    let divisor : Val C Γ.toNCtx.ctx .int :=
      .ternary (.binop .eqB rfl rfl (.simple (.local ib)) (.simple (.lit (-1) (by decide))))
        (.unop .neg rfl rfl (.simple (.local ib))) (.simple (.local ib))
    let word : Val C Γ.toNCtx.ctx .uint := .unop .toUint rfl rfl
      (.binop .div rfl rfl (.simple (.local ia)) divisor)
    let product : Val C Γ1.toNCtx.ctx .uint := .binop .mulW rfl rfl (.simple (.local .here))
      (.ternary (.binop .eqB rfl rfl (.simple (.local (.there ib))) (.simple (.lit (-1) (by decide))))
        (.simple (.lit (m : Int) hm)) (.simple (.lit 1 (by decide))))
    let condition : Val C Γ2.toNCtx.ctx .bool :=
      .binop .lt rfl rfl (.simple (.local .here)) (.simple (.lit (n : Int) hn))
    let member : Stmt C Γ2.toNCtx.ctx Γ2.toNCtx.ctx := if payload then panicStmt 0x21 condition else .assert condition
    let guard := panicStmt 0x12 (.binop .neB rfl rfl divisor (.simple (.lit 0 (by decide))))
    SProg.chain Γ.toNCtx.names Γ.toNCtx.ctx (guardProg C
      [SStmt.of Γ.toNCtx (.declLocal .uint x (some word)),
       SStmt.of Γ1.toNCtx (.declLocal .uint y (some product)),SStmt.of Γ2.toNCtx member,
       SStmt.of Γ2.toNCtx (.assignLocal dest (.simple (.local .here)))]) =
      .ok ⟨Γ2.toNCtx.ctx,.cons guard (.cons (.declLocal .uint x (some word))
        (.cons (.declLocal .uint y (some product)) (.cons member
          (.cons (.assignLocal dest (.simple (.local .here))) .nil))))⟩ := by
  dsimp only
  have parse (j : Nat) : Var.ofName (toString (Var.fresh "se" j)) = .fresh "se" j := by
    change (match FreshNames.parse (FreshNames.name "se" j) with
      | some (b, i) => Var.fresh b i | none => Var.user _) = _
    rw [FreshNames.roundTrip "se" (by simp) j]
  simp only [SStmt.of,ECtx.toNCtx,List.map_cons,LocalTy.toLTy]
  rw [parse k,parse (k+1)]
  have h := chain_fullwidth_enum C Γ.toNCtx (.fresh "se" k) (.fresh "se" (k+1)) ia ib dest m n hm hn payload
  dsimp only at h
  simpa only [SStmt.of,ECtx.toNCtx,List.map_cons,LocalTy.toLTy] using h

end Solidity.UncheckedQuotRemProducerV2

/-- info: 'Solidity.UncheckedQuotRemProducerV2.chain_fullwidth_raw_primitive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.chain_fullwidth_raw_primitive

/-- info: 'Solidity.UncheckedQuotRemProducerV2.chain_fullwidth_raw_enum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.chain_fullwidth_raw_enum

namespace Solidity.UncheckedQuotRemProducerV2
variable (C : Contract) [FreshNames]
theorem chain_two_guards_capture (Γ : NCtx) (x : Var) (p : PrimTy)
    (g₁ g₂ : Val C Γ.ctx .bool) (v : Val C Γ.ctx p) :
    SProg.chain Γ.names Γ.ctx
      [SStmt.of Γ (panicStmt 0x12 g₁), SStmt.of Γ (panicStmt 0x12 g₂),
        SStmt.of Γ (.declLocal p x (some v))] =
      .ok ⟨.val p :: Γ.ctx, .cons (panicStmt 0x12 g₁)
        (.cons (panicStmt 0x12 g₂) (.cons (.declLocal p x (some v)) .nil))⟩ := by
  have ng (g : Val C Γ.ctx .bool) : (panicStmt 0x12 g).outNames Γ.names = Γ.names := rfl
  simp [SProg.chain, SStmt.place, ng]
  rfl
/-- info: 'Solidity.UncheckedQuotRemProducerV2.chain_two_guards_capture' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms chain_two_guards_capture
end Solidity.UncheckedQuotRemProducerV2

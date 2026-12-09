import Solidity.Semantics.Run
import Solidity.Syntax.Elab.UncheckedQuotRemProducerV2

/-! Closed signed quotient capture computations through the existing producer actions.
These laws retain actual enum, checking and freshness branches; signed quotient
public receipts and execution preservation remain separate obligations. -/

namespace Solidity.UncheckedQuotRemProducerV2
variable (C : Contract) [FreshNames]
/- Closed widening-tree computation laws. These retain actual enum, checking and
freshness branches; they do not establish signed quotient public receipts. -/
/-- Named signed widening retains the actual freshness refusal and full result. -/
theorem castCapture_int_name (Γ : ECtx) (a : String) (n k : Nat)
    (rows : List (String × Nat)) (hn : n ≤ 256)
    (ha : Semantics.lookupBy a Γ = some (.val .int n rows))
    (ia : Idx Γ.toNCtx.ctx (.val .int))
    (hta : Γ.toNCtx.lookupTy (Var.ofName a) = some (.val .int))
    (hia : Γ.toNCtx.idx (Var.ofName a) (.val .int) = .ok ia)
    (sc : ElabScope) (memo : CallMemo) :
    castCapture C "int" (.name a) sc (Γ, k) memo = (do
      checkFresh C Γ (toString (Var.fresh "se" k))
      pure ((([SStmt.of Γ.toNCtx (.declLocal .int (.fresh "se" k)
        (some (.simple (.local ia))))], .name (toString (Var.fresh "se" k))),
        ((toString (Var.fresh "se" k), .val .int 256) :: Γ, k + 1)), memo)) := by
  rw [castCapture_run]
  have hc : castTy? "int" = some (.int, 256) := signed_cast_type 256 (by decide)
  have ht := raw_name_type C Γ a .int n rows ha
  have hi := name_check C Γ.toNCtx a .int ia hta hia
  simp only [hc, ht, RawExpr.litVal?, Bool.and_true, beq_self_eq_true, hn, decide_true,
    ↓reduceIte, bind, Except.bind, pure, Except.pure, hi]
/-- At every positive argument depth the name is transparent; actual enum priority remains. -/
theorem hoistDepth_int_name (stmt : RawStmt → ElabM (SProg C)) (depth : Nat)
    (a : String) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    hoistDepth C stmt (depth + 2) (.call "int" [.name a]) sc st memo =
      (match Semantics.lookupBy "int" C.enums with
      | some members => enumCapture C members.length (.name a)
      | none => castCapture C "int" (.name a)) sc st memo := by
  have finish (act : ElabM (SProg C × RawExpr)) :
      (act >>= fun x => pure (x.1, x.2)) sc st memo = act sc st memo := by
    cases h : act sc st memo with
    | error e =>
      simp only [bind, pure, ReaderT.bind, StateT.bind, ReaderT.pure,
        StateT.pure, Except.bind, Except.pure, h]
    | ok out =>
      rcases out with ⟨⟨⟨P, e⟩, st'⟩, m⟩
      simp only [bind, pure, ReaderT.bind, StateT.bind, ReaderT.pure,
        StateT.pure, Except.bind, Except.pure, h]
  have leaf : hoistDepth C stmt (depth + 1) (.name a) = pure ([], .name a) := rfl
  have sel := select_int C sc (.name a)
  cases he : Semantics.lookupBy "int" C.enums with
  | none =>
    rw [he] at sel
    rw [hoistDepth_conversion C stmt (depth + 1) sc st memo "int" (.name a) .cast sel]
    simp only [leaf, pure_bind, ElabAgree.Conversion.Arm.capture, he, List.nil_append]
    exact finish _
  | some members =>
    rw [he] at sel
    rw [hoistDepth_conversion C stmt (depth + 1) sc st memo "int" (.name a)
      (.enum members.length) sel]
    simp only [leaf, pure_bind, ElabAgree.Conversion.Arm.capture, he, List.nil_append]
    exact finish _
/-- A signed local cannot supply the actual unsigned enum operand check. -/
theorem int_name_uint_error (Γ : NCtx) (a : String)
    (ia : Idx Γ.ctx (.val .int))
    (hta : Γ.lookupTy (Var.ofName a) = some (.val .int))
    (hia : Γ.idx (Var.ofName a) (.val .int) = .ok ia) :
    check C Γ .uint (.name a) = .error "a int where a uint is expected" := by
  have hs := name_synth C Γ a .int ia hta hia
  rw [check, checkVia, hs]
  · rfl
  all_goals intros; contradiction

/-- Actual enum-name collision refuses before allocation; failure returns no state. -/
theorem enumCapture_int_name_error (Γ : ECtx) (a : String) (members k : Nat)
    (ia : Idx Γ.toNCtx.ctx (.val .int))
    (hta : Γ.toNCtx.lookupTy (Var.ofName a) = some (.val .int))
    (hia : Γ.toNCtx.idx (Var.ofName a) (.val .int) = .ok ia)
    (sc : ElabScope) (memo : CallMemo) :
    enumCapture C members (.name a) sc (Γ, k) memo =
      .error "a int where a uint is expected" := by
  have hc := int_name_uint_error C Γ.toNCtx a ia hta hia
  unfold enumCapture
  simp only [nctx, checkIn, hc, bind, pure, get, getThe, MonadStateOf.get,
    ReaderT.bind, StateT.bind, StateT.get, ReaderT.pure, StateT.pure,
    ElabM.lift, StateT.lift, liftM, monadLift, MonadLift.monadLift, Except.bind, Except.pure]

/-- Actual generated widening call, including enum collision and freshness errors. -/
theorem hoistDepth_int_name_run (stmt : RawStmt → ElabM (SProg C)) (depth : Nat)
    (Γ : ECtx) (a : String) (n k : Nat) (rows : List (String × Nat)) (hn : n ≤ 256)
    (ha : Semantics.lookupBy a Γ = some (.val .int n rows))
    (ia : Idx Γ.toNCtx.ctx (.val .int))
    (hta : Γ.toNCtx.lookupTy (Var.ofName a) = some (.val .int))
    (hia : Γ.toNCtx.idx (Var.ofName a) (.val .int) = .ok ia)
    (sc : ElabScope) (memo : CallMemo) :
    hoistDepth C stmt (depth + 2) (.call "int" [.name a]) sc (Γ, k) memo =
      (match Semantics.lookupBy "int" C.enums with
      | some _ => .error "a int where a uint is expected"
      | none => do
        checkFresh C Γ (toString (Var.fresh "se" k))
        pure ((([SStmt.of Γ.toNCtx (.declLocal .int (.fresh "se" k)
          (some (.simple (.local ia))))], .name (toString (Var.fresh "se" k))),
          ((toString (Var.fresh "se" k), .val .int 256) :: Γ, k + 1)), memo)) := by
  rw [hoistDepth_int_name]
  cases he : Semantics.lookupBy "int" C.enums with
  | none => exact castCapture_int_name C Γ a n k rows hn ha ia hta hia sc memo
  | some members => exact enumCapture_int_name_error C Γ a members.length k ia hta hia sc memo
/-- Actual parsed lookup after a signed capture: a collision selects the new head. -/
theorem int_capture_lookup (Γ : ECtx) (capture a : String) :
    (ECtx.toNCtx ((capture, LocalTy.val .int 256) :: Γ)).lookupTy (Var.ofName a) =
      if Var.ofName capture = Var.ofName a then some (.val .int)
      else Γ.toNCtx.lookupTy (Var.ofName a) := rfl

/-- Complete typed-slot query after capture, retaining collisions and previous errors. -/
theorem int_capture_idx (Γ : ECtx) (capture a : String) :
    (ECtx.toNCtx ((capture, LocalTy.val .int 256) :: Γ)).idx (Var.ofName a) (.val .int) =
      if Var.ofName capture = Var.ofName a then .ok .here
      else (Γ.toNCtx.idx (Var.ofName a) (.val .int)).map Idx.there := by
  change NCtx.idx ((Var.ofName capture, .val .int) :: Γ.toNCtx) (Var.ofName a) (.val .int) = _
  by_cases same : Var.ofName capture = Var.ofName a
  · rw [same]
    simp [NCtx.idx, NCtx.find]
    rfl
  · simp only [NCtx.idx, NCtx.find, same, ↓reduceDIte, ↓reduceIte]
    cases Γ.toNCtx.find (Var.ofName a) (.val .int) with
    | error e => rfl
    | ok i => rfl
/-- The two generated widening calls introduce no intervening capture or narrow guard. -/
theorem hoistPair_int_names (h : RawExpr → ElabM (SProg C × RawExpr))
    (a b : String) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    hoistPairWith C h (.call "int" [.name a]) (.call "int" [.name b]) sc st memo =
      (do let (P, a') ← h (.call "int" [.name a])
          let (Q, b') ← h (.call "int" [.name b])
          pure (P ++ Q, a', b')) sc st memo := by
  have hc : castTy? "int" = some (.int, 256) := signed_cast_type 256 (by decide)
  have power (sc' : ElabScope) (Γ : ECtx) :
      powerDataNeeded C sc' Γ (.call "int" [.name b]) = false := by
    simp [powerDataNeeded, RawExpr.any]
  have narrow (Γ : ECtx) : hasNarrow C Γ (.call "int" [.name b]) = false := by
    simp [hasNarrow, RawExpr.any, checkedNarrow?]
  have inc : (RawExpr.call "int" [.name b]).hasIncDec = false := by
    simp [RawExpr.hasIncDec, RawExpr.any, hc]
  have cast : (RawExpr.call "int" [.name b]).hasCast = true := by
    simp [RawExpr.hasCast, RawExpr.any, hc]
  simp only [hoistPairWith, power, captureBefore, narrow, inc, cast,
    List.any_cons, List.any_nil, List.append_nil, Bool.or_false, Bool.false_or,
    Bool.and_false, Bool.false_and, Bool.or_true, Bool.true_or,
    Bool.false_eq_true, Bool.true_eq, ↓reduceIte,
    bind, pure, read, readThe, MonadReaderOf.read, ReaderT.read,
    ctx, get, getThe, MonadStateOf.get, ReaderT.bind, StateT.bind,
    ReaderT.pure, StateT.pure, StateT.get, StateT.lift, liftM,
    monadLift, MonadLift.monadLift, Except.bind, Except.pure]
/-- Actual binary schedule preserves the quotient operand positions. -/
theorem hoistBinop_int_quotient (h : RawExpr → ElabM (SProg C × RawExpr))
    (a b : String) :
    hoistBinopWith C h .div (.call "int" [.name a]) (.call "int" [.name b]) =
      (if C.evalOrder.binaryLeftToRight then do
        let (P, a') ← h (.call "int" [.name a])
        let (Q, b') ← h (.call "int" [.name b])
        pure (P ++ Q, .binop .div a' b')
      else do
        let (P, b') ← h (.call "int" [.name b])
        let (Q, a') ← h (.call "int" [.name a])
        pure (P ++ Q, .binop .div a' b')) := by
  have pair (x y : String) :
      hoistPairWith C h (.call "int" [.name x]) (.call "int" [.name y]) =
        (do let (P, x') ← h (.call "int" [.name x])
            let (Q, y') ← h (.call "int" [.name y])
            pure (P ++ Q, x', y')) := by
    funext sc st memo
    exact hoistPair_int_names C h x y sc st memo
  unfold hoistBinopWith
  cases order : C.evalOrder.binaryLeftToRight <;>
    simp only [Bool.false_eq_true, Bool.true_eq, ↓reduceIte, pair, bind_assoc, pure_bind]
/-- Actual quotient arm retains its final narrowing action after binary hoisting. -/
theorem hoistWith_int_quotient (rc : ElabRec C) (a b : String) :
    hoistWith C rc (.binop .div (.call "int" [.name a]) (.call "int" [.name b])) =
      (do let (P, e) ← rc.hoistBinop .div (.call "int" [.name a]) (.call "int" [.name b])
          let (Q, e) ← narrowCapture C e
          pure (P ++ Q, e)) := by
  funext sc st memo
  rfl
/-- Structural quotient recursion reaches the same positive-depth generated calls. -/
theorem hoistDepth_int_quotient (stmt : RawStmt → ElabM (SProg C))
    (depth : Nat) (a b : String) :
    hoistDepth C stmt (depth + 1)
      (.binop .div (.call "int" [.name a]) (.call "int" [.name b])) =
      (do let (P, e) ← hoistBinopWith C (hoistDepth C stmt (depth + 1)) .div
            (.call "int" [.name a]) (.call "int" [.name b])
          let (Q, e) ← narrowCapture C e
          pure (P ++ Q, e)) := by
  conv =>
    lhs
    rw [hoistDepth_succ]
    unfold hoistWithCallbacks ElabHoist.namedStructural ElabHoist.hoistStructural
    simp only [RawExpr.nodes, RawExpr.nodesList]
    rw [ElabHoist.hoistFuel]
    simp only [ElabHoist.structural, ↓reduceIte]
    rw [hoistWith_int_quotient]
  dsimp only
  rw [hoistBinop_int_quotient, hoistBinop_int_quotient]
  cases order : C.evalOrder.binaryLeftToRight <;>
    simp only [Bool.false_eq_true, Bool.true_eq, ↓reduceIte,
      ElabHoist.hoistFuel, ElabHoist.structural, ElabHoist.namedClosure,
      hoistDepth_succ_call]
/-- Actual outer conversion uses the node-derived depth seven, with its enum priority. -/
theorem hoist_outer_quotient (stmt : RawStmt → ElabM (SProg C))
    (n : Nat) (valid : n % 8 = 0 ∧ 8 ≤ n ∧ n ≤ 256) (a b : String)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    hoist C stmt (.call (tyName .int n)
      [.binop .div (.call "int" [.name a]) (.call "int" [.name b])]) sc st memo =
      (do let (P, e) ← hoistDepth C stmt 6
            (.binop .div (.call "int" [.name a]) (.call "int" [.name b]))
          let (Q, e) ← match Semantics.lookupBy (tyName .int n) C.enums with
            | some members => enumCapture C members.length e
            | none => castCapture C (tyName .int n) e
          pure (P ++ Q, e)) sc st memo := by
  change hoistDepth C stmt (6 + 1) (.call (tyName .int n)
    [.binop .div (.call "int" [.name a]) (.call "int" [.name b])]) sc st memo = _
  have sel := select_signed_width C sc n valid
    (.binop .div (.call "int" [.name a]) (.call "int" [.name b]))
  cases he : Semantics.lookupBy (tyName .int n) C.enums with
  | none =>
    rw [he] at sel
    simpa only [he, ElabAgree.Conversion.Arm.capture] using
      hoistDepth_conversion C stmt 6 sc st memo (tyName .int n)
        (.binop .div (.call "int" [.name a]) (.call "int" [.name b])) .cast sel
  | some members =>
    rw [he] at sel
    simpa only [he, ElabAgree.Conversion.Arm.capture] using
      hoistDepth_conversion C stmt 6 sc st memo (tyName .int n)
        (.binop .div (.call "int" [.name a]) (.call "int" [.name b]))
        (.enum members.length) sel
/-- The actual widening-tree hoist is closed over existing capture actions, in either schedule. -/
theorem hoist_widening_tree_closed (stmt : RawStmt → ElabM (SProg C))
    (n : Nat) (valid : n % 8 = 0 ∧ 8 ≤ n ∧ n ≤ 256) (a b : String)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    let convert (f : String) (e : RawExpr) : ElabM (SProg C × RawExpr) :=
      match Semantics.lookupBy f C.enums with
      | some members => enumCapture C members.length e
      | none => castCapture C f e
    hoist C stmt (.call (tyName .int n)
      [.binop .div (.call "int" [.name a]) (.call "int" [.name b])]) sc st memo =
      (do let (P, e) ← if C.evalOrder.binaryLeftToRight then do
            let (P, a') ← convert "int" (.name a)
            let (Q, b') ← convert "int" (.name b)
            pure (P ++ Q, RawExpr.binop .div a' b')
          else do
            let (P, b') ← convert "int" (.name b)
            let (Q, a') ← convert "int" (.name a)
            pure (P ++ Q, RawExpr.binop .div a' b')
          let (Q, e) ← narrowCapture C e
          let (R, e) ← convert (tyName .int n) e
          pure (P ++ Q ++ R, e)) sc st memo := by
  dsimp only
  rw [hoist_outer_quotient C stmt n valid a b sc st memo]
  rw [hoistDepth_int_quotient C stmt 5 a b]
  rw [hoistBinop_int_quotient]
  have call (x : String) : hoistDepth C stmt 6 (.call "int" [.name x]) =
      (match Semantics.lookupBy "int" C.enums with
      | some members => enumCapture C members.length (.name x)
      | none => castCapture C "int" (.name x)) := by
    funext sc' st' memo'
    exact hoistDepth_int_name C stmt 4 x sc' st' memo'
  cases order : C.evalOrder.binaryLeftToRight <;>
    cases outer : Semantics.lookupBy (tyName .int n) C.enums <;>
    simp only [call, bind_assoc, pure_bind, Bool.false_eq_true, Bool.true_eq, ↓reduceIte]
/-- This widening tree is independent of the statement callback, at complete results. -/
theorem hoist_widening_tree_callback (left right : RawStmt → ElabM (SProg C))
    (n : Nat) (valid : n % 8 = 0 ∧ 8 ≤ n ∧ n ≤ 256) (a b : String)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    hoist C left (.call (tyName .int n)
      [.binop .div (.call "int" [.name a]) (.call "int" [.name b])]) sc st memo =
    hoist C right (.call (tyName .int n)
      [.binop .div (.call "int" [.name a]) (.call "int" [.name b])]) sc st memo := by
  rw [hoist_widening_tree_closed C left n valid a b sc st memo,
      hoist_widening_tree_closed C right n valid a b sc st memo]
/-- The actual final narrow-capture action is empty for named int256 operands. -/
theorem narrowCapture_int256_quotient (Γ : ECtx) (a b : String) (k : Nat)
    (ra rb : List (String × Nat))
    (ha : Semantics.lookupBy a Γ = some (.val .int 256 ra))
    (hb : Semantics.lookupBy b Γ = some (.val .int 256 rb))
    (sc : ElabScope) (memo : CallMemo) :
    narrowCapture C (.binop .div (.name a) (.name b)) sc (Γ, k) memo =
      .ok ((([], .binop .div (.name a) (.name b)), (Γ, k)), memo) := by
  have ty : intTyOf C Γ (.binop .div (.name a) (.name b)) = some (.int, 256) := by
    change joinIT (intTyOf C Γ (.name a)) (intTyOf C Γ (.name b)) = _
    rw [raw_name_type C Γ a .int 256 ra ha, raw_name_type C Γ b .int 256 rb hb]
    rfl
  have noCapture : checkedNarrow? C Γ (.binop .div (.name a) (.name b)) = none := by
    simp only [checkedNarrow?, ty]
    rfl
  unfold narrowCapture
  simp only [ctx, bind, pure, get, getThe, MonadStateOf.get, ReaderT.bind,
    StateT.bind, StateT.get, ReaderT.pure, StateT.pure, liftM, monadLift,
    MonadLift.monadLift, StateT.lift, Except.bind, Except.pure, noCapture]
/-- Actual narrow signed quotient cast, with the original checker and freshness errors. -/
theorem castCapture_narrow_quotient (Γ : ECtx) (a b : String) (n k : Nat)
    (valid : n % 8 = 0 ∧ 8 ≤ n ∧ n ≤ 256) (narrow : n < 256)
    (ra rb : List (String × Nat))
    (ha : Semantics.lookupBy a Γ = some (.val .int 256 ra))
    (hb : Semantics.lookupBy b Γ = some (.val .int 256 rb))
    (sc : ElabScope) (memo : CallMemo) :
    castCapture C (tyName .int n) (.binop .div (.name a) (.name b)) sc (Γ, k) memo =
      (do let v ← check C Γ.toNCtx .int
            (signedAt n (.unop .toUint (.binop .div (.name a) (.name b))))
          let x := Var.fresh "se" k
          checkFresh C Γ (toString x)
          pure ((([SStmt.of Γ.toNCtx (.declLocal .int x (some v))], .name (toString x)),
            ((toString x, .val .int n) :: Γ, k + 1)), memo)) := by
  have ty : intTyOf C Γ (.binop .div (.name a) (.name b)) = some (.int, 256) := by
    change joinIT (intTyOf C Γ (.name a)) (intTyOf C Γ (.name b)) = _
    rw [raw_name_type C Γ a .int 256 ra ha, raw_name_type C Γ b .int 256 rb hb]
    rfl
  have notWide : ¬256 ≤ n := by omega
  rw [castCapture_run]
  simp only [signed_cast_type n valid, ty, RawExpr.litVal?, beq_self_eq_true,
    notWide, decide_false, Bool.and_false, Bool.false_eq_true, Bool.true_eq,
    ↓reduceIte, bind, Except.bind, pure, Except.pure]
/-- Actual signed quotient synthesis on the queried slots, including coincident slots. -/
theorem int_quotient_synth (Γ : NCtx) (a b : String)
    (ia ib : Idx Γ.ctx (.val .int))
    (hta : Γ.lookupTy (Var.ofName a) = some (.val .int))
    (hia : Γ.idx (Var.ofName a) (.val .int) = .ok ia)
    (htb : Γ.lookupTy (Var.ofName b) = some (.val .int))
    (hib : Γ.idx (Var.ofName b) (.val .int) = .ok ib) :
    synth C Γ (.binop .div (.name a) (.name b)) =
      .ok (.val .int (.binop .div rfl rfl (.simple (.local ia)) (.simple (.local ib)))) := by
  have sa := name_synth C Γ a .int ia hta hia
  have ca := name_check C Γ a .int ia hta hia
  have cb := name_check C Γ b .int ib htb hib
  rw [synth]
  simp only [RawExpr.constRat?, RawExpr.isLit, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, pure_bind, bind, Except.bind, sa, TExpr.toVal?]
  simp only [ca, cb]
  rfl
  all_goals intros; contradiction

/-- The actual raw capture binding adds exactly its declared intrinsic slot.
This does not assert that later name lookup preserves an older parsed alias. -/
theorem capture_toNCtx (Γ : ECtx) (p : PrimTy) (n k : Nat) :
    ECtx.toNCtx ((toString (Var.fresh "se" k), .val p n) :: Γ) =
      (Var.fresh "se" k, .val p) :: Γ.toNCtx := by
  have name : Var.ofName (toString (Var.fresh "se" k)) = .fresh "se" k := by
    change (match FreshNames.parse (FreshNames.name "se" k) with
      | some (b, i) => Var.fresh b i | none => Var.user _) = _
    rw [FreshNames.roundTrip "se" (by simp) k]
  simp only [ECtx.toNCtx, List.map_cons, name]
  rfl
/-- Actual chaining of a capture prefix uses the extended names and full context. -/
theorem chain_decl_prefix (Γ : NCtx) (p : PrimTy) (x : Var)
    (v : Val C Γ.ctx p) (rest : SProg C) :
    SProg.chain Γ.names Γ.ctx (SStmt.of Γ (.declLocal p x (some v)) :: rest) =
      (do let ⟨final, program⟩ ← SProg.chain (x :: Γ.names) (.val p :: Γ.ctx) rest
          pure ⟨final, .cons (.declLocal p x (some v)) program⟩) := by
  simp only [SProg.chain, SStmt.place, SStmt.of]
  rfl
/-- The emitted capture declaration chains to its actual larger final context. -/
theorem chain_decl_single (Γ : NCtx) (p : PrimTy) (x : Var)
    (v : Val C Γ.ctx p) :
    SProg.chain Γ.names Γ.ctx [SStmt.of Γ (.declLocal p x (some v))] =
      .ok ⟨.val p :: Γ.ctx, .cons (.declLocal p x (some v)) .nil⟩ := by
  rw [chain_decl_prefix]
  rfl

/-- The actual unary synthesis arm follows its operand's intrinsic type. -/
theorem synth_unary (Γ : NCtx) (op : UnOp) (p : PrimTy) (e : RawExpr)
    (v : Val C Γ.ctx p) (notNeg : op ≠ .neg) (accepts : op.accepts p = true)
    (hs : synth C Γ e = .ok (.val p v)) :
    synth C Γ (.unop op e) = .ok (.val (op.ret p) (.unop op accepts rfl v)) := by
  rw [synth]
  all_goals simp_all [bind, Except.bind, TExpr.toVal?, pure, Except.pure]
  split
  · rfl
  · simp_all
/-- The existing word conversion checks the named signed quotient. -/
theorem quotient_word_check (Γ : NCtx) (a b : String)
    (ia ib : Idx Γ.ctx (.val .int))
    (hta : Γ.lookupTy (Var.ofName a) = some (.val .int))
    (hia : Γ.idx (Var.ofName a) (.val .int) = .ok ia)
    (htb : Γ.lookupTy (Var.ofName b) = some (.val .int))
    (hib : Γ.idx (Var.ofName b) (.val .int) = .ok ib) :
    check C Γ .uint (.unop .toUint (.binop .div (.name a) (.name b))) =
      .ok (.unop .toUint rfl rfl (.binop .div rfl rfl (.simple (.local ia)) (.simple (.local ib)))) := by
  have hs := synth_unary C Γ .toUint .int _ _ (by decide) rfl
    (int_quotient_synth C Γ a b ia ib hta hia htb hib)
  rw [check, checkVia, hs]
  rfl
  all_goals intros; simp_all
/-- A natural-number literal is checked by the existing literal range test. -/
theorem literal_check (Γ : NCtx) (p : PrimTy) (k : Nat)
    (range : p.inRange (k : Int) = true) :
    check C Γ p (.num k) = .ok (.simple (.lit (k : Int) range)) := by
  have hl : litAt C Γ p (k : Int) = .ok (.lit (k : Int) range) := by
    unfold litAt
    split
    · rfl
    · simp_all
  simp [check, hl, bind, Except.bind, pure, Except.pure]

/-- Nonliteral uint input followed by a literal uses the actual binary synthesis arm. -/
theorem synth_uint_literal_op (Γ : NCtx) (op : BinOp) (e : RawExpr)
    (v : Val C Γ.ctx .uint) (k : Nat)
    (range : PrimTy.uint.inRange (k : Int) = true)
    (accepts : op.accepts .uint = true)
    (plain : op = .addW ∨ op = .mod ∨ op = .subW)
    (nonlit : e.isLit = false) (nonconst : e.constRat? = none)
    (hs : synth C Γ e = .ok (.val .uint v))
    (hc : check C Γ .uint e = .ok v) :
    synth C Γ (.binop op e (.num k)) =
      .ok (.val (op.ret .uint) (.binop op accepts rfl v (.simple (.lit (k : Int) range)))) := by
  have lit := literal_check C Γ .uint k range
  rcases plain with rfl | rfl | rfl <;> rw [synth] <;>
    simp_all [RawExpr.constRat?, bind, Option.bind, Except.bind, TExpr.toVal?, pure, Except.pure]
  all_goals rfl
/-- A nonliteral binary expression is checked through its actual synthesized value. -/
theorem check_binary_value (Γ : NCtx) (p : PrimTy) (op : BinOp) (a b : RawExpr)
    (v : Val C Γ.ctx p) (nonlit : a.isLit = false) (nonconst : a.constRat? = none)
    (hs : synth C Γ (.binop op a b) = .ok (.val p v)) :
    check C Γ p (.binop op a b) = .ok v := by
  rw [check]
  simp only [RawExpr.constRat?, nonconst, bind, Option.bind, nonlit, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte, Except.bind, pure, Except.pure]
  rw [checkVia, hs]
  simp [bind, Except.bind, TExpr.toVal?, pure, Except.pure]
/-- A non-negating unary expression is checked through its actual synthesized value. -/
theorem check_unary_value (Γ : NCtx) (p : PrimTy) (op : UnOp) (e : RawExpr)
    (v : Val C Γ.ctx p) (notNeg : op ≠ .neg)
    (hs : synth C Γ (.unop op e) = .ok (.val p v)) :
    check C Γ p (.unop op e) = .ok v := by
  rw [check, checkVia, hs]
  simp [bind, Except.bind, TExpr.toVal?, pure, Except.pure]
  all_goals intros; simp_all
/-- Actual checking of the generated signed narrowing formula below 256 bits. -/
theorem signedAt_quotient_check (Γ : NCtx) (a b : String) (n : Nat)
    (narrow : n < 256) (ia ib : Idx Γ.ctx (.val .int))
    (hta : Γ.lookupTy (Var.ofName a) = some (.val .int))
    (hia : Γ.idx (Var.ofName a) (.val .int) = .ok ia)
    (htb : Γ.lookupTy (Var.ofName b) = some (.val .int))
    (hib : Γ.idx (Var.ofName b) (.val .int) = .ok ib) :
    let half : Val C Γ.ctx .uint := .simple (.lit ((2 ^ (n-1) : Nat) : Int)
      (PrimTy.inRange_uint_of_lt (Nat.pow_lt_pow_right (by decide) (by omega : n-1 < 256))))
    let modulus : Val C Γ.ctx .uint := .simple (.lit ((2 ^ n : Nat) : Int)
      (PrimTy.inRange_uint_of_lt (Nat.pow_lt_pow_right (by decide) narrow)))
    check C Γ .int (signedAt n (.unop .toUint (.binop .div (.name a) (.name b)))) =
      .ok (.unop .toInt rfl rfl (.binop .subW rfl rfl
        (.binop .mod rfl rfl (.binop .addW rfl rfl
          (.unop .toUint rfl rfl (.binop .div rfl rfl (.simple (.local ia)) (.simple (.local ib))))
          half) modulus) half)) := by
  have halfRange := PrimTy.inRange_uint_of_lt
    (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : n-1 < 256))
  have modRange := PrimTy.inRange_uint_of_lt
    (Nat.pow_lt_pow_right (by decide : 1 < 2) narrow)
  let q : RawExpr := .binop .div (.name a) (.name b)
  let w : RawExpr := .unop .toUint q
  have qs := int_quotient_synth C Γ a b ia ib hta hia htb hib
  have ws := synth_unary C Γ .toUint .int q _ (by decide) rfl qs
  have wc := check_unary_value C Γ .uint .toUint q _ (by decide) ws
  have ps := synth_uint_literal_op C Γ .addW w _ (2^(n-1)) halfRange
    rfl (Or.inl rfl) rfl rfl ws wc
  have pc := check_binary_value C Γ .uint .addW w (.num (2^(n-1))) _ rfl rfl ps
  let plus : RawExpr := .binop .addW w (.num (2^(n-1)))
  have ms := synth_uint_literal_op C Γ .mod plus _ (2^n) modRange
    rfl (Or.inr (Or.inl rfl)) rfl rfl ps pc
  have mc := check_binary_value C Γ .uint .mod plus (.num (2^n)) _ rfl rfl ms
  let cut : RawExpr := .binop .mod plus (.num (2^n))
  have ss := synth_uint_literal_op C Γ .subW cut _ (2^(n-1)) halfRange
    rfl (Or.inr (Or.inr rfl)) rfl rfl ms mc
  have out := synth_unary C Γ .toInt .uint (.binop .subW cut (.num (2^(n-1)))) _
    (by decide) rfl ss
  have final := check_unary_value C Γ .int .toInt _ _ (by decide) out
  simpa only [signedAt, show ¬256 ≤ n by omega, ↓reduceIte, q, w, plus, cut] using final
/-- The actual outer narrowing capture checks the quotient, retaining freshness refusal and full state. -/
theorem castCapture_signed_quotient_checked (Γ : ECtx) (a b : String) (n k : Nat)
    (valid : n % 8 = 0 ∧ 8 ≤ n ∧ n ≤ 256) (narrow : n < 256)
    (ra rb : List (String × Nat))
    (ha : Semantics.lookupBy a Γ = some (.val .int 256 ra))
    (hb : Semantics.lookupBy b Γ = some (.val .int 256 rb))
    (ia ib : Idx Γ.toNCtx.ctx (.val .int))
    (hta : Γ.toNCtx.lookupTy (Var.ofName a) = some (.val .int))
    (hia : Γ.toNCtx.idx (Var.ofName a) (.val .int) = .ok ia)
    (htb : Γ.toNCtx.lookupTy (Var.ofName b) = some (.val .int))
    (hib : Γ.toNCtx.idx (Var.ofName b) (.val .int) = .ok ib)
    (sc : ElabScope) (memo : CallMemo) :
    let half : Val C Γ.toNCtx.ctx .uint := .simple (.lit ((2 ^ (n-1) : Nat) : Int)
      (PrimTy.inRange_uint_of_lt (Nat.pow_lt_pow_right (by decide) (by omega : n-1 < 256))))
    let modulus : Val C Γ.toNCtx.ctx .uint := .simple (.lit ((2 ^ n : Nat) : Int)
      (PrimTy.inRange_uint_of_lt (Nat.pow_lt_pow_right (by decide) narrow)))
    let value : Val C Γ.toNCtx.ctx .int := .unop .toInt rfl rfl (.binop .subW rfl rfl
      (.binop .mod rfl rfl (.binop .addW rfl rfl
        (.unop .toUint rfl rfl (.binop .div rfl rfl (.simple (.local ia)) (.simple (.local ib))))
        half) modulus) half)
    castCapture C (tyName .int n) (.binop .div (.name a) (.name b)) sc (Γ, k) memo =
      (do let x := Var.fresh "se" k
          checkFresh C Γ (toString x)
          pure ((([SStmt.of Γ.toNCtx (.declLocal .int x (some value))], .name (toString x)),
            ((toString x, .val .int n) :: Γ, k + 1)), memo)) := by
  dsimp only
  rw [castCapture_narrow_quotient C Γ a b n k valid narrow ra rb ha hb sc memo]
  rw [signedAt_quotient_check C Γ.toNCtx a b n narrow ia ib hta hia htb hib]
  rfl

/-- Actual preprocessing reaches the full-width tree and retains the complete existing
post-hoist continuation. No hoist result, shape-check success or emission is assumed. -/
theorem preprocess_int_div_fullwidth (rc : ElabRec C) (Γ : ECtx) (d a b : String)
    (k : Nat) (sc : ElabScope) (memo : CallMemo)
    (unc : sc.unchecked = true)
    (hd : Semantics.lookupBy d Γ = some (.val .int 256))
    (ha : Semantics.lookupBy a Γ = some (.val .int 256))
    (hb : Semantics.lookupBy b Γ = some (.val .int 256)) :
    elabStmtPWith C rc (.assign (.name d) (.binop .div (.name a) (.name b))) sc (Γ, k) memo =
      (do
        let (P, s) ← rc.hoistStmt (.assign (.name d) (.call "int" [.binop .mulW
          (.call "uint" [.binop .div (.name a)
            (.ternary (.binop .eqB (.name b) (.unop .neg (.num 1)))
              (.unop .neg (.name b)) (.name b))])
          (.ternary (.binop .eqB (.name b) (.unop .neg (.num 1)))
            (.num (2 ^ 256 - 1)) (.num 1))]))
        let Γ' ← ctx
        match s with
        | .declStorage T _ (some e) | .declMemory T _ (some e) =>
          ElabM.lift (shapeCheck C Γ' (← ElabM.lift (elabTyW C T)).2 e)
        | .assign l r =>
          if (widthPath? C Γ' l).any (fun (entry : List (String × Nat) × String × Ty) => entry.2.2 matches .ref _) then
            match synth C Γ'.toNCtx l with
            | .ok (.path (.ref _) (.loc _)) => ElabM.lift (storageCopyShape C Γ' (placeShape C Γ' l) r)
            | _ => ElabM.lift (shapeCheck C Γ' (placeShape C Γ' l) r)
        | _ => pure ()
        let Q ← rc.elabStmt1 s
        match s with
        | .declStorage T x _ | .declMemory T x _ | .declStoragePush T x _ =>
          declareShape x (← ElabM.lift (elabTyW C T)).2
        | _ => pure ()
        pure (P ++ Q)) sc (Γ, k) memo := by
  let raw := RawStmt.assign (.name d)
    (.binop .div (.name a) (.name b))
  have fuel (e : RawExpr) : ∃ q, RawExpr.mapMSlack + e.fuel = (q + 1) + 1 := by
    refine ⟨RawExpr.mapMSlack + e.fuel - 2, ?_⟩
    unfold RawExpr.mapMSlack
    omega
  have on (fs : List (Name × FunDecl)) (x : String) :
      RawExpr.orderNamed fs (.name x) = .ok (.name x) := by
    unfold RawExpr.orderNamed RawExpr.mapM
    obtain ⟨q, hq⟩ := fuel (.name x)
    rw [hq]; rfl
  have ob (fs : List (Name × FunDecl)) (op : BinOp) :
      RawExpr.orderNamed fs (.binop op (.name a) (.name b)) =
        .ok (.binop op (.name a) (.name b)) := by
    unfold RawExpr.orderNamed RawExpr.mapM
    obtain ⟨q, hq⟩ := fuel (.binop op (.name a) (.name b))
    rw [hq]; rfl
  have ordered (fs : List (Name × FunDecl)) : raw.mapExprsM (RawExpr.orderNamed fs) = .ok raw := by
    simp only [raw, RawStmt.mapExprsM, on, ob]
    rfl
  have functions : raw.mapExprsM (fnPure C Γ) = .ok raw := by
    simp [raw, RawStmt.mapExprsM, fnPure_binop, fnPure_other]
    rfl
  have bd : bytesOf? C Γ (.name d) = none := by
    simp [bytesOf?_name, hd, localBytes?, LocalTy.shape, Semantics.lookupBy]
  have bytes : bytesStmt C Γ raw = .ok raw := by
    simp [bytesStmt, raw, RawStmt.mapExprsM, bytesPure_binop,
      bytesPure_other, bd, toBytesAt?]; rfl
  let rewritten := RawStmt.assign (.name d) (.call "int" [.binop .mulW
    (.call "uint" [.binop .div (.name a)
      (.ternary (.binop .eqB (.name b) (.unop .neg (.num 1)))
        (.unop .neg (.name b)) (.name b))])
    (.ternary (.binop .eqB (.name b) (.unop .neg (.num 1)))
      (.num (2 ^ 256 - 1)) (.num 1))])
  have narrowed : raw.mapExprsM (narrowPure C sc.unchecked Γ) = .ok rewritten := by
    have hn := narrow_int_quotrem C true false Γ a b 256 ha hb
    simp only [Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte, Nat.lt_irrefl] at hn
    simp only [raw, rewritten, RawStmt.mapExprsM, unc, narrowPure_other, hn, pure_bind]
    rfl
  have wp (x : String) (hx : Semantics.lookupBy x Γ = some (.val .int 256)) :
      widthPath? C Γ (.name x) = none := by simp [widthPath?, hx]
  have wd := wp d hd
  have ua : narrowWhole C Γ (.name a) = false := by simp [narrowWhole, placeShape, wp a ha]
  have ub : narrowWhole C Γ (.name b) = false := by simp [narrowWhole, placeShape, wp b hb]
  have ud : narrowWhole C Γ (.name d) = false := by simp [narrowWhole, placeShape, wd]
  have read_run {α : Type} (f : ElabScope → ElabM α) :
      ((read : ElabM ElabScope) >>= f) sc (Γ, k) memo = f sc sc (Γ, k) memo := rfl
  have ctx_run {α : Type} (f : ECtx → ElabM α) :
      (ctx >>= f) sc (Γ, k) memo = f Γ sc (Γ, k) memo := rfl
  have lift_ok {α : Type} (x : α) : ElabM.lift (.ok x) = (pure x : ElabM α) := rfl
  change elabStmtPWith C rc raw sc (Γ, k) memo = _
  unfold elabStmtPWith
  simp only [raw, pure_bind, Bool.false_eq_true, ↓reduceIte]
  dsimp only [raw] at ordered functions bytes narrowed
  simp only [read_run, ordered, lift_ok, pure_bind]
  simp only [read_run, ctx_run, pure_bind, functions, bytes, lift_ok, ite_self]
  simp only [Bool.false_eq_true, ↓reduceIte, ctx_run, wd, Option.any]
  simp only [RawStmt.exprs, List.map_cons, List.map_nil, List.forIn_cons,
    List.forIn_nil, Bool.false_eq_true, ↓reduceIte, narrowWholeUse?_name,
    narrowWholeUse?_binop, ud, ua, ub, Option.orElse, pure_bind,
    read_run, ctx_run, narrowed, lift_ok, bind_pure_comp]
  rfl

/-- The actual freshness action excludes an existing raw binding at that spelling. -/
theorem checkFresh_lookup_none (Γ : ECtx) (x : String)
    (fresh : checkFresh C Γ x = .ok ()) : Semantics.lookupBy x Γ = none := by
  cases found : Semantics.lookupBy x Γ with
  | none => rfl
  | some t => simp [checkFresh, found] at fresh
/-- Successful freshness preserves every existing raw lookup after adding the capture.
This is exact-string preservation, not a parsed-name separation claim. -/
theorem lookup_after_fresh (Γ : ECtx) (x d : String) (capture old : LocalTy)
    (hd : Semantics.lookupBy d Γ = some old) (fresh : checkFresh C Γ x = .ok ()) :
    Semantics.lookupBy d ((x, capture) :: Γ) = some old := by
  have absent := checkFresh_lookup_none C Γ x fresh
  have ne : d ≠ x := by
    intro same
    subst d
    rw [hd] at absent
    contradiction
  simp [Semantics.lookupBy, ne, hd]

/-- At full raw width the named postlude is empty even when primitive signs differ. -/
theorem narrowPost_name_fullwidth (Γ : ECtx) (d r : String) (p q : PrimTy) (k : Nat)
    (rd rr : List (String × Nat))
    (hd : Semantics.lookupBy d Γ = some (.val p 256 rd))
    (hr : Semantics.lookupBy r Γ = some (.val q 256 rr)) (sc : ElabScope) (memo : CallMemo) :
    narrowPost C (.name d) (.name r) sc (Γ,k) memo = .ok (([],(Γ,k)),memo) := by
  have tr := raw_name_type C Γ r q 256 rr hr
  have fit : fitCheck C Γ p 256 (.name r) = .ok () := by
    simp [fitCheck]
    rfl
  have cn : checkedNarrow? C Γ (.name r) = none := rfl
  have hc {α : Type} (f : ECtx → ElabM α) :
      (ctx >>= f) sc (Γ,k) memo = f Γ sc (Γ,k) memo := rfl
  unfold narrowPost
  simp only [hc,raw_name_type C Γ d p 256 rd hd,fit,cn,tr]
  rfl

/-- Actual named full-width assignment retains the RHS checker and all its errors.
Raw primitive metadata and the selected intrinsic destination type remain separate. -/
theorem name_assignment_fullwidth_run (Γ : ECtx) (d r : String)
    (pd pr p : PrimTy) (k : Nat) (rd rr : List (String × Nat))
    (hd : Semantics.lookupBy d Γ = some (.val pd 256 rd))
    (hr : Semantics.lookupBy r Γ = some (.val pr 256 rr))
    (id : Idx Γ.toNCtx.ctx (.val p))
    (htd : Γ.toNCtx.lookupTy (Var.ofName d) = some (.val p))
    (hid : Γ.toNCtx.idx (Var.ofName d) (.val p) = .ok id)
    (rc : ElabRec C) (sc : ElabScope) (memo : CallMemo) :
    elabStmt1With C rc (.assign (.name d) (.name r)) sc (Γ,k) memo = (do
      let v ← check C Γ.toNCtx p (.name r)
      pure (([SStmt.of Γ.toNCtx (.assignLocal id v)],(Γ,k)),memo)) := by
  have run_bind {α β : Type} (x : ElabM α) (f : α → ElabM β) :
      (x >>= f) sc (Γ,k) memo = (do let ((v,st),m) ← x sc (Γ,k) memo; f v sc st m) := rfl
  have bind_ok {α β : Type} (x : α) (f : α → Except String β) :
      (Except.ok x >>= f) = f x := rfl
  have hg : (get : ElabM (ECtx × Nat)) sc (Γ,k) memo = .ok (((Γ,k),(Γ,k)),memo) := rfl
  have hp {α : Type} (x : α) :
      (pure x : ElabM α) sc (Γ,k) memo = .ok ((x,(Γ,k)),memo) := rfl
  have lift_ok {α : Type} (x : α) : ElabM.lift (.ok x) = (pure x : ElabM α) := rfl
  have post := narrowPost_name_fullwidth C Γ d r pd pr k rd rr hd hr sc memo
  have hs := name_synth C Γ.toNCtx d p id htd hid
  unfold elabStmt1With
  simp only [run_bind,post,bind_ok]
  simp only [synthM,nctx,pure_bind,run_bind,hg,bind_ok,hs,lift_ok,hp,checkIn]
  cases check C Γ.toNCtx p (.name r) <;> rfl

/-- A new scalar head is the actual typed index for any parsed-equal spelling. -/
theorem scalar_capture_idx_same (Γ : ECtx) (x d : String) (p : PrimTy) (n : Nat)
    (same : Var.ofName x = Var.ofName d) :
    (ECtx.toNCtx ((x,LocalTy.val p n)::Γ)).idx (Var.ofName d) (.val p) = .ok .here := by
  change NCtx.idx ((Var.ofName x,.val p)::Γ.toNCtx) (Var.ofName d) (.val p) = _
  rw [same]
  simp [NCtx.idx,NCtx.find]
  rfl

/-- A nonmatching scalar head preserves the previous query, including any error. -/
theorem scalar_capture_idx_ne (Γ : ECtx) (x d : String) (p q : PrimTy) (n : Nat)
    (different : Var.ofName x ≠ Var.ofName d) :
    (ECtx.toNCtx ((x,LocalTy.val p n)::Γ)).idx (Var.ofName d) (.val q) =
      (Γ.toNCtx.idx (Var.ofName d) (.val q)).map Idx.there := by
  change NCtx.idx ((Var.ofName x,.val p)::Γ.toNCtx) (Var.ofName d) (.val q) = _
  simp only [NCtx.idx,NCtx.find,different,↓reduceDIte]
  cases Γ.toNCtx.find (Var.ofName d) (.val q) <;> rfl

/-- Checking a named scalar at a different primitive type preserves the real refusal. -/
theorem name_check_other (Γ : NCtx) (x : String) (p q : PrimTy)
    (i : Idx Γ.ctx (.val q))
    (ht : Γ.lookupTy (Var.ofName x) = some (.val q))
    (hi : Γ.idx (Var.ofName x) (.val q) = .ok i) (different : q ≠ p) :
    check C Γ p (.name x) = .error s!"a {q.toStr} where a {p.toStr} is expected" := by
  rw [check,checkVia,name_synth C Γ x q i ht hi]
  simp only [bind,Except.bind,TExpr.toVal?,different,↓reduceDIte]
  rfl
  all_goals intros; contradiction

/-- Raw widths do not affect the actual newest parsed-name type lookup. -/
theorem scalar_capture_lookup (Γ : ECtx) (x d : String) (p : PrimTy) (n : Nat) :
    (ECtx.toNCtx ((x,LocalTy.val p n)::Γ)).lookupTy (Var.ofName d) =
      if Var.ofName x = Var.ofName d then some (.val p) else Γ.toNCtx.lookupTy (Var.ofName d) := rfl

/-- The actual final assignment after uint and scalar captures retains all destination
collision branches and the checker at the type of the selected destination. -/
theorem assignment_after_uint_scalar (Γ : ECtx) (d x y : String) (p : PrimTy) (k : Nat)
    (rows : List (String × Nat))
    (hd : Semantics.lookupBy d Γ = some (.val .int 256 rows))
    (fx : checkFresh C Γ x = .ok ())
    (fy : checkFresh C ((x,.val .uint 256)::Γ) y = .ok ())
    (id : Idx Γ.toNCtx.ctx (.val .int))
    (htd : Γ.toNCtx.lookupTy (Var.ofName d) = some (.val .int))
    (hid : Γ.toNCtx.idx (Var.ofName d) (.val .int) = .ok id)
    (rc : ElabRec C) (sc : ElabScope) (memo : CallMemo) :
    let after : ECtx := (y,.val p 256)::(x,.val .uint 256)::Γ
    elabStmt1With C rc (.assign (.name d) (.name y)) sc (after,k) memo =
      (if Var.ofName y = Var.ofName d then
        .ok (([SStmt.of after.toNCtx (.assignLocal .here (.simple (.local .here)))],(after,k)),memo)
      else if Var.ofName x = Var.ofName d then do
        let v ← check C after.toNCtx .uint (.name y)
        pure (([SStmt.of after.toNCtx (.assignLocal (.there .here) v)],(after,k)),memo)
      else do
        let v ← check C after.toNCtx .int (.name y)
        pure (([SStmt.of after.toNCtx (.assignLocal (.there (.there id)) v)],(after,k)),memo)) := by
  dsimp only
  let after : ECtx := (y,.val p 256)::(x,.val .uint 256)::Γ
  have hd' : Semantics.lookupBy d after = some (.val .int 256 rows) :=
    lookup_after_fresh C _ y d _ _ (lookup_after_fresh C Γ x d _ _ hd fx) fy
  have hyraw : Semantics.lookupBy y after = some (.val p 256) := by simp [after,Semantics.lookupBy]
  have hty : after.toNCtx.lookupTy (Var.ofName y) = some (.val p) := by
    simp only [after,scalar_capture_lookup,↓reduceIte]
  have hiy : after.toNCtx.idx (Var.ofName y) (.val p) = .ok .here :=
    scalar_capture_idx_same _ y y p 256 rfl
  have run (q : PrimTy) (i : Idx after.toNCtx.ctx (.val q))
      (ht : after.toNCtx.lookupTy (Var.ofName d) = some (.val q))
      (hi : after.toNCtx.idx (Var.ofName d) (.val q) = .ok i) :=
    name_assignment_fullwidth_run C after d y .int p q k rows [] hd' hyraw i ht hi rc sc memo
  by_cases hy : Var.ofName y = Var.ofName d
  · simp only [hy,↓reduceIte]
    rw [run p .here (by simp only [after,scalar_capture_lookup,hy,↓reduceIte])
      (scalar_capture_idx_same _ y d p 256 hy), name_check C after.toNCtx y p .here hty hiy]
    rfl
  · simp only [hy,↓reduceIte]
    by_cases hx : Var.ofName x = Var.ofName d
    · simp only [hx,↓reduceIte]
      apply run .uint (.there .here)
      · simp only [after,scalar_capture_lookup,hy,hx,↓reduceIte]
      · rw [scalar_capture_idx_ne _ y d p .uint 256 hy,
          scalar_capture_idx_same Γ x d .uint 256 hx]
        rfl
    · simp only [hx,↓reduceIte]
      apply run .int (.there (.there id))
      · simp only [after,scalar_capture_lookup,hy,hx,htd,↓reduceIte]
      · rw [scalar_capture_idx_ne _ y d p .int 256 hy,
          scalar_capture_idx_ne Γ x d .uint .int 256 hx,hid]
        rfl

/-- Primitive signed-result assignment succeeds at a signed selected destination and
retains the exact type refusal when the older uint capture shadows it. -/
theorem assignment_after_uint_int (Γ : ECtx) (d x y : String) (k : Nat)
    (rows : List (String × Nat))
    (hd : Semantics.lookupBy d Γ = some (.val .int 256 rows))
    (fx : checkFresh C Γ x = .ok ())
    (fy : checkFresh C ((x,.val .uint 256)::Γ) y = .ok ())
    (id : Idx Γ.toNCtx.ctx (.val .int))
    (htd : Γ.toNCtx.lookupTy (Var.ofName d) = some (.val .int))
    (hid : Γ.toNCtx.idx (Var.ofName d) (.val .int) = .ok id)
    (rc : ElabRec C) (sc : ElabScope) (memo : CallMemo) :
    let after : ECtx := (y,.val .int 256)::(x,.val .uint 256)::Γ
    elabStmt1With C rc (.assign (.name d) (.name y)) sc (after,k) memo =
      (if Var.ofName y = Var.ofName d then
        .ok (([SStmt.of after.toNCtx (.assignLocal .here (.simple (.local .here)))],(after,k)),memo)
      else if Var.ofName x = Var.ofName d then .error "a int where a uint is expected"
      else .ok (([SStmt.of after.toNCtx (.assignLocal (.there (.there id))
        (.simple (.local .here)))],(after,k)),memo)) := by
  dsimp only
  let after : ECtx := (y,.val .int 256)::(x,.val .uint 256)::Γ
  have ht : after.toNCtx.lookupTy (Var.ofName y) = some (.val .int) := by
    simp only [after,scalar_capture_lookup,↓reduceIte]
  have hi : after.toNCtx.idx (Var.ofName y) (.val .int) = .ok .here :=
    scalar_capture_idx_same _ y y .int 256 rfl
  rw [assignment_after_uint_scalar C Γ d x y .int k rows hd fx fy id htd hid rc sc memo]
  by_cases hy : Var.ofName y = Var.ofName d
  · simp only [hy,↓reduceIte]
  · simp only [hy,↓reduceIte]
    by_cases hx : Var.ofName x = Var.ofName d
    · simp only [hx,↓reduceIte]
      rw [name_check_other C after.toNCtx y .uint .int .here ht hi (by decide)]
      rfl
    · simp only [hx,↓reduceIte]
      rw [name_check C after.toNCtx y .int .here ht hi]
      rfl

/-- Outer-enum uint-result assignment follows actual destination shadowing; without
such a uint destination it preserves the exact uint-to-int checker refusal. -/
theorem assignment_after_two_uint (Γ : ECtx) (d x y : String) (k : Nat)
    (rows : List (String × Nat))
    (hd : Semantics.lookupBy d Γ = some (.val .int 256 rows))
    (fx : checkFresh C Γ x = .ok ())
    (fy : checkFresh C ((x,.val .uint 256)::Γ) y = .ok ())
    (id : Idx Γ.toNCtx.ctx (.val .int))
    (htd : Γ.toNCtx.lookupTy (Var.ofName d) = some (.val .int))
    (hid : Γ.toNCtx.idx (Var.ofName d) (.val .int) = .ok id)
    (rc : ElabRec C) (sc : ElabScope) (memo : CallMemo) :
    let after : ECtx := (y,.val .uint 256)::(x,.val .uint 256)::Γ
    elabStmt1With C rc (.assign (.name d) (.name y)) sc (after,k) memo =
      (if Var.ofName y = Var.ofName d then
        .ok (([SStmt.of after.toNCtx (.assignLocal .here (.simple (.local .here)))],(after,k)),memo)
      else if Var.ofName x = Var.ofName d then
        .ok (([SStmt.of after.toNCtx (.assignLocal (.there .here) (.simple (.local .here)))],(after,k)),memo)
      else .error "a uint where a int is expected") := by
  dsimp only
  let after : ECtx := (y,.val .uint 256)::(x,.val .uint 256)::Γ
  have ht : after.toNCtx.lookupTy (Var.ofName y) = some (.val .uint) := by
    simp only [after,scalar_capture_lookup,↓reduceIte]
  have hi : after.toNCtx.idx (Var.ofName y) (.val .uint) = .ok .here :=
    scalar_capture_idx_same _ y y .uint 256 rfl
  rw [assignment_after_uint_scalar C Γ d x y .uint k rows hd fx fy id htd hid rc sc memo]
  by_cases hy : Var.ofName y = Var.ofName d
  · simp only [hy,↓reduceIte]
  · simp only [hy,↓reduceIte]
    by_cases hx : Var.ofName x = Var.ofName d
    · simp only [hx,↓reduceIte]
      rw [name_check C after.toNCtx y .uint .here ht hi]
      rfl
    · simp only [hx,↓reduceIte]
      rw [name_check_other C after.toNCtx y .int .uint .here ht hi (by decide)]
      rfl

end Solidity.UncheckedQuotRemProducerV2

/-- info: 'Solidity.UncheckedQuotRemProducerV2.castCapture_int_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.castCapture_int_name

/-- info: 'Solidity.UncheckedQuotRemProducerV2.hoistDepth_int_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.hoistDepth_int_name

/-- info: 'Solidity.UncheckedQuotRemProducerV2.int_name_uint_error' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.int_name_uint_error

/-- info: 'Solidity.UncheckedQuotRemProducerV2.enumCapture_int_name_error' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.enumCapture_int_name_error

/-- info: 'Solidity.UncheckedQuotRemProducerV2.hoistDepth_int_name_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.hoistDepth_int_name_run

/-- info: 'Solidity.UncheckedQuotRemProducerV2.int_capture_lookup' does not depend on any axioms -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.int_capture_lookup

/-- info: 'Solidity.UncheckedQuotRemProducerV2.int_capture_idx' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.int_capture_idx

/-- info: 'Solidity.UncheckedQuotRemProducerV2.hoistPair_int_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.hoistPair_int_names

/-- info: 'Solidity.UncheckedQuotRemProducerV2.hoistBinop_int_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.hoistBinop_int_quotient

/-- info: 'Solidity.UncheckedQuotRemProducerV2.hoistWith_int_quotient' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.hoistWith_int_quotient

/-- info: 'Solidity.UncheckedQuotRemProducerV2.hoistDepth_int_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.hoistDepth_int_quotient

/-- info: 'Solidity.UncheckedQuotRemProducerV2.hoist_outer_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.hoist_outer_quotient

/-- info: 'Solidity.UncheckedQuotRemProducerV2.hoist_widening_tree_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.hoist_widening_tree_closed

/-- info: 'Solidity.UncheckedQuotRemProducerV2.hoist_widening_tree_callback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.hoist_widening_tree_callback

/-- info: 'Solidity.UncheckedQuotRemProducerV2.narrowCapture_int256_quotient' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.narrowCapture_int256_quotient

/-- info: 'Solidity.UncheckedQuotRemProducerV2.castCapture_narrow_quotient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.castCapture_narrow_quotient

/-- info: 'Solidity.UncheckedQuotRemProducerV2.int_quotient_synth' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.int_quotient_synth

/-- info: 'Solidity.UncheckedQuotRemProducerV2.capture_toNCtx' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.capture_toNCtx

/-- info: 'Solidity.UncheckedQuotRemProducerV2.chain_decl_prefix' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.chain_decl_prefix

/-- info: 'Solidity.UncheckedQuotRemProducerV2.chain_decl_single' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.chain_decl_single

/-- info: 'Solidity.UncheckedQuotRemProducerV2.synth_unary' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.synth_unary

/-- info: 'Solidity.UncheckedQuotRemProducerV2.quotient_word_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.quotient_word_check

/-- info: 'Solidity.UncheckedQuotRemProducerV2.literal_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.literal_check

/-- info: 'Solidity.UncheckedQuotRemProducerV2.synth_uint_literal_op' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.synth_uint_literal_op

/-- info: 'Solidity.UncheckedQuotRemProducerV2.check_binary_value' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.check_binary_value

/-- info: 'Solidity.UncheckedQuotRemProducerV2.check_unary_value' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.check_unary_value

/-- info: 'Solidity.UncheckedQuotRemProducerV2.signedAt_quotient_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.signedAt_quotient_check

/-- info: 'Solidity.UncheckedQuotRemProducerV2.castCapture_signed_quotient_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.castCapture_signed_quotient_checked

/-- info: 'Solidity.UncheckedQuotRemProducerV2.preprocess_int_div_fullwidth' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.preprocess_int_div_fullwidth

/-- info: 'Solidity.UncheckedQuotRemProducerV2.checkFresh_lookup_none' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.checkFresh_lookup_none

/-- info: 'Solidity.UncheckedQuotRemProducerV2.lookup_after_fresh' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.lookup_after_fresh

/-- info: 'Solidity.UncheckedQuotRemProducerV2.narrowPost_name_fullwidth' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.narrowPost_name_fullwidth

/-- info: 'Solidity.UncheckedQuotRemProducerV2.name_assignment_fullwidth_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.name_assignment_fullwidth_run

/-- info: 'Solidity.UncheckedQuotRemProducerV2.scalar_capture_idx_same' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.scalar_capture_idx_same

/-- info: 'Solidity.UncheckedQuotRemProducerV2.scalar_capture_idx_ne' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.scalar_capture_idx_ne

/-- info: 'Solidity.UncheckedQuotRemProducerV2.name_check_other' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.name_check_other

/-- info: 'Solidity.UncheckedQuotRemProducerV2.scalar_capture_lookup' does not depend on any axioms -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.scalar_capture_lookup

/-- info: 'Solidity.UncheckedQuotRemProducerV2.assignment_after_uint_scalar' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.assignment_after_uint_scalar

/-- info: 'Solidity.UncheckedQuotRemProducerV2.assignment_after_uint_int' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.assignment_after_uint_int

/-- info: 'Solidity.UncheckedQuotRemProducerV2.assignment_after_two_uint' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.assignment_after_two_uint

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
/-- A generated scalar result is synthesized at the newly declared head, at every raw width. -/
theorem capture_name_synth (Γ : ECtx) (p : PrimTy) (n k : Nat) :
    let x := toString (Var.fresh "se" k)
    let after : ECtx := (x, .val p n) :: Γ
    synth C after.toNCtx (.name x) = .ok (.val p (.simple (.local .here))) := by
  dsimp only
  apply name_synth C (ECtx.toNCtx ((toString (Var.fresh "se" k), .val p n) :: Γ)) _ p .here
  · change (if Var.ofName (toString (Var.fresh "se" k)) =
        Var.ofName (toString (Var.fresh "se" k)) then some (LTy.val p) else Γ.toNCtx.lookupTy (Var.ofName (toString (Var.fresh "se" k)))) = _
    simp
  · change NCtx.idx ((Var.ofName (toString (Var.fresh "se" k)), .val p) :: Γ.toNCtx)
      (Var.ofName (toString (Var.fresh "se" k))) (.val p) = .ok .here
    simp [NCtx.idx, NCtx.find]
    rfl
/-- The actual top-level wrapper leaves a conversion call to the expression hoister. -/
theorem hoistTop_call (h : RawExpr → ElabM (SProg C × RawExpr))
    (f : String) (args : List RawExpr) :
    hoistTopWith C h (.call f args) = h (.call f args) := by
  have hf : (liftM (RawExpr.call f args).foldConst : ElabM RawExpr) =
      pure (.call f args) := rfl
  simp only [hoistTopWith, hf, pure_bind]
/-- Internal assignment factorization: a scalar RHS requires no memory-copy capture.
The actual RHS run is supplied here; this is not a public receipt premise. -/
theorem hoistAssign_scalar_result (stmt : RawStmt → ElabM (SProg C))
    (d : String) (rhs rhs' : RawExpr) (P : SProg C)
    (sc : ElabScope) (st st' : ECtx × Nat) (memo memo' : CallMemo)
    (p : PrimTy) (v : Val C st'.1.toNCtx.ctx p)
    (hrun : hoistTopWith C (hoist C stmt) rhs sc st memo = .ok (((P, rhs'), st'), memo'))
    (hs : synth C st'.1.toNCtx rhs' = .ok (.val p v)) :
    hoistAssignWith C (hoist C stmt) (.name d) rhs sc st memo =
      .ok (((P, .assign (.name d) rhs'), st'), memo') := by
  unfold hoistAssignWith
  run_tac do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let type ← Lean.Meta.deltaExpand (← goal.getType)
      (fun n => n.toString.endsWith ".hoistAssignPartsWith")
    Lean.Elab.Tactic.replaceMainGoal [← goal.replaceTargetDefEq type]
  simp only [RawExpr.hasIncDec, RawExpr.any, ↓reduceIte, pure_bind, bind_assoc, hoist_name]
  have run_bind {α β : Type} (x : ElabM α) (f : α → ElabM β) sc st m :
      (x >>= f) sc st m = (do let ((v, st'), m') ← x sc st m; f v sc st' m') := rfl
  have hn (sc : ElabScope) (st : ECtx × Nat) (m : CallMemo) :
      nctx sc st m = .ok ((st.1.toNCtx, st), m) := rfl
  have bind_ok {α β : Type} (x : α) (f : α → Except String β) :
      (Except.ok x >>= f) = f x := rfl
  simp only [run_bind, hrun, hn, bind_ok, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  run_tac do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let type ← Lean.Meta.deltaExpand (← goal.getType)
      (fun n => n.toString.endsWith ".hoistAssignPartsWith.shape")
    Lean.Elab.Tactic.replaceMainGoal [← goal.replaceTargetDefEq type]
  simp only [hs]
  cases synth C st'.1.toNCtx (.name d) with
  | error err => simp [List.append_nil, pure, ReaderT.pure, StateT.pure, bind, Except.bind, Except.pure]
  | ok e =>
    cases e <;> simp [List.append_nil, pure, ReaderT.pure, StateT.pure, bind, Except.bind, Except.pure]
/-- A failing RHS stops assignment hoisting with exactly its original error. -/
theorem hoistAssign_rhs_error (stmt : RawStmt → ElabM (SProg C))
    (d : String) (rhs : RawExpr) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (err : String)
    (hrun : hoistTopWith C (hoist C stmt) rhs sc st memo = .error err) :
    hoistAssignWith C (hoist C stmt) (.name d) rhs sc st memo = .error err := by
  unfold hoistAssignWith
  run_tac do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let type ← Lean.Meta.deltaExpand (← goal.getType)
      (fun n => n.toString.endsWith ".hoistAssignPartsWith")
    Lean.Elab.Tactic.replaceMainGoal [← goal.replaceTargetDefEq type]
  simp only [↓reduceIte, bind_assoc]
  have run_bind {α β : Type} (x : ElabM α) (f : α → ElabM β) sc st m :
      (x >>= f) sc st m = (do let ((v, st'), m') ← x sc st m; f v sc st' m') := rfl
  rw [run_bind, hrun]
  rfl
/-- The actual conversion-call result supplies scalar checking; no destination-query
or non-aliasing assumption is needed at this assignment-hoisting stage. -/
theorem hoistAssign_capture_result (stmt : RawStmt → ElabM (SProg C))
    (d f : String) (args : List RawExpr) (P : SProg C)
    (Γ' : ECtx) (p : PrimTy) (n fresh next : Nat)
    (sc : ElabScope) (st : ECtx × Nat) (memo memo' : CallMemo)
    (hrun : hoist C stmt (.call f args) sc st memo =
      .ok (((P, .name (toString (Var.fresh "se" fresh))),
        ((toString (Var.fresh "se" fresh), .val p n) :: Γ', next)), memo')) :
    hoistAssignWith C (hoist C stmt) (.name d) (.call f args) sc st memo =
      .ok (((P, .assign (.name d) (.name (toString (Var.fresh "se" fresh)))),
        ((toString (Var.fresh "se" fresh), .val p n) :: Γ', next)), memo') := by
  apply hoistAssign_scalar_result C stmt d (.call f args) _ P sc st
    (((toString (Var.fresh "se" fresh), .val p n) :: Γ'), next) memo memo' p
    (.simple (.local .here))
  · simpa only [hoistTop_call] using hrun
  · exact capture_name_synth C Γ' p n fresh

theorem callback_assignment_run (stmt : RawStmt → ElabM (SProg C))
    (d f : String) (args : List RawExpr) (Γ : ECtx) (k : Nat)
    (p : PrimTy) (id : Idx Γ.toNCtx.ctx (.val p))
    (hs : synth C Γ.toNCtx (.name d) = .ok (.val p (.simple (.local id))))
    (hc : (castTy? f).isSome = true) (sc : ElabScope) (memo : CallMemo) :
    (callbackRecord C (hoist C stmt) stmt).hoistStmt (.assign (.name d) (.call f args)) sc (Γ, k) memo =
      hoistAssignWith C (hoist C stmt) (.name d) (.call f args) sc (Γ, k) memo := by
  simp only [callbackRecord, elabRecWithProducers, elabRecWithCallbacks, hoistStmtWith]
  have run_bind {α β : Type} (x : ElabM α) (g : α → ElabM β) sc st m :
      (x >>= g) sc st m = (do let ((v, st'), m') ← x sc st m; g v sc st' m') := rfl
  have hn : nctx sc (Γ, k) memo = .ok ((Γ.toNCtx, (Γ, k)), memo) := rfl
  have hr : (read : ElabM ElabScope) sc (Γ, k) memo = .ok ((sc, (Γ, k)), memo) := rfl
  simp only [ReaderT.bind, StateT.bind, bind, pure, ReaderT.pure, StateT.pure,
    hn, hr, Except.bind, Except.pure, hs, hc, Bool.true_or, Bool.false_eq_true, ↓reduceIte]
  cases sc.funs.find? (fun x => x.1 == f) <;> simp only [hs, hc, Bool.true_or, Bool.false_eq_true, ↓reduceIte,
    ReaderT.bind, StateT.bind, bind, pure, ReaderT.pure, StateT.pure, hn, hr, Except.bind, Except.pure]
  all_goals rfl

end Solidity.UncheckedQuotRemProducerV2

/-- info: 'Solidity.UncheckedQuotRemProducerV2.capture_name_synth' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.capture_name_synth

/-- info: 'Solidity.UncheckedQuotRemProducerV2.hoistTop_call' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.hoistTop_call

/-- info: 'Solidity.UncheckedQuotRemProducerV2.hoistAssign_scalar_result' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.hoistAssign_scalar_result

/-- info: 'Solidity.UncheckedQuotRemProducerV2.hoistAssign_rhs_error' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.hoistAssign_rhs_error

/-- info: 'Solidity.UncheckedQuotRemProducerV2.hoistAssign_capture_result' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.hoistAssign_capture_result

/-- info: 'Solidity.UncheckedQuotRemProducerV2.callback_assignment_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.callback_assignment_run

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

/-! Complete numerical execution of actual named unsigned candidate captures and
arbitrary typed continuations. Public statement/Receipt and Source linkage are separate. -/
namespace Solidity.UncheckedQuotRemProducerV2.UnsignedContinuationLaws
private theorem generated_se [FreshNames] (k : Nat) : Var.ofName (FreshNames.name "se" k) = .fresh "se" k := by
  simp only [Var.ofName, FreshNames.roundTrip "se" (by simp) k]

private theorem local_capture_run (C : Contract) (Γ : Ctx) (p : PrimTy) (name : Var)
    (i : Idx Γ (.val p)) (σ : State C Γ) :
    (Stmt.declLocal p name (some (.simple (.local i)))).runC σ =
      .ok (⟨σ.push (t := .val p) (TEnv.get i σ.env),List.prefix_refl _⟩ : Out C σ.H (.val p::Γ)) := rfl
private theorem chain_single_self (C : Contract) [FreshNames] (Γ : NCtx) (Δ : Ctx)
    (instruction : Stmt C Γ.ctx Δ) :
    SProg.chain Γ.names Γ.ctx [SStmt.of Γ instruction] =
      .ok ⟨Δ,.cons instruction .nil⟩ := by
  simp only [SProg.chain, SStmt.place, SStmt.of]
  rfl
private theorem run_single_complete (C : Contract) (Γ Δ : Ctx) (instruction : Stmt C Γ Δ)
    (σ : State C Γ) : (Prog.cons instruction .nil).runC σ = instruction.runC σ := by
  simp only [Prog.runC, TRun.seq, TRun.nil]
  cases instruction.runC σ with
  | error err => rfl
  | ok out => cases out; rfl
private theorem seq_push_complete (C : Contract) (Γ Δ : Ctx) (p : PrimTy)
    (step : TStep C Γ (.val p::Γ)) (next : TStep C (.val p::Γ) Δ)
    (σ : State C Γ) (v : p.Denote)
    (run : step σ = .ok (⟨σ.push (t := .val p) v,List.prefix_refl _⟩ : Out C σ.H (.val p::Γ))) :
    TRun.seq step next σ = next (σ.push (t := .val p) v) := by
  simp only [TRun.seq, run]
  cases next (σ.push (t := .val p) v) with
  | error err => rfl
  | ok out => cases out; rfl
private theorem chain_single_tail (C : Contract) [FreshNames] (Γ : NCtx) (Δ : Ctx)
    (instruction : Stmt C Γ.ctx Δ) (tail : SProg C) :
    SProg.chain Γ.names Γ.ctx ([SStmt.of Γ instruction] ++ tail) =
      (SProg.chain (instruction.outNames Γ.names) Δ tail).map
        (fun out => (⟨out.1,.cons instruction out.2⟩ : Blk C Γ.ctx)) := by
  simp only [List.singleton_append, SProg.chain, SStmt.place, SStmt.of]
  change (do
    let out ← SProg.chain (instruction.outNames Γ.names) Δ tail
    pure (⟨out.1,.cons instruction out.2⟩ : Blk C Γ.ctx)) = _
  cases SProg.chain (instruction.outNames Γ.names) Δ tail <;> rfl
private theorem chain_single_returned (C : Contract) [FreshNames] (Γ outCtx : NCtx) (Δ : Ctx)
    (instruction : Stmt C Γ.ctx Δ) (hc : outCtx.ctx = Δ)
    (hn : instruction.outNames Γ.names = outCtx.names) (tail : SProg C) :
    SProg.chain Γ.names Γ.ctx ([SStmt.of Γ instruction] ++ tail) =
      (SProg.chain outCtx.names outCtx.ctx tail).map
        (fun out => (⟨out.1,.cons instruction (Prog.castIn hc out.2)⟩ : Blk C Γ.ctx)) := by
  cases hc
  rw [chain_single_tail, hn]
  rfl
private theorem castCapture_uint_name (C : Contract) [FreshNames] (Γ : ECtx) (a : String) (n k : Nat)
    (rows : List (String × Nat)) (hn : n ≤ 256)
    (ha : Semantics.lookupBy a Γ = some (.val .uint n rows))
    (ia : Idx Γ.toNCtx.ctx (.val .uint))
    (hta : Γ.toNCtx.lookupTy (Var.ofName a) = some (.val .uint))
    (hia : Γ.toNCtx.idx (Var.ofName a) (.val .uint) = .ok ia)
    (sc : ElabScope) (memo : CallMemo) :
    castCapture C "uint" (.name a) sc (Γ, k) memo = (do
      checkFresh C Γ (toString (Var.fresh "se" k))
      pure ((([SStmt.of Γ.toNCtx (.declLocal .uint (.fresh "se" k)
        (some (.simple (.local ia))))], .name (toString (Var.fresh "se" k))),
        ((toString (Var.fresh "se" k), .val .uint 256) :: Γ, k + 1)), memo)) := by
  rw [castCapture_run]
  have hc : castTy? "uint" = some (.uint, 256) := by
    change castTy? ⟨['u','i','n','t']⟩ = _
    unfold castTy? narrowTy?
    simp only [Correctness.Lowering.Total.FunctionTypeParserLaws.startsWith_lit]
    simp only [show ("uint" : String).length = 4 from rfl]
    simp only [show ['u','i','n','t'].take 4 = "uint".data from rfl,
      decide_true, if_true, Correctness.Lowering.Total.FunctionTypeParserLaws.Str.drop_mk]
    rw [Correctness.Lowering.Total.FunctionTypeRoundTrip.toNat?_mk]
    decide +kernel
  have ht := raw_name_type C Γ a .uint n rows ha
  have hi := name_check C Γ.toNCtx a .uint ia hta hia
  simp only [hc, ht, RawExpr.litVal?, Bool.and_true, beq_self_eq_true, hn, decide_true,
    ↓reduceIte, bind, Except.bind, pure, Except.pure, hi]
/-- At every positive argument depth the name is transparent; actual enum priority remains. -/
private theorem hoistDepth_uint_name (C : Contract) [FreshNames] (stmt : RawStmt → ElabM (SProg C)) (depth : Nat)
    (a : String) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    hoistDepth C stmt (depth + 2) (.call "uint" [.name a]) sc st memo =
      (match Semantics.lookupBy "uint" C.enums with
      | some members => enumCapture C members.length (.name a)
      | none => castCapture C "uint" (.name a)) sc st memo := by
  have finish (act : ElabM (SProg C × RawExpr)) :
      (act >>= fun x => pure (x.1, x.2)) sc st memo = act sc st memo := by
    cases h : act sc st memo with
    | error e =>
      simp only [bind, pure, ReaderT.bind, StateT.bind, ReaderT.pure,
        StateT.pure, Except.bind, Except.pure, h]
    | ok out =>
      rcases out with ⟨⟨⟨P, e⟩, st'⟩, m⟩
      simp only [bind, pure, ReaderT.bind, StateT.bind, ReaderT.pure,
        StateT.pure, Except.bind, Except.pure, h]
  have leaf : hoistDepth C stmt (depth + 1) (.name a) = pure ([], .name a) := rfl
  have sel := select_uint C sc (.name a)
  cases he : Semantics.lookupBy "uint" C.enums with
  | none =>
    rw [he] at sel
    rw [hoistDepth_conversion C stmt (depth + 1) sc st memo "uint" (.name a) .cast sel]
    simp only [leaf, pure_bind, ElabAgree.Conversion.Arm.capture, he, List.nil_append]
    exact finish _
  | some members =>
    rw [he] at sel
    rw [hoistDepth_conversion C stmt (depth + 1) sc st memo "uint" (.name a)
      (.enum members.length) sel]
    simp only [leaf, pure_bind, ElabAgree.Conversion.Arm.capture, he, List.nil_append]
    exact finish _
private theorem hoist_uint_name (C : Contract) [FreshNames]
    (stmt : RawStmt → ElabM (SProg C)) (a : String)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    hoist C stmt (.call "uint" [.name a]) sc st memo =
      (match Semantics.lookupBy "uint" C.enums with
      | some members => enumCapture C members.length (.name a)
      | none => castCapture C "uint" (.name a)) sc st memo := by
  simpa only [hoist, RawExpr.nodes, RawExpr.nodesList] using
    hoistDepth_uint_name C stmt 1 a sc st memo
private def uintEnumAfterCheck (C : Contract) [FreshNames] (Γ : ECtx)
    (members k : Nat) (sc : ElabScope) (memo : CallMemo)
    (v : Val C Γ.toNCtx.ctx .uint) :
    Except String (((SProg C × RawExpr) × (ECtx × Nat)) × CallMemo) := do
  let x := Var.fresh "se" k
  checkFresh C Γ (toString x)
  let after : ECtx := (toString x, LocalTy.val .uint 256)::Γ
  let c ← check C after.toNCtx .bool (.binop .lt (.name (toString x)) (.num members))
  let guard : Stmt C after.toNCtx.ctx after.toNCtx.ctx :=
    if sc.selfFrame || sc.retainFailureData then panicStmt 0x21 c else .assert c
  pure ((([SStmt.of Γ.toNCtx (.declLocal .uint x (some v)),
    SStmt.of after.toNCtx guard], .name (toString x)), (after,k+1)),memo)
private theorem enumCapture_uint_name_typed (C : Contract) [FreshNames]
    (Γ : ECtx) (a : String) (members k : Nat)
    (ia : Idx Γ.toNCtx.ctx (.val .uint))
    (hta : Γ.toNCtx.lookupTy (Var.ofName a) = some (.val .uint))
    (hia : Γ.toNCtx.idx (Var.ofName a) (.val .uint) = .ok ia)
    (sc : ElabScope) (memo : CallMemo) :
    enumCapture C members (.name a) sc (Γ,k) memo =
      uintEnumAfterCheck C Γ members k sc memo (.simple (.local ia)) := by
  simp only [enumCapture, uintEnumAfterCheck, nctx, checkIn, captureAs, freshCapture,
    declare, ElabM.lift, bind, pure, get, set, liftM, ReaderT.bind, StateT.bind,
    StateT.get, StateT.set, ReaderT.pure, StateT.pure, StateT.lift, Except.bind,
    Except.pure, getThe, MonadStateOf.get, monadLift, MonadLift.monadLift,
    read, readThe, MonadReader.read, MonadReaderOf.read, ReaderT.read,
    name_check C Γ.toNCtx a .uint ia hta hia]
  cases checkFresh C Γ (toString (Var.fresh "se" k)) <;> simp only
  all_goals try rfl
  all_goals cases (check C (ECtx.toNCtx ((toString (Var.fresh "se" k), LocalTy.val .uint 256)::Γ)) .bool (.binop .lt (.name (toString (Var.fresh "se" k))) (.num members))) <;> rfl

private theorem enumCapture_uint_name_emission_run (C : Contract) [FreshNames]
    (Γ : ECtx) (a : String) (members k : Nat)
    (ia : Idx Γ.toNCtx.ctx (.val .uint))
    (hta : Γ.toNCtx.lookupTy (Var.ofName a) = some (.val .uint))
    (hia : Γ.toNCtx.idx (Var.ofName a) (.val .uint) = .ok ia)
    (sc : ElabScope) (memo : CallMemo) (P : SProg C) (e : RawExpr)
    (after : ECtx × Nat) (memoAfter : CallMemo)
    (produced : enumCapture C members (.name a) sc (Γ,k) memo = .ok (((P,e),after),memoAfter)) :
    let next : ECtx := (toString (Var.fresh "se" k),LocalTy.val .uint 256)::Γ
    ∃ c : Val C next.toNCtx.ctx .bool,
      check C next.toNCtx .bool
        (.binop .lt (.name (toString (Var.fresh "se" k))) (.num members)) = .ok c ∧
      P = [SStmt.of Γ.toNCtx (.declLocal .uint (.fresh "se" k) (some (.simple (.local ia)))),
        SStmt.of next.toNCtx (if sc.selfFrame || sc.retainFailureData then panicStmt 0x21 c else .assert c)] ∧
      e = .name (toString (Var.fresh "se" k)) ∧
      after = (next,k+1) ∧ memoAfter = memo ∧
      checkFresh C Γ (toString (Var.fresh "se" k)) = .ok () ∧
      ∀ σ : State C Γ.toNCtx.ctx,
        (Stmt.declLocal .uint (.fresh "se" k) (some (.simple (.local ia)))).runC σ =
          .ok (⟨σ.push (t := .val .uint) (TEnv.get ia σ.env),List.prefix_refl _⟩ :
            Out C σ.H (.val .uint::Γ.toNCtx.ctx)) := by
  rw [enumCapture_uint_name_typed C Γ a members k ia hta hia sc memo] at produced
  unfold uintEnumAfterCheck at produced
  dsimp only
  cases fresh : checkFresh C Γ (toString (Var.fresh "se" k)) with
  | error err =>
    simp only [fresh, bind, Except.bind] at produced
    cases produced
  | ok token =>
    cases token
    cases checked : check C (ECtx.toNCtx ((toString (Var.fresh "se" k),LocalTy.val .uint 256)::Γ))
      .bool (.binop .lt (.name (toString (Var.fresh "se" k))) (.num members)) with
    | error err =>
      simp only [fresh, checked, bind, Except.bind] at produced
      cases produced
    | ok c =>
      simp only [fresh, checked, bind, pure, Except.bind, Except.pure] at produced
      cases produced
      refine ⟨c,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
      intro σ
      exact local_capture_run C Γ.toNCtx.ctx .uint (.fresh "se" k) ia σ
private theorem chain_uint_capture_guard (C : Contract) [FreshNames] (Γ : ECtx) (k : Nat)
    (v : Val C Γ.toNCtx.ctx .uint)
    (guard : Stmt C (.val .uint::Γ.toNCtx.ctx) (.val .uint::Γ.toNCtx.ctx)) :
    let next : ECtx := (toString (Var.fresh "se" k),LocalTy.val .uint 256)::Γ
    SProg.chain Γ.toNCtx.names Γ.toNCtx.ctx
      [SStmt.of Γ.toNCtx (.declLocal .uint (.fresh "se" k) (some v)), SStmt.of next.toNCtx guard] =
      .ok ⟨.val .uint::Γ.toNCtx.ctx,.cons (.declLocal .uint (.fresh "se" k) (some v)) (.cons guard .nil)⟩ := by
  dsimp only
  have hn : (Stmt.declLocal .uint (.fresh "se" k) (some v)).outNames Γ.toNCtx.names =
      (ECtx.toNCtx ((toString (Var.fresh "se" k),LocalTy.val .uint 256)::Γ)).names := by
    change (.fresh "se" k :: Γ.toNCtx.names) =
      Var.ofName (toString (Var.fresh "se" k)) :: Γ.toNCtx.names
    exact congrArg (fun name => name :: Γ.toNCtx.names) (generated_se k).symm
  have eqn := chain_single_returned C Γ.toNCtx
    (ECtx.toNCtx ((toString (Var.fresh "se" k),LocalTy.val .uint 256)::Γ)) _
    (.declLocal .uint (.fresh "se" k) (some v)) rfl hn
    [SStmt.of (ECtx.toNCtx ((toString (Var.fresh "se" k),LocalTy.val .uint 256)::Γ)) guard]
  rw [chain_single_self] at eqn
  exact eqn
private theorem enum_guard_run_complete (C : Contract) (Γ : Ctx) (c : Val C Γ .bool)
    (sc : ElabScope) (σ : State C Γ) :
    (if sc.selfFrame || sc.retainFailureData then panicStmt 0x21 c else Stmt.assert c).runC σ =
      (do
        let b ← c.evalT σ
        if boolT b then pure (⟨σ,List.prefix_refl _⟩ : Out C σ.H Γ)
        else .error (if sc.selfFrame || sc.retainFailureData then
          THalt.ofData (Semantics.encodePanic 0x21) else THalt.panic)) := by
  cases hs : (sc.selfFrame || sc.retainFailureData) <;>
    simp only [hs, Bool.false_eq_true, if_false, if_true]
  · rfl
  · simp only [panicStmt, Stmt.runC, Prog.runC, TRun.ite]
    cases hc : c.evalT σ with
    | error err => rfl
    | ok b => cases b <;> rfl
private theorem castCapture_uint_name_chain_run (C : Contract) [FreshNames]
    (Γ : ECtx) (a : String) (n k : Nat) (rows : List (String × Nat)) (hn : n ≤ 256)
    (ha : Semantics.lookupBy a Γ = some (.val .uint n rows))
    (ia : Idx Γ.toNCtx.ctx (.val .uint))
    (hta : Γ.toNCtx.lookupTy (Var.ofName a) = some (.val .uint))
    (hia : Γ.toNCtx.idx (Var.ofName a) (.val .uint) = .ok ia)
    (sc : ElabScope) (memo : CallMemo) (P : SProg C) (e : RawExpr)
    (after : ECtx × Nat) (memoAfter : CallMemo)
    (produced : castCapture C "uint" (.name a) sc (Γ,k) memo = .ok (((P,e),after),memoAfter)) :
    ∃ program : Prog C Γ.toNCtx.ctx (.val .uint::Γ.toNCtx.ctx),
      SProg.chain Γ.toNCtx.names Γ.toNCtx.ctx P = .ok ⟨.val .uint::Γ.toNCtx.ctx,program⟩ ∧
      e = .name (toString (Var.fresh "se" k)) ∧
      after = ((toString (Var.fresh "se" k),LocalTy.val .uint 256)::Γ,k+1) ∧
      memoAfter = memo ∧
      checkFresh C Γ (toString (Var.fresh "se" k)) = .ok () ∧
      ∀ σ : State C Γ.toNCtx.ctx,
        program.runC σ =
          .ok (⟨σ.push (t := .val .uint) (TEnv.get ia σ.env),List.prefix_refl _⟩ :
            Out C σ.H (.val .uint::Γ.toNCtx.ctx)) := by
  rw [castCapture_uint_name C Γ a n k rows hn ha ia hta hia sc memo] at produced
  cases fresh : checkFresh C Γ (toString (Var.fresh "se" k)) with
  | error err =>
    simp only [fresh, bind, Except.bind] at produced
    cases produced
  | ok token =>
    cases token
    simp only [fresh, bind, pure, Except.bind, Except.pure] at produced
    cases produced
    refine ⟨.cons (.declLocal .uint (.fresh "se" k) (some (.simple (.local ia)))) .nil,
      ?_,rfl,rfl,rfl,rfl,?_⟩
    · exact chain_single_self C Γ.toNCtx _ _
    · intro σ
      rw [run_single_complete]
      exact local_capture_run C Γ.toNCtx.ctx .uint (.fresh "se" k) ia σ
private theorem uint_name_lt_synth (C : Contract) [FreshNames] (Γ : NCtx) (x : String) (rhs : RawExpr)
    (i : Idx Γ.ctx (.val .uint))
    (ht : Γ.lookupTy (Var.ofName x) = some (.val .uint))
    (hi : Γ.idx (Var.ofName x) (.val .uint) = .ok i) :
    synth C Γ (.binop .lt (.name x) rhs) =
      (do let v ← check C Γ .uint rhs
          pure (.val .bool (.binop .lt rfl rfl (.simple (.local i)) v))) := by
  have sx := name_synth C Γ x .uint i ht hi
  have cx := name_check C Γ x .uint i ht hi
  rw [synth]
  simp only [RawExpr.constRat?, RawExpr.isLit, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, bind, Option.bind, Except.bind, sx, TExpr.toVal?]
  simp only [cx]
  cases check C Γ .uint rhs <;> rfl
  all_goals intros; simp_all
private theorem uint_name_membership_synth (C : Contract) [FreshNames] (Γ : NCtx) (x : String) (members : Nat)
    (i : Idx Γ.ctx (.val .uint))
    (ht : Γ.lookupTy (Var.ofName x) = some (.val .uint))
    (hi : Γ.idx (Var.ofName x) (.val .uint) = .ok i) :
    synth C Γ (.binop .lt (.name x) (.num members)) =
      (do let bound ← litAt C Γ .uint (members : Int)
          pure (.val .bool (.binop .lt rfl rfl (.simple (.local i)) (.simple bound)))) := by
  rw [uint_name_lt_synth C Γ x (.num members) i ht hi, check]
  cases litAt C Γ .uint (members : Int) <;> rfl
private theorem uint_name_membership_check (C : Contract) [FreshNames] (Γ : NCtx) (x : String) (members : Nat)
    (i : Idx Γ.ctx (.val .uint))
    (ht : Γ.lookupTy (Var.ofName x) = some (.val .uint))
    (hi : Γ.idx (Var.ofName x) (.val .uint) = .ok i) :
    check C Γ .bool (.binop .lt (.name x) (.num members)) =
      (do let bound ← litAt C Γ .uint (members : Int)
          pure (.binop .lt rfl rfl (.simple (.local i)) (.simple bound))) := by
  rw [check]
  change checkVia C Γ .bool (.binop .lt (.name x) (.num members)) = _
  rw [checkVia, uint_name_membership_synth C Γ x members i ht hi]
  cases litAt C Γ .uint (members : Int) <;> rfl
private theorem uint_local_literal_eval (C : Contract) (Γ : Ctx) (i : Idx Γ (.val .uint))
    (members : Nat) (range : PrimTy.uint.inRange (members : Int) = true) (σ : State C Γ) :
    (Val.binop .lt rfl rfl (.simple (.local i)) (.simple (.lit (members : Int) range))).evalT σ =
      .ok (decide ((TEnv.get i σ.env).1 < (members : Int))) := rfl
private theorem literal_success_shape (C : Contract) (Γ : NCtx) (p : PrimTy) (n : Int)
    (value : Simple C Γ.ctx p) (checked : litAt C Γ p n = .ok value) :
    ∃ range : p.inRange n = true, value = .lit n range := by
  unfold litAt at checked
  split at checked
  · exact ⟨_, (Except.ok.inj checked).symm⟩
  · split at checked <;> cases checked
private theorem bind_pure_success_shape {α β : Type} (r : Except String α) (f : α → β) (b : β)
    (h : (do let a ← r; pure (f a)) = .ok b) : ∃ a, r = .ok a ∧ b = f a := by
  cases r with
  | error err => cases h
  | ok a => exact ⟨a,rfl,(Except.ok.inj h).symm⟩
private theorem uint_literal_shape (C : Contract) (Γ : NCtx) (members : Nat)
    (value : Simple C Γ.ctx .uint)
    (checked : litAt C Γ .uint (members : Int) = .ok value) :
    ∃ range : PrimTy.uint.inRange (members : Int) = true, value = .lit (members : Int) range := by
  exact literal_success_shape C Γ .uint (members : Int) value checked
private theorem uint_comparison_result_shape (C : Contract) (Γ : NCtx) (members : Nat)
    (i : Idx Γ.ctx (.val .uint)) (c : Val C Γ.ctx .bool)
    (checked : (do let value ← litAt C Γ .uint (members : Int)
                   pure (Val.binop .lt rfl rfl (.simple (.local i)) (.simple value))) = .ok c) :
    ∃ range : PrimTy.uint.inRange (members : Int) = true,
      c = .binop .lt rfl rfl (.simple (.local i)) (.simple (.lit (members : Int) range)) := by
  obtain ⟨value, bound, shape⟩ := bind_pure_success_shape
    (litAt C Γ .uint (members : Int))
    (fun value => Val.binop .lt rfl rfl (.simple (.local i)) (.simple value)) c checked
  obtain ⟨range, eq⟩ := uint_literal_shape C Γ members value bound
  exact ⟨range, shape.trans (congrArg (fun value => Val.binop .lt rfl rfl
    (.simple (.local i)) (.simple value)) eq)⟩
private theorem uint_name_membership_shape (C : Contract) [FreshNames] (Γ : NCtx) (x : String) (members : Nat)
    (i : Idx Γ.ctx (.val .uint))
    (ht : Γ.lookupTy (Var.ofName x) = some (.val .uint))
    (hi : Γ.idx (Var.ofName x) (.val .uint) = .ok i)
    (c : Val C Γ.ctx .bool)
    (checked : check C Γ .bool (.binop .lt (.name x) (.num members)) = .ok c) :
    ∃ range : PrimTy.uint.inRange (members : Int) = true,
      c = .binop .lt rfl rfl (.simple (.local i)) (.simple (.lit (members : Int) range)) := by
  exact uint_comparison_result_shape C Γ members i c
    ((uint_name_membership_check C Γ x members i ht hi).symm.trans checked)
private theorem uint_name_membership_eval (C : Contract) [FreshNames] (Γ : NCtx) (x : String) (members : Nat)
    (i : Idx Γ.ctx (.val .uint))
    (ht : Γ.lookupTy (Var.ofName x) = some (.val .uint))
    (hi : Γ.idx (Var.ofName x) (.val .uint) = .ok i)
    (c : Val C Γ.ctx .bool)
    (checked : check C Γ .bool (.binop .lt (.name x) (.num members)) = .ok c)
    (σ : State C Γ.ctx) :
    c.evalT σ = .ok (decide ((TEnv.get i σ.env).1 < (members : Int))) := by
  obtain ⟨range, rfl⟩ := uint_name_membership_shape C Γ x members i ht hi c checked
  exact uint_local_literal_eval C Γ.ctx i members range σ
private theorem captured_uint_membership_eval (C : Contract) [FreshNames] (Γ : ECtx) (k members : Nat)
    (c : Val C (.val .uint :: Γ.toNCtx.ctx) .bool)
    (checked : check C (ECtx.toNCtx ((toString (Var.fresh "se" k),LocalTy.val .uint 256)::Γ))
      .bool (.binop .lt (.name (toString (Var.fresh "se" k))) (.num members)) = .ok c)
    (σ : State C Γ.toNCtx.ctx) (v : PrimTy.uint.Denote) :
    c.evalT (σ.push (t := .val .uint) v) = .ok (decide (v.1 < (members : Int))) := by
  exact uint_name_membership_eval C
    (ECtx.toNCtx ((toString (Var.fresh "se" k),LocalTy.val .uint 256)::Γ))
    (toString (Var.fresh "se" k)) members .here
    (by simp [scalar_capture_lookup])
    (scalar_capture_idx_same Γ _ _ .uint 256 rfl) c checked (σ.push (t := .val .uint) v)
private theorem hoist_uint_selected_enum_numerical_complete (C : Contract) [FreshNames]
    (stmt : RawStmt → ElabM (SProg C))
    (Γ : ECtx) (a : String) (k : Nat)
    (ia : Idx Γ.toNCtx.ctx (.val .uint))
    (hta : Γ.toNCtx.lookupTy (Var.ofName a) = some (.val .uint))
    (hia : Γ.toNCtx.idx (Var.ofName a) (.val .uint) = .ok ia)
    (sc : ElabScope) (memo : CallMemo) (P : SProg C) (e : RawExpr)
    (after : ECtx × Nat) (memoAfter : CallMemo)
    (produced : hoist C stmt (.call "uint" [.name a]) sc (Γ,k) memo = .ok (((P,e),after),memoAfter)) :
    ∀ members : List String, Semantics.lookupBy "uint" C.enums = some members →
    let next : ECtx := (toString (Var.fresh "se" k),LocalTy.val .uint 256)::Γ
    ∃ c : Val C next.toNCtx.ctx .bool,
      check C next.toNCtx .bool
        (.binop .lt (.name (toString (Var.fresh "se" k))) (.num members.length)) = .ok c ∧
      e = .name (toString (Var.fresh "se" k)) ∧
      after = (next,k+1) ∧ memoAfter = memo ∧
      checkFresh C Γ (toString (Var.fresh "se" k)) = .ok () ∧
      ∃ program : Prog C Γ.toNCtx.ctx next.toNCtx.ctx,
        SProg.chain Γ.toNCtx.names Γ.toNCtx.ctx P = .ok ⟨next.toNCtx.ctx,program⟩ ∧
        ∀ σ : State C Γ.toNCtx.ctx,
          program.runC σ =
            (if (TEnv.get ia σ.env).1 < (members.length : Int) then
              .ok (⟨σ.push (t := .val .uint) (TEnv.get ia σ.env),List.prefix_refl _⟩ :
                Out C σ.H next.toNCtx.ctx)
            else .error (if sc.selfFrame || sc.retainFailureData then
              THalt.ofData (Semantics.encodePanic 0x21) else THalt.panic)) := by
  intro members selected
  rw [hoist_uint_name C stmt a sc (Γ,k) memo, selected] at produced
  obtain ⟨c,hc,hP,he,hs,hm,hf,run⟩ :=
    enumCapture_uint_name_emission_run C Γ a members.length k ia hta hia sc memo P e after memoAfter produced
  dsimp only
  let guard : Stmt C (.val .uint::Γ.toNCtx.ctx) (.val .uint::Γ.toNCtx.ctx) :=
    if sc.selfFrame || sc.retainFailureData then panicStmt 0x21 c else .assert c
  refine ⟨c,hc,he,hs,hm,hf,.cons (.declLocal .uint (.fresh "se" k) (some (.simple (.local ia)))) (.cons guard .nil),?_,?_⟩
  · rw [hP]
    exact chain_uint_capture_guard C Γ k (.simple (.local ia)) guard
  · intro σ
    change TRun.seq (Stmt.declLocal .uint (.fresh "se" k) (some (.simple (.local ia)))).runC
      (Prog.cons guard .nil).runC σ = _
    rw [seq_push_complete C _ _ .uint _ _ σ _ (run σ), run_single_complete]
    dsimp only [guard]
    rw [enum_guard_run_complete, captured_uint_membership_eval C Γ k members.length c hc σ (TEnv.get ia σ.env)]
    simp only [bind, Except.bind, boolT, decide_eq_true_eq, pure, Except.pure]
theorem hoist_uint_name_numerical_complete (C : Contract) [FreshNames]
    (stmt : RawStmt → ElabM (SProg C))
    (Γ : ECtx) (a : String) (n k : Nat) (rows : List (String × Nat)) (hn : n ≤ 256)
    (ha : Semantics.lookupBy a Γ = some (.val .uint n rows))
    (ia : Idx Γ.toNCtx.ctx (.val .uint))
    (hta : Γ.toNCtx.lookupTy (Var.ofName a) = some (.val .uint))
    (hia : Γ.toNCtx.idx (Var.ofName a) (.val .uint) = .ok ia)
    (sc : ElabScope) (memo : CallMemo) (P : SProg C) (e : RawExpr)
    (after : ECtx × Nat) (memoAfter : CallMemo)
    (produced : hoist C stmt (.call "uint" [.name a]) sc (Γ,k) memo = .ok (((P,e),after),memoAfter)) :
    ∃ program : Prog C Γ.toNCtx.ctx (.val .uint::Γ.toNCtx.ctx),
      SProg.chain Γ.toNCtx.names Γ.toNCtx.ctx P = .ok ⟨.val .uint::Γ.toNCtx.ctx,program⟩ ∧
      e = .name (toString (Var.fresh "se" k)) ∧
      after = ((toString (Var.fresh "se" k),LocalTy.val .uint 256)::Γ,k+1) ∧
      memoAfter = memo ∧
      checkFresh C Γ (toString (Var.fresh "se" k)) = .ok () ∧
      ∀ σ : State C Γ.toNCtx.ctx,
        program.runC σ =
          (match Semantics.lookupBy "uint" C.enums with
          | none => .ok (⟨σ.push (t := .val .uint) (TEnv.get ia σ.env),List.prefix_refl _⟩ :
              Out C σ.H (.val .uint::Γ.toNCtx.ctx))
          | some members =>
            if (TEnv.get ia σ.env).1 < (members.length : Int) then
              .ok ⟨σ.push (t := .val .uint) (TEnv.get ia σ.env),List.prefix_refl _⟩
            else .error (if sc.selfFrame || sc.retainFailureData then
              THalt.ofData (Semantics.encodePanic 0x21) else THalt.panic)) := by
  cases selected : Semantics.lookupBy "uint" C.enums with
  | none =>
    rw [hoist_uint_name C stmt a sc (Γ,k) memo, selected] at produced
    obtain ⟨program,chain,expr,context,memoEq,fresh,run⟩ :=
      castCapture_uint_name_chain_run C Γ a n k rows hn ha ia hta hia
        sc memo P e after memoAfter produced
    refine ⟨program,chain,expr,context,memoEq,fresh,?_⟩
    intro σ
    exact run σ
  | some members =>
    obtain ⟨c,checked,expr,context,memoEq,fresh,program,chain,run⟩ :=
      hoist_uint_selected_enum_numerical_complete C stmt Γ a k ia hta hia
        sc memo P e after memoAfter produced members selected
    refine ⟨program,chain,expr,context,memoEq,fresh,?_⟩
    intro σ
    exact run σ
theorem hoist_uint_name_numerical_then (C : Contract) [FreshNames]
    (stmt : RawStmt → ElabM (SProg C))
    (Γ : ECtx) (a : String) (n k : Nat) (rows : List (String × Nat)) (hn : n ≤ 256)
    (ha : Semantics.lookupBy a Γ = some (.val .uint n rows))
    (ia : Idx Γ.toNCtx.ctx (.val .uint))
    (hta : Γ.toNCtx.lookupTy (Var.ofName a) = some (.val .uint))
    (hia : Γ.toNCtx.idx (Var.ofName a) (.val .uint) = .ok ia)
    (sc : ElabScope) (memo : CallMemo) (P : SProg C) (e : RawExpr)
    (after : ECtx × Nat) (memoAfter : CallMemo)
    (produced : hoist C stmt (.call "uint" [.name a]) sc (Γ,k) memo = .ok (((P,e),after),memoAfter)) :
    ∃ program : Prog C Γ.toNCtx.ctx (.val .uint::Γ.toNCtx.ctx),
      SProg.chain Γ.toNCtx.names Γ.toNCtx.ctx P = .ok ⟨.val .uint::Γ.toNCtx.ctx,program⟩ ∧
      e = .name (toString (Var.fresh "se" k)) ∧
      after = ((toString (Var.fresh "se" k),LocalTy.val .uint 256)::Γ,k+1) ∧
      memoAfter = memo ∧
      checkFresh C Γ (toString (Var.fresh "se" k)) = .ok () ∧
      ∀ (Δ : Ctx) (next : TStep C (.val .uint::Γ.toNCtx.ctx) Δ) (σ : State C Γ.toNCtx.ctx),
        TRun.seq program.runC next σ =
          (match Semantics.lookupBy "uint" C.enums with
          | none => next (σ.push (t := .val .uint) (TEnv.get ia σ.env))
          | some members =>
            if (TEnv.get ia σ.env).1 < (members.length : Int) then
              next (σ.push (t := .val .uint) (TEnv.get ia σ.env))
            else .error (if sc.selfFrame || sc.retainFailureData then
              THalt.ofData (Semantics.encodePanic 0x21) else THalt.panic)) := by
  obtain ⟨program,chain,expr,context,memoEq,fresh,run⟩ :=
    hoist_uint_name_numerical_complete C stmt Γ a n k rows hn ha ia hta hia
      sc memo P e after memoAfter produced
  refine ⟨program,chain,expr,context,memoEq,fresh,?_⟩
  intro Δ next σ
  have actual := run σ
  cases selected : Semantics.lookupBy "uint" C.enums with
  | none =>
    simp only [selected] at actual
    exact seq_push_complete C Γ.toNCtx.ctx Δ .uint program.runC next σ (TEnv.get ia σ.env) actual
  | some members =>
    by_cases inside : (TEnv.get ia σ.env).1 < (members.length : Int)
    · simp only [selected, inside, if_true] at actual
      simp only [inside, if_true]
      exact seq_push_complete C Γ.toNCtx.ctx Δ .uint program.runC next σ (TEnv.get ia σ.env) actual
    · simp only [selected, inside, if_false] at actual
      simp only [inside, if_false, TRun.seq, actual]
end Solidity.UncheckedQuotRemProducerV2.UnsignedContinuationLaws

/-- info: 'Solidity.UncheckedQuotRemProducerV2.UnsignedContinuationLaws.hoist_uint_name_numerical_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.UnsignedContinuationLaws.hoist_uint_name_numerical_complete

/-- info: 'Solidity.UncheckedQuotRemProducerV2.UnsignedContinuationLaws.hoist_uint_name_numerical_then' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.UnsignedContinuationLaws.hoist_uint_name_numerical_then

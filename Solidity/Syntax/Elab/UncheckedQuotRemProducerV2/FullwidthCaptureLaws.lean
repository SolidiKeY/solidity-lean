import Solidity.Syntax.Elab.UncheckedQuotRemProducerV2.CaptureLaws

namespace Solidity.UncheckedQuotRemProducerV2
variable (C : Contract) [FreshNames]

/-- The actual adjusted-divisor branches do not trigger narrow-operation lowering. -/
theorem fullwidth_neg_hasNarrow (Γ : ECtx) (b : String)
    (hb : Semantics.lookupBy b Γ = some (.val .int 256)) :
    hasNarrow C Γ (.unop .neg (.name b)) = false := by
  have ht := raw_name_type C Γ b .int 256 [] hb
  have neg : intTyOf C Γ (.unop .neg (.name b)) = some (.int, 256) := ht
  simp only [hasNarrow, RawExpr.any, checkedNarrow?, neg]
  rfl

/-- Both generated full-width conditional branches have no power-data request. -/
theorem fullwidth_branch_power (Γ : ECtx) (sc : ElabScope) (b : String) :
    powerDataNeeded C sc Γ (.unop .neg (.name b)) = false ∧
    powerDataNeeded C sc Γ (.num (2 ^ 256 - 1)) = false := by
  simp [powerDataNeeded, RawExpr.any]

/-- Actual synthesis of a signed named negation retains its supplied intrinsic slot. -/
theorem fullwidth_neg_synth (Γ : NCtx) (b : String)
    (ib : Idx Γ.ctx (.val .int))
    (htb : Γ.lookupTy (Var.ofName b) = some (.val .int))
    (hib : Γ.idx (Var.ofName b) (.val .int) = .ok ib) :
    synth C Γ (.unop .neg (.name b)) =
      .ok (.val .int (.unop .neg rfl rfl (.simple (.local ib)))) := by
  rw [synth]
  all_goals first
    | simp [name_synth C Γ b .int ib htb hib, TExpr.toVal?, bind, Except.bind, pure, Except.pure, UnOp.accepts, UnOp.ret] <;> rfl
    | intros; contradiction

/-- The generated divisor conditional checks against actual signed operand queries. -/
theorem fullwidth_divisor_check (Γ : NCtx) (b : String)
    (ib : Idx Γ.ctx (.val .int))
    (htb : Γ.lookupTy (Var.ofName b) = some (.val .int))
    (hib : Γ.idx (Var.ofName b) (.val .int) = .ok ib) :
    check C Γ .int (.ternary (.binop .eqB (.name b) (.unop .neg (.num 1)))
      (.unop .neg (.name b)) (.name b)) =
      .ok (.ternary (.binop .eqB rfl rfl (.simple (.local ib)) (.simple (.lit (-1) (by decide))))
        (.unop .neg rfl rfl (.simple (.local ib))) (.simple (.local ib))) := by
  have hs := name_synth C Γ b .int ib htb hib
  have hc := name_check C Γ b .int ib htb hib
  have hn := fullwidth_neg_synth C Γ b ib htb hib
  have lit : litAt C Γ .int (-1) = .ok (.lit (-1) (by decide)) := rfl
  simp [check, checkVia, synth, hs, hc, hn, TExpr.toVal?,
    RawExpr.litVal?, RawExpr.isLit, RawExpr.constRat?, lit, bind, Except.bind, pure, Except.pure, BinOp.accepts, BinOp.ret, BinOp.isArith]

/-- The entire effectful-branch trigger is false for the generated divisor ternary.
This does not yet identify condition hoisting or the later reference-join probe. -/
theorem fullwidth_divisor_branch_trigger (Γ : ECtx) (sc : ElabScope) (b : String)
    (hb : Semantics.lookupBy b Γ = some (.val .int 256)) :
    let a : RawExpr := .unop .neg (.name b)
    let r : RawExpr := .name b
    (a.hasCall || r.hasCall || a.hasIncDec || r.hasIncDec ||
      (a matches .ternary ..) || (r matches .ternary ..) ||
      hasNarrow C Γ a || hasNarrow C Γ r ||
      powerDataNeeded C sc Γ a || powerDataNeeded C sc Γ r) = false := by
  have hn := fullwidth_neg_hasNarrow C Γ b hb
  have hr : hasNarrow C Γ (.name b) = false := by
    simp [hasNarrow, RawExpr.any, checkedNarrow?]
  simp [RawExpr.hasCall, RawExpr.hasIncDec, RawExpr.any, hn, hr, powerDataNeeded]

/-- Factor the actual adjusted-divisor ternary after its condition action.
The internal condition-run premise is explicit; post-condition queries belong
at the returned context, and both complete state layers are retained. -/
theorem fullwidth_divisor_hoist_factor (rc : ElabRec C)
    (Γ Γ' : ECtx) (k k' : Nat) (memo memo' : CallMemo)
    (sc : ElabScope) (b : String) (P : SProg C) (c : RawExpr)
    (hb : Semantics.lookupBy b Γ' = some (.val .int 256))
    (ib : Idx Γ'.toNCtx.ctx (.val .int))
    (htb : Γ'.toNCtx.lookupTy (Var.ofName b) = some (.val .int))
    (hib : Γ'.toNCtx.idx (Var.ofName b) (.val .int) = .ok ib)
    (hrun : rc.hoist (.binop .eqB (.name b) (.unop .neg (.num 1)))
      sc (Γ,k) memo = .ok (((P,c),(Γ',k')),memo')) :
    hoistWith C rc (.ternary (.binop .eqB (.name b) (.unop .neg (.num 1)))
      (.unop .neg (.name b)) (.name b)) sc (Γ,k) memo =
      .ok (((P,.ternary c (.unop .neg (.name b)) (.name b)),(Γ',k')),memo') := by
  have hn := fullwidth_neg_hasNarrow C Γ' b hb
  have hn' : hasNarrow C Γ' (.name b) = false := by
    simp [hasNarrow, RawExpr.any, checkedNarrow?]
  have hs := fullwidth_neg_synth C Γ'.toNCtx b ib htb hib
  have ht := name_synth C Γ'.toNCtx b .int ib htb hib
  have fold : (liftM (RawExpr.ternary
      (.binop .eqB (.name b) (.unop .neg (.num 1)))
      (.unop .neg (.name b)) (.name b)).foldConst : ElabM RawExpr) =
      pure (.ternary (.binop .eqB (.name b) (.unop .neg (.num 1)))
        (.unop .neg (.name b)) (.name b)) := rfl
  unfold hoistWith
  rw [fold, pure_bind]
  have br {α β : Type} (act : ElabM α) (f : α → ElabM β) :
      (act >>= f) sc (Γ,k) memo = (do
        let ((v,st),m) ← act sc (Γ,k) memo
        f v sc st m) := rfl
  dsimp only
  rw [br, hrun]
  simp only [bind, Except.bind, hoistWith.stringsOnly, RawExpr.bytesLit?]
  have ctx_run {α : Type} (f : ECtx → ElabM α) :
      (ReaderT.bind ctx f) sc (Γ',k') memo' = f Γ' sc (Γ',k') memo' := rfl
  have read_run {α : Type} (f : ElabScope → ElabM α) :
      (ReaderT.bind read f) sc (Γ',k') memo' = f sc sc (Γ',k') memo' := rfl
  have nctx_run {α : Type} (f : NCtx → ElabM α) :
      (ReaderT.bind nctx f) sc (Γ',k') memo' = f Γ'.toNCtx sc (Γ',k') memo' := rfl
  have pr {α β : Type} (x : α) (f : α → ElabM β) :
      ReaderT.bind (pure x) f = f x := by rfl
  simp only [pr, ctx_run, read_run, nctx_run, hn, hn', hs, ht,
    RawExpr.hasCall, RawExpr.hasIncDec, RawExpr.any, powerDataNeeded,
    Option.isSome_none, Bool.false_or, Bool.or_false, Bool.and_false, Bool.false_eq_true, if_false]
  rfl

/-- A failed condition is returned unchanged before any branch probe or allocation. -/
theorem fullwidth_divisor_hoist_error (rc : ElabRec C)
    (Γ : ECtx) (k : Nat) (memo : CallMemo) (sc : ElabScope) (b err : String)
    (hrun : rc.hoist (.binop .eqB (.name b) (.unop .neg (.num 1)))
      sc (Γ,k) memo = .error err) :
    hoistWith C rc (.ternary (.binop .eqB (.name b) (.unop .neg (.num 1)))
      (.unop .neg (.name b)) (.name b)) sc (Γ,k) memo = .error err := by
  have fold : (liftM (RawExpr.ternary
      (.binop .eqB (.name b) (.unop .neg (.num 1)))
      (.unop .neg (.name b)) (.name b)).foldConst : ElabM RawExpr) =
      pure (.ternary (.binop .eqB (.name b) (.unop .neg (.num 1)))
        (.unop .neg (.name b)) (.name b)) := rfl
  unfold hoistWith
  rw [fold, pure_bind]
  dsimp only
  have br {α β : Type} (act : ElabM α) (f : α → ElabM β) :
      (act >>= f) sc (Γ,k) memo = (do
        let ((v,st),m) ← act sc (Γ,k) memo
        f v sc st m) := rfl
  rw [br, hrun]
  rfl

/-- A structural name consumes no callback or elaboration state. -/
theorem structural_name
    (record : (RawExpr → ElabM (SProg C × RawExpr)) → ElabRec C)
    (stmts : List RawStmt → ElabM (SProg C))
    (fallback : RawExpr → ElabM (SProg C × RawExpr)) (depth : Nat) (b : String) :
    ElabHoist.hoistFuel C record stmts fallback (depth+1) (.name b) =
      pure ([], .name b) := rfl
/-- The negative-one literal closes above fallback without allocating captures. -/
theorem structural_neg_one
    (record : (RawExpr → ElabM (SProg C × RawExpr)) → ElabRec C)
    (stmts : List RawStmt → ElabM (SProg C))
    (fallback : RawExpr → ElabM (SProg C × RawExpr)) (depth : Nat)
    (Γ : ECtx) (k : Nat) (sc : ElabScope) (memo : CallMemo) :
    ElabHoist.hoistFuel C record stmts fallback (depth+2) (.unop .neg (.num 1))
      sc (Γ,k) memo = .ok ((([],.unop .neg (.num 1)),(Γ,k)),memo) := by
  rfl
/-- The actual structural equality condition closes for both binary schedules. -/
theorem structural_condition
    (record : (RawExpr → ElabM (SProg C × RawExpr)) → ElabRec C)
    (stmts : List RawStmt → ElabM (SProg C))
    (fallback : RawExpr → ElabM (SProg C × RawExpr)) (depth : Nat)
    (Γ : ECtx) (k : Nat) (sc : ElabScope) (memo : CallMemo) (b : String) :
    ElabHoist.hoistFuel C record stmts fallback (depth+3)
      (.binop .eqB (.name b) (.unop .neg (.num 1))) sc (Γ,k) memo =
      .ok ((([],.binop .eqB (.name b) (.unop .neg (.num 1))),(Γ,k)),memo) := by
  let h := ElabHoist.hoistFuel C record stmts fallback (depth+2)
  change (do
    let _ ← read
    let (P,e) ← hoistBinopWith C h .eqB (.name b) (.unop .neg (.num 1))
    let (Q,e) ← narrowCapture C e
    pure (P++Q,e)) sc (Γ,k) memo = _
  have nh : h (.name b) = pure ([],.name b) := rfl
  have lh : h (.unop .neg (.num 1)) = pure ([],.unop .neg (.num 1)) := by
    funext sc st memo
    rcases st with ⟨Γ,k⟩
    exact structural_neg_one C record stmts fallback depth Γ k sc memo
  have rr {α : Type} (f : ElabScope → ElabM α) :
      (read >>= f) sc (Γ,k) memo = f sc sc (Γ,k) memo := rfl
  have cr {α : Type} (f : ECtx → ElabM α) :
      (ctx >>= f) sc (Γ,k) memo = f Γ sc (Γ,k) memo := rfl
  have hn : hasNarrow C Γ (.name b) = false := by
    simp [hasNarrow, checkedNarrow?, RawExpr.any]
  have hl : hasNarrow C Γ (.unop .neg (.num 1)) = false := by
    have nt : intTyOf C Γ (.unop .neg (.num 1)) = none := rfl
    simp only [hasNarrow, RawExpr.any, checkedNarrow?, nt]
    rfl
  simp only [rr]
  cases order : C.evalOrder.binaryLeftToRight <;>
    simp only [hoistBinopWith, hoistPairWith, order, Bool.false_eq_true, if_false, if_true,
      nh, lh, pure_bind, bind_assoc, rr, cr]
  all_goals
    simp [captureBefore, powerDataNeeded, hn, hl, rr, cr,
      RawExpr.hasIncDec, RawExpr.hasIdxLen, RawExpr.hasCast, RawExpr.any]
    rfl

/-- One structural ternary layer exposes exactly the existing overridden record. -/
theorem structural_ternary_step
    (record : (RawExpr → ElabM (SProg C × RawExpr)) → ElabRec C)
    (stmts : List RawStmt → ElabM (SProg C))
    (fallback : RawExpr → ElabM (SProg C × RawExpr)) (depth : Nat)
    (c a b : RawExpr) :
    let child := ElabHoist.hoistFuel C record stmts fallback depth
    ElabHoist.hoistFuel C record stmts fallback (depth+1) (.ternary c a b) =
      hoistWith C {record child with
        hoist := child
        elabStmtsP := stmts
        hoistArgs := hoistArgsWith C child
        hoistBinop := hoistBinopWith C child} (.ternary c a b) := by
  simp only [ElabHoist.hoistFuel, ElabHoist.structural, if_true]

/-- The full adjusted-divisor ternary closes with no callback or fallback premise. -/
theorem structural_divisor
    (record : (RawExpr → ElabM (SProg C × RawExpr)) → ElabRec C)
    (stmts : List RawStmt → ElabM (SProg C))
    (fallback : RawExpr → ElabM (SProg C × RawExpr)) (depth : Nat)
    (Γ : ECtx) (k : Nat) (sc : ElabScope) (memo : CallMemo) (b : String)
    (hb : Semantics.lookupBy b Γ = some (.val .int 256))
    (ib : Idx Γ.toNCtx.ctx (.val .int))
    (htb : Γ.toNCtx.lookupTy (Var.ofName b) = some (.val .int))
    (hib : Γ.toNCtx.idx (Var.ofName b) (.val .int) = .ok ib) :
    let e := RawExpr.ternary (.binop .eqB (.name b) (.unop .neg (.num 1)))
      (.unop .neg (.name b)) (.name b)
    ElabHoist.hoistFuel C record stmts fallback (depth+4) e sc (Γ,k) memo =
      .ok ((([],e),(Γ,k)),memo) := by
  dsimp only
  rw [structural_ternary_step]
  apply fullwidth_divisor_hoist_factor C _ Γ Γ k k memo memo sc b []
    (.binop .eqB (.name b) (.unop .neg (.num 1))) hb ib htb hib
  exact structural_condition C record stmts fallback depth Γ k sc memo b

/-- The candidate depth wrapper uses its actual node budget for the adjusted divisor. -/
theorem fullwidth_divisor_hoistDepth (stmt : RawStmt → ElabM (SProg C))
    (depth : Nat) (Γ : ECtx) (k : Nat) (sc : ElabScope) (memo : CallMemo) (b : String)
    (hb : Semantics.lookupBy b Γ = some (.val .int 256))
    (ib : Idx Γ.toNCtx.ctx (.val .int))
    (htb : Γ.toNCtx.lookupTy (Var.ofName b) = some (.val .int))
    (hib : Γ.toNCtx.idx (Var.ofName b) (.val .int) = .ok ib) :
    let e := RawExpr.ternary (.binop .eqB (.name b) (.unop .neg (.num 1)))
      (.unop .neg (.name b)) (.name b)
    hoistDepth C stmt (depth+1) e sc (Γ,k) memo = .ok ((([],e),(Γ,k)),memo) := by
  dsimp only
  unfold hoistDepth hoistWithCallbacks ElabHoist.namedStructural ElabHoist.hoistStructural
  exact structural_divisor C _ _ _ 4 Γ k sc memo b hb ib htb hib

/-- The actual candidate expression entry leaves the generated divisor ternary intact. -/
theorem fullwidth_divisor_hoist (stmt : RawStmt → ElabM (SProg C))
    (Γ : ECtx) (k : Nat) (sc : ElabScope) (memo : CallMemo) (b : String)
    (hb : Semantics.lookupBy b Γ = some (.val .int 256))
    (ib : Idx Γ.toNCtx.ctx (.val .int))
    (htb : Γ.toNCtx.lookupTy (Var.ofName b) = some (.val .int))
    (hib : Γ.toNCtx.idx (Var.ofName b) (.val .int) = .ok ib) :
    let e := RawExpr.ternary (.binop .eqB (.name b) (.unop .neg (.num 1)))
      (.unop .neg (.name b)) (.name b)
    hoist C stmt e sc (Γ,k) memo = .ok ((([],e),(Γ,k)),memo) := by
  apply fullwidth_divisor_hoistDepth C stmt _ Γ k sc memo b hb ib htb hib

/-- Actual raw type of the adjusted full-width quotient, including coincident names. -/
theorem fullwidth_quotient_type (Γ : ECtx) (a b : String)
    (ha : Semantics.lookupBy a Γ = some (.val .int 256))
    (hb : Semantics.lookupBy b Γ = some (.val .int 256)) :
    intTyOf C Γ (.binop .div (.name a)
      (.ternary (.binop .eqB (.name b) (.unop .neg (.num 1)))
        (.unop .neg (.name b)) (.name b))) = some (.int,256) := by
  have ta := raw_name_type C Γ a .int 256 [] ha
  have tb := raw_name_type C Γ b .int 256 [] hb
  change joinIT (intTyOf C Γ (.name a))
    (joinIT (intTyOf C Γ (.name b)) (intTyOf C Γ (.name b))) = _
  rw [ta,tb]
  rfl

/-- Actual synthesis of division by the adjusted divisor; no nonzero premise. -/
theorem fullwidth_quotient_synth (Γ : NCtx) (a b : String)
    (ia ib : Idx Γ.ctx (.val .int))
    (hta : Γ.lookupTy (Var.ofName a) = some (.val .int))
    (hia : Γ.idx (Var.ofName a) (.val .int) = .ok ia)
    (htb : Γ.lookupTy (Var.ofName b) = some (.val .int))
    (hib : Γ.idx (Var.ofName b) (.val .int) = .ok ib) :
    synth C Γ (.binop .div (.name a)
      (.ternary (.binop .eqB (.name b) (.unop .neg (.num 1)))
        (.unop .neg (.name b)) (.name b))) =
      .ok (.val .int (.binop .div rfl rfl (.simple (.local ia))
        (.ternary (.binop .eqB rfl rfl (.simple (.local ib)) (.simple (.lit (-1) (by decide))))
          (.unop .neg rfl rfl (.simple (.local ib))) (.simple (.local ib))))) := by
  have sa := name_synth C Γ a .int ia hta hia
  have ca := name_check C Γ a .int ia hta hia
  have cb := fullwidth_divisor_check C Γ b ib htb hib
  rw [synth]
  simp only [RawExpr.constRat?, RawExpr.isLit, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, bind, Except.bind, sa, TExpr.toVal?]
  simp only [ca,cb]
  rfl
  all_goals intros; contradiction

/-- The actual word checker wraps the checked adjusted quotient in toUint. -/
theorem fullwidth_word_check (Γ : NCtx) (a b : String)
    (ia ib : Idx Γ.ctx (.val .int))
    (hta : Γ.lookupTy (Var.ofName a) = some (.val .int))
    (hia : Γ.idx (Var.ofName a) (.val .int) = .ok ia)
    (htb : Γ.lookupTy (Var.ofName b) = some (.val .int))
    (hib : Γ.idx (Var.ofName b) (.val .int) = .ok ib) :
    check C Γ .uint (.unop .toUint (.binop .div (.name a)
      (.ternary (.binop .eqB (.name b) (.unop .neg (.num 1)))
        (.unop .neg (.name b)) (.name b)))) =
      .ok (.unop .toUint rfl rfl (.binop .div rfl rfl (.simple (.local ia))
        (.ternary (.binop .eqB rfl rfl (.simple (.local ib)) (.simple (.lit (-1) (by decide))))
          (.unop .neg rfl rfl (.simple (.local ib))) (.simple (.local ib))))) := by
  have hs := synth_unary C Γ .toUint .int _ _ (by decide) rfl
    (fullwidth_quotient_synth C Γ a b ia ib hta hia htb hib)
  rw [check,checkVia,hs]
  rfl
  all_goals intros; simp_all

/-- The actual uint capture checks the adjusted quotient and retains freshness refusal. -/
theorem fullwidth_uint_capture (Γ : ECtx) (a b : String) (k : Nat)
    (ha : Semantics.lookupBy a Γ = some (.val .int 256))
    (hb : Semantics.lookupBy b Γ = some (.val .int 256))
    (ia ib : Idx Γ.toNCtx.ctx (.val .int))
    (hta : Γ.toNCtx.lookupTy (Var.ofName a) = some (.val .int))
    (hia : Γ.toNCtx.idx (Var.ofName a) (.val .int) = .ok ia)
    (htb : Γ.toNCtx.lookupTy (Var.ofName b) = some (.val .int))
    (hib : Γ.toNCtx.idx (Var.ofName b) (.val .int) = .ok ib)
    (sc : ElabScope) (memo : CallMemo) :
    castCapture C "uint" (.binop .div (.name a)
      (.ternary (.binop .eqB (.name b) (.unop .neg (.num 1)))
        (.unop .neg (.name b)) (.name b))) sc (Γ,k) memo = (do
      checkFresh C Γ (toString (Var.fresh "se" k))
      pure ((([SStmt.of Γ.toNCtx (.declLocal .uint (.fresh "se" k)
        (some (.unop .toUint rfl rfl (.binop .div rfl rfl (.simple (.local ia))
          (.ternary (.binop .eqB rfl rfl (.simple (.local ib)) (.simple (.lit (-1) (by decide))))
            (.unop .neg rfl rfl (.simple (.local ib))) (.simple (.local ib)))))))],
        .name (toString (Var.fresh "se" k))),
        ((toString (Var.fresh "se" k), .val .uint 256)::Γ,k+1)),memo)) := by
  have ty := fullwidth_quotient_type C Γ a b ha hb
  have hc := fullwidth_word_check C Γ.toNCtx a b ia ib hta hia htb hib
  have ct : castTy? "uint" = some (.uint,256) := by
    change castTy? ⟨['u','i','n','t']⟩ = _
    unfold castTy? narrowTy?
    simp only [Correctness.Lowering.Total.FunctionTypeParserLaws.startsWith_lit]
    simp only [show ("uint" : String).length = 4 from rfl]
    simp only [show ['u','i','n','t'].take 4 = "uint".data from rfl,
      decide_true, if_true, Correctness.Lowering.Total.FunctionTypeParserLaws.Str.drop_mk]
    rw [Correctness.Lowering.Total.FunctionTypeRoundTrip.toNat?_mk]
    decide +kernel
  rw [castCapture_run]
  simp only [ct,ty,RawExpr.litVal?,bind,Except.bind,pure,Except.pure]
  change (do
    let v ← check C Γ.toNCtx .uint (.unop .toUint (.binop .div (.name a)
      (.ternary (.binop .eqB (.name b) (.unop .neg (.num 1)))
        (.unop .neg (.name b)) (.name b))))
    checkFresh C Γ (toString (Var.fresh "se" k))
    pure ((([SStmt.of Γ.toNCtx (.declLocal .uint (.fresh "se" k) (some v))],
      RawExpr.name (toString (Var.fresh "se" k))),
      ((toString (Var.fresh "se" k),LocalTy.val .uint 256)::Γ,k+1)),memo)) = _
  rw [hc]
  rfl

/-- The enum operand checker refuses the signed quotient before any allocation. -/
theorem fullwidth_quotient_uint_error (Γ : NCtx) (a b : String)
    (ia ib : Idx Γ.ctx (.val .int))
    (hta : Γ.lookupTy (Var.ofName a) = some (.val .int))
    (hia : Γ.idx (Var.ofName a) (.val .int) = .ok ia)
    (htb : Γ.lookupTy (Var.ofName b) = some (.val .int))
    (hib : Γ.idx (Var.ofName b) (.val .int) = .ok ib) :
    check C Γ .uint (.binop .div (.name a)
      (.ternary (.binop .eqB (.name b) (.unop .neg (.num 1)))
        (.unop .neg (.name b)) (.name b))) =
      .error "a int where a uint is expected" := by
  have hs := fullwidth_quotient_synth C Γ a b ia ib hta hia htb hib
  rw [check]
  simp only [RawExpr.constRat?, RawExpr.isLit, Bool.false_and, Bool.false_eq_true, if_false]
  rw [checkVia,hs]
  rfl

/-- Actual enum-name collision preserves the exact early error and returns no state. -/
theorem fullwidth_enum_capture_error (Γ : ECtx) (a b : String) (members k : Nat)
    (ia ib : Idx Γ.toNCtx.ctx (.val .int))
    (hta : Γ.toNCtx.lookupTy (Var.ofName a) = some (.val .int))
    (hia : Γ.toNCtx.idx (Var.ofName a) (.val .int) = .ok ia)
    (htb : Γ.toNCtx.lookupTy (Var.ofName b) = some (.val .int))
    (hib : Γ.toNCtx.idx (Var.ofName b) (.val .int) = .ok ib)
    (sc : ElabScope) (memo : CallMemo) :
    enumCapture C members (.binop .div (.name a)
      (.ternary (.binop .eqB (.name b) (.unop .neg (.num 1)))
        (.unop .neg (.name b)) (.name b))) sc (Γ,k) memo =
      .error "a int where a uint is expected" := by
  have hc := fullwidth_quotient_uint_error C Γ.toNCtx a b ia ib hta hia htb hib
  unfold enumCapture
  simp only [nctx, checkIn, hc, bind, pure, get, getThe, MonadStateOf.get,
    ReaderT.bind, StateT.bind, StateT.get, ReaderT.pure, StateT.pure,
    ElabM.lift, StateT.lift, liftM, monadLift, MonadLift.monadLift, Except.bind, Except.pure]


/-- info: 'Solidity.UncheckedQuotRemProducerV2.fullwidth_neg_hasNarrow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms fullwidth_neg_hasNarrow
/-- info: 'Solidity.UncheckedQuotRemProducerV2.fullwidth_branch_power' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms fullwidth_branch_power
/-- info: 'Solidity.UncheckedQuotRemProducerV2.fullwidth_neg_synth' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms fullwidth_neg_synth
/-- info: 'Solidity.UncheckedQuotRemProducerV2.fullwidth_divisor_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms fullwidth_divisor_check
/-- info: 'Solidity.UncheckedQuotRemProducerV2.fullwidth_divisor_branch_trigger' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms fullwidth_divisor_branch_trigger
/-- info: 'Solidity.UncheckedQuotRemProducerV2.fullwidth_divisor_hoist_factor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms fullwidth_divisor_hoist_factor
/-- info: 'Solidity.UncheckedQuotRemProducerV2.fullwidth_divisor_hoist_error' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms fullwidth_divisor_hoist_error
/-- info: 'Solidity.UncheckedQuotRemProducerV2.structural_name' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms structural_name
/-- info: 'Solidity.UncheckedQuotRemProducerV2.structural_neg_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms structural_neg_one
/-- info: 'Solidity.UncheckedQuotRemProducerV2.structural_condition' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms structural_condition
/-- info: 'Solidity.UncheckedQuotRemProducerV2.structural_ternary_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms structural_ternary_step
/-- info: 'Solidity.UncheckedQuotRemProducerV2.structural_divisor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms structural_divisor
/-- info: 'Solidity.UncheckedQuotRemProducerV2.fullwidth_divisor_hoistDepth' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms fullwidth_divisor_hoistDepth
/-- info: 'Solidity.UncheckedQuotRemProducerV2.fullwidth_divisor_hoist' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms fullwidth_divisor_hoist
/-- info: 'Solidity.UncheckedQuotRemProducerV2.fullwidth_quotient_type' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms fullwidth_quotient_type
/-- info: 'Solidity.UncheckedQuotRemProducerV2.fullwidth_quotient_synth' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms fullwidth_quotient_synth
/-- info: 'Solidity.UncheckedQuotRemProducerV2.fullwidth_word_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms fullwidth_word_check
/-- info: 'Solidity.UncheckedQuotRemProducerV2.fullwidth_uint_capture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fullwidth_uint_capture
/-- info: 'Solidity.UncheckedQuotRemProducerV2.fullwidth_quotient_uint_error' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms fullwidth_quotient_uint_error
/-- info: 'Solidity.UncheckedQuotRemProducerV2.fullwidth_enum_capture_error' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms fullwidth_enum_capture_error
end Solidity.UncheckedQuotRemProducerV2

namespace Solidity.UncheckedQuotRemProducerV2
variable (C : Contract) [FreshNames]
/-- The complete adjusted divisor has no narrow-operation trigger at raw int256. -/
theorem fullwidth_divisor_hasNarrow (Γ : ECtx) (b : String)
    (hb : Semantics.lookupBy b Γ = some (.val .int 256)) :
    hasNarrow C Γ (.ternary (.binop .eqB (.name b) (.unop .neg (.num 1)))
      (.unop .neg (.name b)) (.name b)) = false := by
  have tb := raw_name_type C Γ b .int 256 [] hb
  have tn : intTyOf C Γ (.unop .neg (.name b)) = some (.int,256) := tb
  have tl : intTyOf C Γ (.unop .neg (.num 1)) = none := rfl
  have tc : intTyOf C Γ (.binop .eqB (.name b) (.unop .neg (.num 1))) = some (.bool,256) := rfl
  simp only [hasNarrow, RawExpr.any, checkedNarrow?, tn, tl, tc]
  rfl

/-- Actual structural quotient hoisting closes at sufficient depth in both schedules. -/
theorem structural_fullwidth_quotient
    (record : (RawExpr → ElabM (SProg C × RawExpr)) → ElabRec C)
    (stmts : List RawStmt → ElabM (SProg C))
    (fallback : RawExpr → ElabM (SProg C × RawExpr)) (depth : Nat)
    (Γ : ECtx) (k : Nat) (sc : ElabScope) (memo : CallMemo) (a b : String)
    (ha : Semantics.lookupBy a Γ = some (.val .int 256))
    (hb : Semantics.lookupBy b Γ = some (.val .int 256))
    (ib : Idx Γ.toNCtx.ctx (.val .int))
    (htb : Γ.toNCtx.lookupTy (Var.ofName b) = some (.val .int))
    (hib : Γ.toNCtx.idx (Var.ofName b) (.val .int) = .ok ib) :
    let d := RawExpr.ternary (.binop .eqB (.name b) (.unop .neg (.num 1)))
      (.unop .neg (.name b)) (.name b)
    ElabHoist.hoistFuel C record stmts fallback (depth+5) (.binop .div (.name a) d)
      sc (Γ,k) memo = .ok ((([],.binop .div (.name a) d),(Γ,k)),memo) := by
  let d := RawExpr.ternary (.binop .eqB (.name b) (.unop .neg (.num 1)))
    (.unop .neg (.name b)) (.name b)
  let h := ElabHoist.hoistFuel C record stmts fallback (depth+4)
  change (do
    let _ ← read
    let (P,e) ← hoistBinopWith C h .div (.name a) d
    let (Q,e) ← narrowCapture C e
    pure (P++Q,e)) sc (Γ,k) memo = _
  have nh : h (.name a) = pure ([],.name a) := rfl
  have dh := structural_divisor C record stmts fallback depth Γ k sc memo b hb ib htb hib
  change h d sc (Γ,k) memo = .ok ((([],d),(Γ,k)),memo) at dh
  have dr {α : Type} (f : (SProg C × RawExpr) → ElabM α) :
      (h d >>= f) sc (Γ,k) memo = f ([],d) sc (Γ,k) memo := by
    change (do let ((v,st),m) ← h d sc (Γ,k) memo; f v sc st m) = _
    rw [dh]
    rfl
  have rr {α : Type} (f : ElabScope → ElabM α) :
      (read >>= f) sc (Γ,k) memo = f sc sc (Γ,k) memo := rfl
  have cr {α : Type} (f : ECtx → ElabM α) :
      (ctx >>= f) sc (Γ,k) memo = f Γ sc (Γ,k) memo := rfl
  have hn : hasNarrow C Γ (.name a) = false := by
    simp [hasNarrow, checkedNarrow?, RawExpr.any]
  have hd : hasNarrow C Γ d = false := fullwidth_divisor_hasNarrow C Γ b hb
  have cn : checkedNarrow? C Γ (.binop .div (.name a) d) = none := by
    have ty : intTyOf C Γ (.binop .div (.name a) d) = some (.int,256) :=
      fullwidth_quotient_type C Γ a b ha hb
    simp only [checkedNarrow?,ty]
    rfl
  dsimp only [d] at cn
  simp only [rr]
  cases order : C.evalOrder.binaryLeftToRight <;>
    simp only [hoistBinopWith, hoistPairWith, order, Bool.false_eq_true, if_false, if_true,
      nh, pure_bind, bind_assoc, rr, cr, dr]
  all_goals
    simp [captureBefore, powerDataNeeded, hn, hd, rr, cr,
      RawExpr.hasIncDec, RawExpr.hasIdxLen, RawExpr.hasCast, RawExpr.any, d]
    simp only [narrowCapture, cr, cn]
    rfl

/-- The actual positive-depth wrapper closes the ten-node adjusted quotient. -/
theorem fullwidth_quotient_hoistDepth (stmt : RawStmt → ElabM (SProg C))
    (depth : Nat) (Γ : ECtx) (k : Nat) (sc : ElabScope) (memo : CallMemo) (a b : String)
    (ha : Semantics.lookupBy a Γ = some (.val .int 256))
    (hb : Semantics.lookupBy b Γ = some (.val .int 256))
    (ib : Idx Γ.toNCtx.ctx (.val .int))
    (htb : Γ.toNCtx.lookupTy (Var.ofName b) = some (.val .int))
    (hib : Γ.toNCtx.idx (Var.ofName b) (.val .int) = .ok ib) :
    let q := RawExpr.binop .div (.name a)
      (.ternary (.binop .eqB (.name b) (.unop .neg (.num 1)))
        (.unop .neg (.name b)) (.name b))
    hoistDepth C stmt (depth+1) q sc (Γ,k) memo = .ok ((([],q),(Γ,k)),memo) := by
  dsimp only
  unfold hoistDepth hoistWithCallbacks ElabHoist.namedStructural ElabHoist.hoistStructural
  exact structural_fullwidth_quotient C _ _ _ 5 Γ k sc memo a b ha hb ib htb hib

/-- Actual generated uint-call hoisting reaches the selected enum or primitive action. -/
theorem fullwidth_uint_hoist_action (stmt : RawStmt → ElabM (SProg C))
    (depth : Nat) (Γ : ECtx) (k : Nat) (sc : ElabScope) (memo : CallMemo) (a b : String)
    (ha : Semantics.lookupBy a Γ = some (.val .int 256))
    (hb : Semantics.lookupBy b Γ = some (.val .int 256))
    (ib : Idx Γ.toNCtx.ctx (.val .int))
    (htb : Γ.toNCtx.lookupTy (Var.ofName b) = some (.val .int))
    (hib : Γ.toNCtx.idx (Var.ofName b) (.val .int) = .ok ib) :
    let q := RawExpr.binop .div (.name a)
      (.ternary (.binop .eqB (.name b) (.unop .neg (.num 1)))
        (.unop .neg (.name b)) (.name b))
    hoistDepth C stmt (depth+2) (.call "uint" [q]) sc (Γ,k) memo =
      (match Semantics.lookupBy "uint" C.enums with
      | some members => enumCapture C members.length q
      | none => castCapture C "uint" q) sc (Γ,k) memo := by
  let q := RawExpr.binop .div (.name a)
    (.ternary (.binop .eqB (.name b) (.unop .neg (.num 1)))
      (.unop .neg (.name b)) (.name b))
  change hoistDepth C stmt (depth+2) (.call "uint" [q]) sc (Γ,k) memo = _
  have qr : hoistDepth C stmt (depth+1) q sc (Γ,k) memo = .ok ((([],q),(Γ,k)),memo) :=
    fullwidth_quotient_hoistDepth C stmt depth Γ k sc memo a b ha hb ib htb hib
  have br {α β : Type} (act : ElabM α) (f : α → ElabM β) :
      (act >>= f) sc (Γ,k) memo = (do let ((v,st),m) ← act sc (Γ,k) memo; f v sc st m) := rfl
  have finish (act : ElabM (SProg C × RawExpr)) :
      (act >>= fun x => pure (x.1,x.2)) sc (Γ,k) memo = act sc (Γ,k) memo := by
    rw [br]
    cases hx : act sc (Γ,k) memo with
    | error err => rfl
    | ok out =>
      rcases out with ⟨⟨⟨P,e⟩,st⟩,m⟩
      rfl
  have sel := select_uint C sc q
  cases he : Semantics.lookupBy "uint" C.enums with
  | none =>
    rw [he] at sel
    rw [hoistDepth_conversion C stmt (depth+1) sc (Γ,k) memo "uint" q .cast sel]
    rw [br,qr]
    simp only [bind,Except.bind,ElabAgree.Conversion.Arm.capture,List.nil_append]
    exact finish _
  | some members =>
    rw [he] at sel
    rw [hoistDepth_conversion C stmt (depth+1) sc (Γ,k) memo "uint" q (.enum members.length) sel]
    rw [br,qr]
    simp only [bind,Except.bind,ElabAgree.Conversion.Arm.capture,List.nil_append]
    exact finish _

/-- Actual generated uint-call result, including selection refusal and full capture state. -/
theorem fullwidth_uint_hoist_run (stmt : RawStmt → ElabM (SProg C))
    (depth : Nat) (Γ : ECtx) (a b : String) (k : Nat)
    (ha : Semantics.lookupBy a Γ = some (.val .int 256))
    (hb : Semantics.lookupBy b Γ = some (.val .int 256))
    (ia ib : Idx Γ.toNCtx.ctx (.val .int))
    (hta : Γ.toNCtx.lookupTy (Var.ofName a) = some (.val .int))
    (hia : Γ.toNCtx.idx (Var.ofName a) (.val .int) = .ok ia)
    (htb : Γ.toNCtx.lookupTy (Var.ofName b) = some (.val .int))
    (hib : Γ.toNCtx.idx (Var.ofName b) (.val .int) = .ok ib)
    (sc : ElabScope) (memo : CallMemo) :
    hoistDepth C stmt (depth+2) (.call "uint" [.binop .div (.name a)
      (.ternary (.binop .eqB (.name b) (.unop .neg (.num 1)))
        (.unop .neg (.name b)) (.name b))]) sc (Γ,k) memo =
      match Semantics.lookupBy "uint" C.enums with
      | some _ => .error "a int where a uint is expected"
      | none => (do
      checkFresh C Γ (toString (Var.fresh "se" k))
      pure ((([SStmt.of Γ.toNCtx (.declLocal .uint (.fresh "se" k)
        (some (.unop .toUint rfl rfl (.binop .div rfl rfl (.simple (.local ia))
          (.ternary (.binop .eqB rfl rfl (.simple (.local ib)) (.simple (.lit (-1) (by decide))))
            (.unop .neg rfl rfl (.simple (.local ib))) (.simple (.local ib)))))))],
        .name (toString (Var.fresh "se" k))),
        ((toString (Var.fresh "se" k), .val .uint 256)::Γ,k+1)),memo)) := by
  rw [fullwidth_uint_hoist_action C stmt depth Γ k sc memo a b ha hb ib htb hib]
  cases he : Semantics.lookupBy "uint" C.enums with
  | none => exact fullwidth_uint_capture C Γ a b k ha hb ia ib hta hia htb hib sc memo
  | some members => exact fullwidth_enum_capture_error C Γ a b members.length k ia ib hta hia htb hib sc memo


omit [FreshNames] in
/-- The actual literal range match, without specializing its primitive. -/
theorem sign_literal_at (Γ : NCtx) (p : PrimTy) (m : Nat)
    (hr : p.inRange (m : Int) = true) :
    litAt C Γ p (m : Int) = .ok (.lit (m : Int) hr) := by
  unfold litAt
  split
  · rfl
  · simp_all

/-- Literal synthesis uses the actual range test. -/
theorem sign_literal_synth (Γ : NCtx) (m : Nat)
    (hr : PrimTy.uint.inRange (m : Int) = true) :
    synth C Γ (.num m) = .ok (.val .uint (.simple (.lit (m : Int) hr))) := by
  rw [synth.eq_1, sign_literal_at C Γ .uint m hr]
  rfl

/-- The actual sign multiplier retains the complete post-condition tuple. -/
theorem fullwidth_sign_factor_hoist_factor (rc : ElabRec C) (m : Nat)
    (hm : PrimTy.uint.inRange (m : Int) = true)
    (Γ Γ' : ECtx) (k k' : Nat) (memo memo' : CallMemo)
    (sc : ElabScope) (b : String) (P : SProg C) (c : RawExpr)
    (hrun : rc.hoist (.binop .eqB (.name b) (.unop .neg (.num 1)))
      sc (Γ,k) memo = .ok (((P,c),(Γ',k')),memo')) :
    hoistWith C rc (.ternary (.binop .eqB (.name b) (.unop .neg (.num 1)))
      (.num m) (.num 1)) sc (Γ,k) memo =
      .ok (((P,.ternary c (.num m) (.num 1)),(Γ',k')),memo') := by
  have hn : hasNarrow C Γ' (.num m) = false := by
    simp [hasNarrow, RawExpr.any, checkedNarrow?]
  have hn' : hasNarrow C Γ' (.num 1) = false := by
    simp [hasNarrow, RawExpr.any, checkedNarrow?]
  have hs := sign_literal_synth C Γ'.toNCtx m hm
  have ht := sign_literal_synth C Γ'.toNCtx 1 (by decide)
  have fold : (liftM (RawExpr.ternary
      (.binop .eqB (.name b) (.unop .neg (.num 1)))
      (.num m) (.num 1)).foldConst : ElabM RawExpr) =
      pure (.ternary (.binop .eqB (.name b) (.unop .neg (.num 1)))
        (.num m) (.num 1)) := rfl
  unfold hoistWith
  rw [fold, pure_bind]
  have br {α β : Type} (act : ElabM α) (f : α → ElabM β) :
      (act >>= f) sc (Γ,k) memo = (do
        let ((v,st),m) ← act sc (Γ,k) memo
        f v sc st m) := rfl
  dsimp only
  rw [br, hrun]
  simp only [bind, Except.bind, hoistWith.stringsOnly, RawExpr.bytesLit?]
  have ctx_run {α : Type} (f : ECtx → ElabM α) :
      (ReaderT.bind ctx f) sc (Γ',k') memo' = f Γ' sc (Γ',k') memo' := rfl
  have read_run {α : Type} (f : ElabScope → ElabM α) :
      (ReaderT.bind read f) sc (Γ',k') memo' = f sc sc (Γ',k') memo' := rfl
  have nctx_run {α : Type} (f : NCtx → ElabM α) :
      (ReaderT.bind nctx f) sc (Γ',k') memo' = f Γ'.toNCtx sc (Γ',k') memo' := rfl
  have pr {α β : Type} (x : α) (f : α → ElabM β) :
      ReaderT.bind (pure x) f = f x := by rfl
  simp only [pr, ctx_run, read_run, nctx_run, hn, hn', hs, ht,
    RawExpr.hasCall, RawExpr.hasIncDec, RawExpr.any, powerDataNeeded,
    Option.isSome_none, Bool.false_or, Bool.or_false, Bool.and_false, Bool.false_eq_true, if_false]
  rfl


/-- The generated sign-factor ternary closes with no callback or fallback premise. -/
theorem structural_sign_factor
    (record : (RawExpr → ElabM (SProg C × RawExpr)) → ElabRec C)
    (stmts : List RawStmt → ElabM (SProg C))
    (fallback : RawExpr → ElabM (SProg C × RawExpr)) (depth : Nat)
    (Γ : ECtx) (k : Nat) (sc : ElabScope) (memo : CallMemo) (b : String) :
    let e := RawExpr.ternary (.binop .eqB (.name b) (.unop .neg (.num 1)))
      (.num (2 ^ 256 - 1)) (.num 1)
    ElabHoist.hoistFuel C record stmts fallback (depth+4) e sc (Γ,k) memo =
      .ok ((([],e),(Γ,k)),memo) := by
  dsimp only
  rw [structural_ternary_step]
  apply fullwidth_sign_factor_hoist_factor C _ (2 ^ 256 - 1) (by decide +kernel) Γ Γ k k memo memo sc b []
    (.binop .eqB (.name b) (.unop .neg (.num 1)))
  exact structural_condition C record stmts fallback depth Γ k sc memo b

/-- The candidate depth wrapper uses its actual node budget for the sign factor. -/
theorem fullwidth_sign_factor_hoistDepth (stmt : RawStmt → ElabM (SProg C))
    (depth : Nat) (Γ : ECtx) (k : Nat) (sc : ElabScope) (memo : CallMemo) (b : String) :
    let e := RawExpr.ternary (.binop .eqB (.name b) (.unop .neg (.num 1)))
      (.num (2 ^ 256 - 1)) (.num 1)
    hoistDepth C stmt (depth+1) e sc (Γ,k) memo = .ok ((([],e),(Γ,k)),memo) := by
  dsimp only
  unfold hoistDepth hoistWithCallbacks ElabHoist.namedStructural ElabHoist.hoistStructural
  exact structural_sign_factor C _ _ _ 3 Γ k sc memo b


/-- The actual expression entry leaves the generated sign factor unchanged. -/
theorem fullwidth_sign_factor_hoist (stmt : RawStmt → ElabM (SProg C))
    (Γ : ECtx) (k : Nat) (sc : ElabScope) (memo : CallMemo) (b : String) :
    let e := RawExpr.ternary (.binop .eqB (.name b) (.unop .neg (.num 1)))
      (.num (2 ^ 256 - 1)) (.num 1)
    hoist C stmt e sc (Γ,k) memo = .ok ((([],e),(Γ,k)),memo) := by
  apply fullwidth_sign_factor_hoistDepth C stmt _ Γ k sc memo b

/-- Literal ternary synthesis follows the actual condition and two range checks. -/
theorem factor_literal_ternary (Γ : NCtx) (c : RawExpr) (m : Nat)
    (v : Val C Γ.ctx .bool) (hc : check C Γ .bool c = .ok v)
    (hr : PrimTy.uint.inRange (m : Int) = true) :
    synth C Γ (.ternary c (.num m) (.num 1)) =
      .ok (.val .uint (.ternary v (.simple (.lit (m : Int) hr))
        (.simple (.lit 1 (by decide))))) := by
  have nm : decide ((m : Int) < 0) = false := by simp
  have one : decide (((1 : Nat) : Int) < 0) = false := rfl
  have lm := literal_check C Γ .uint m hr
  have l1 : check C Γ .uint (.num 1) = .ok (.simple (.lit 1 (by decide))) :=
    literal_check C Γ .uint 1 (by decide)
  rw [synth]
  simp only [RawExpr.litVal?]
  rw [nm, one]
  change (do
    let vc ← check C Γ .bool c
    let va ← check C Γ .uint (.num m)
    let vb ← check C Γ .uint (.num 1)
    pure (TExpr.val .uint (.ternary vc va vb))) = _
  simp only [hc, lm, l1, bind, Except.bind, pure, Except.pure]

/-- The factor's actual comparison checks the supplied signed operand slot. -/
theorem factor_condition_check (Γ : NCtx) (b : String)
    (ib : Idx Γ.ctx (.val .int))
    (htb : Γ.lookupTy (Var.ofName b) = some (.val .int))
    (hib : Γ.idx (Var.ofName b) (.val .int) = .ok ib) :
    check C Γ .bool (.binop .eqB (.name b) (.unop .neg (.num 1))) =
      .ok (.binop .eqB rfl rfl (.simple (.local ib))
        (.simple (.lit (-1) (by decide)))) := by
  have hs := name_synth C Γ b .int ib htb hib
  have hc := name_check C Γ b .int ib htb hib
  have ln : litAt C Γ .int (-1) = .ok (.lit (-1) (by decide)) := rfl
  simp [check, checkVia, synth, hs, hc, TExpr.toVal?, RawExpr.isLit, RawExpr.constRat?, ln, bind, Except.bind, pure, Except.pure,
    BinOp.accepts, BinOp.ret, BinOp.isArith]

/-- Ternary checking consumes its actual synthesized scalar value. -/
theorem factor_ternary_check_value (Γ : NCtx) (p : PrimTy) (c a b : RawExpr)
    (v : Val C Γ.ctx p)
    (hs : synth C Γ (.ternary c a b) = .ok (.val p v)) :
    check C Γ p (.ternary c a b) = .ok v := by
  rw [check, checkVia, hs]
  simp [bind, Except.bind, TExpr.toVal?, pure, Except.pure]
  all_goals intros; contradiction

/-- Actual sign-factor checking, with all internal checker premises discharged. -/
theorem sign_factor_check (Γ : NCtx) (b : String) (m : Nat)
    (range : PrimTy.uint.inRange (m : Int) = true)
    (ib : Idx Γ.ctx (.val .int))
    (htb : Γ.lookupTy (Var.ofName b) = some (.val .int))
    (hib : Γ.idx (Var.ofName b) (.val .int) = .ok ib) :
    check C Γ .uint (.ternary (.binop .eqB (.name b) (.unop .neg (.num 1)))
      (.num m) (.num 1)) =
      .ok (.ternary (.binop .eqB rfl rfl (.simple (.local ib))
        (.simple (.lit (-1) (by decide))))
        (.simple (.lit (m : Int) range)) (.simple (.lit 1 (by decide)))) := by
  apply factor_ternary_check_value
  exact factor_literal_ternary C Γ _ m _
    (factor_condition_check C Γ b ib htb hib) range

/-- The actual full-width sign factor checks from the signed condition slot. -/
theorem fullwidth_sign_factor_check (Γ : NCtx) (b : String)
    (ib : Idx Γ.ctx (.val .int))
    (htb : Γ.lookupTy (Var.ofName b) = some (.val .int))
    (hib : Γ.idx (Var.ofName b) (.val .int) = .ok ib) :
    check C Γ .uint (.ternary (.binop .eqB (.name b) (.unop .neg (.num 1)))
      (.num (2 ^ 256 - 1)) (.num 1)) =
      .ok (.ternary (.binop .eqB rfl rfl (.simple (.local ib))
        (.simple (.lit (-1) (by decide))))
        (.simple (.lit ((2 ^ 256 - 1 : Nat) : Int) (by decide +kernel)))
        (.simple (.lit 1 (by decide)))) := by
  exact sign_factor_check C Γ b (2 ^ 256 - 1) (by decide +kernel) ib htb hib

/-- An unsigned condition slot retains the real negative-literal type refusal. -/
theorem factor_condition_uint_error (Γ : NCtx) (b : String)
    (ib : Idx Γ.ctx (.val .uint))
    (htb : Γ.lookupTy (Var.ofName b) = some (.val .uint))
    (hib : Γ.idx (Var.ofName b) (.val .uint) = .ok ib) :
    check C Γ .bool (.binop .eqB (.name b) (.unop .neg (.num 1))) =
      .error "a int where a uint is expected" := by
  have hs := name_synth C Γ b .uint ib htb hib
  have hc := name_check C Γ b .uint ib htb hib
  have ln : litAt C Γ .int (-1) = .ok (.lit (-1) (by decide)) := rfl
  simp [check, checkVia, synth, hs, hc, TExpr.toVal?, RawExpr.isLit,
    RawExpr.constRat?, ln, bind, Except.bind, pure, Except.pure,
    BinOp.accepts, BinOp.isArith]
  rfl

/-- Literal ternary synthesis propagates condition failure before branch checking. -/
theorem factor_literal_ternary_error (Γ : NCtx) (c : RawExpr) (m : Nat)
    (err : String) (hc : check C Γ .bool c = .error err) :
    synth C Γ (.ternary c (.num m) (.num 1)) = .error err := by
  rw [synth]
  simp only [RawExpr.litVal?, hc, bind, Except.bind]

/-- The factor retains a condition refusal through actual scalar checking. -/
theorem sign_factor_uint_error (Γ : NCtx) (b : String) (m : Nat)
    (ib : Idx Γ.ctx (.val .uint))
    (htb : Γ.lookupTy (Var.ofName b) = some (.val .uint))
    (hib : Γ.idx (Var.ofName b) (.val .uint) = .ok ib) :
    check C Γ .uint (.ternary (.binop .eqB (.name b) (.unop .neg (.num 1)))
      (.num m) (.num 1)) = .error "a int where a uint is expected" := by
  have hs := factor_literal_ternary_error C Γ _ m _
    (factor_condition_uint_error C Γ b ib htb hib)
  rw [check, checkVia, hs]
  rfl
  all_goals intros; contradiction


/-- info: 'Solidity.UncheckedQuotRemProducerV2.fullwidth_divisor_hasNarrow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms fullwidth_divisor_hasNarrow
/-- info: 'Solidity.UncheckedQuotRemProducerV2.structural_fullwidth_quotient' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms structural_fullwidth_quotient
/-- info: 'Solidity.UncheckedQuotRemProducerV2.fullwidth_quotient_hoistDepth' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms fullwidth_quotient_hoistDepth
/-- info: 'Solidity.UncheckedQuotRemProducerV2.fullwidth_uint_hoist_action' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms fullwidth_uint_hoist_action
/-- info: 'Solidity.UncheckedQuotRemProducerV2.fullwidth_uint_hoist_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms fullwidth_uint_hoist_run
/-- info: 'Solidity.UncheckedQuotRemProducerV2.sign_literal_at' depends on axioms: [propext] -/
#guard_msgs in
#print axioms sign_literal_at
/-- info: 'Solidity.UncheckedQuotRemProducerV2.sign_literal_synth' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms sign_literal_synth
/-- info: 'Solidity.UncheckedQuotRemProducerV2.fullwidth_sign_factor_hoist_factor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms fullwidth_sign_factor_hoist_factor
/-- info: 'Solidity.UncheckedQuotRemProducerV2.structural_sign_factor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms structural_sign_factor
/-- info: 'Solidity.UncheckedQuotRemProducerV2.fullwidth_sign_factor_hoistDepth' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms fullwidth_sign_factor_hoistDepth
/-- info: 'Solidity.UncheckedQuotRemProducerV2.fullwidth_sign_factor_hoist' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms fullwidth_sign_factor_hoist
/-- info: 'Solidity.UncheckedQuotRemProducerV2.factor_literal_ternary' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms factor_literal_ternary
/-- info: 'Solidity.UncheckedQuotRemProducerV2.factor_condition_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms factor_condition_check
/-- info: 'Solidity.UncheckedQuotRemProducerV2.factor_ternary_check_value' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms factor_ternary_check_value
/-- info: 'Solidity.UncheckedQuotRemProducerV2.sign_factor_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms sign_factor_check
/-- info: 'Solidity.UncheckedQuotRemProducerV2.fullwidth_sign_factor_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms fullwidth_sign_factor_check
/-- info: 'Solidity.UncheckedQuotRemProducerV2.factor_condition_uint_error' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms factor_condition_uint_error
/-- info: 'Solidity.UncheckedQuotRemProducerV2.factor_literal_ternary_error' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms factor_literal_ternary_error
/-- info: 'Solidity.UncheckedQuotRemProducerV2.sign_factor_uint_error' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms sign_factor_uint_error
end Solidity.UncheckedQuotRemProducerV2

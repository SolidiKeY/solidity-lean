import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr

/-! Wrapping assignment spellings retain their operation tag. These local facts
use actual child inference equations; they do not assert producer completeness. -/
namespace Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr

open Source (Syn STy Typed LVal)

/-- The producer expands wrapping compounds to an assignment of a binary value.
The tag is retained separately: this projection alone does not mean unchecked. -/
def WrapOp.assignSyntax (op : WrapOp) (a b : Syn .expr) : Syn .expr :=
  .assign .assign a (op.syntax a b)

/-- Original children, including non-v1 spellings, and the wrapping tag survive
compound expansion. Neither frozen decoder is extended by this carrier. -/
structure WrappingAssign (T : Tables) (R : CallSpellExt.Registry) (C : Contract)
    (op : WrapOp) (a b : RawExpr) (a' b' : Syn .expr) where
  target : Input T R C a a'
  rhs : Input T R C b b'

/-- The expanded producer input has a canonical spelling while retaining the
wrapping operation and both original children, including nested wrapping. -/
def WrappingAssign.expanded_input {T R C op a b a' b'}
    (h : WrappingAssign T R C op a b a' b') :
    Input T R C (.assign a (.binop op.raw a b)) (op.assignSyntax a' b') :=
  .assign h.target (.wrapping op h.target h.rhs)

/-- The ordinary frozen decoder deliberately refuses every wrapping compound. -/
theorem wrapping_assign_decoder_refused (op : WrapOp) :
    Decode.assignOp op.raw = none := by cases op <;> rfl

variable {Γ : Source.Ctx} {n : Nat} {a b : Syn .expr} {τ σ : STy}

/-- The expanded wrapping value is inferred at the assignment's recursive fuel;
conversion and local-reference refusal are the actual Source guards. -/
theorem inferN_wrappingAssign (op : WrapOp) {l : LVal Γ a τ}
    {d : Typed Γ (op.syntax a b) σ}
    (hl : LVal.inferN n Γ a = some ⟨τ, l⟩)
    (hr : Typed.inferN n Γ (op.syntax a b) = some ⟨σ, d⟩)
    (hi : σ.implicit Γ.isBase Γ.mapFree τ = true)
    (hm : Γ.assignRefused τ a = false) :
    Typed.inferN (n + 1) Γ (op.assignSyntax a b) =
      some ⟨τ, .assign l d hi hm⟩ := inferN_assign hl hr hi hm

/-- Failed compound fit is a refusal even when both children infer. -/
theorem inferN_compound_refused (op : Source.AssignOp) (ho : op ≠ .assign)
    {l : LVal Γ a τ} {d : Typed Γ b σ}
    (hl : LVal.inferN n Γ a = some ⟨τ, l⟩)
    (hr : Typed.inferN n Γ b = some ⟨σ, d⟩)
    (hf : op.fits Γ.isBase Γ.mapFree σ τ = false) :
    Typed.inferN (n + 1) Γ (.assign op a b) = none := by
  cases op <;> first | exact False.elim (ho rfl) |
    (change (LVal.inferN n Γ a >>= _) = _; simp [hl, hr, hf])

private theorem const_none {s : Syn .expr} (h : s.const = none) :
    Source.tryConst Γ s = none := by
  unfold Source.tryConst; split
  · rename_i hc _ _; rw [h] at hc; cases hc
  · rfl

private theorem const_some {s : Syn .expr} {q : Source.Q} (hc : s.const = some q)
    (ha : s.isAddressLit = false) (hx : s.hexLen? = none) :
    Source.tryConst Γ s = some ⟨.rational q, .const hc ha hx⟩ := by
  unfold Source.tryConst; split
  · rename_i q' hc' _ _; cases hc.symm.trans hc'; rfl
  · rename_i h; exact absurd hx (h q hc ha)

/-- Arithmetic wrapping operands use the actual common-type check when the
constant-first branch has no value. Constant outputs are handled separately. -/
theorem inferN_wrappingArithmetic (op : WrapOp) (hp : op ≠ .pow)
    {da : Typed Γ a τ} {db : Typed Γ b σ} {υ : STy}
    (ha : Typed.inferN n Γ a = some ⟨τ, da⟩)
    (hb : Typed.inferN n Γ b = some ⟨σ, db⟩)
    (hconst : (op.syntax a b).const = none)
    (hc : STy.common? Γ.isBase Γ.mapFree τ σ = some υ) (hn : υ.isNumeric = true) :
    ∃ d, Typed.inferN (n + 1) Γ (op.syntax a b) = some ⟨υ, d⟩ := by
  cases op <;> first | exact False.elim (hp rfl) |
    (refine ⟨.arith rfl da db hc hn rfl, ?_⟩
     simp only [WrapOp.syntax] at hconst ⊢
     rw [Typed.inferN, const_none hconst]
     change Source.inferBin Γ _ a b .arith _ (Typed.inferN n Γ a) (Typed.inferN n Γ b) = _
     rw [ha, hb]
     unfold Source.inferBin
     split <;> first | (rename_i h _ _ _; cases h; done) | skip
     dsimp only
     split <;> rename_i h <;> have he := h.symm.trans hc <;> cases he
     rw [dif_pos hn]
     rfl)

/-- Constant-first inference is retained for every wrapping arithmetic tag. -/
theorem inferN_wrappingConst (op : WrapOp) {q : Source.Q}
    (hc : (op.syntax a b).const = some q) :
    ∃ d, Typed.inferN (n + 1) Γ (op.syntax a b) = some ⟨.rational q, d⟩ := by
  cases op <;> refine ⟨.const hc rfl rfl, ?_⟩ <;>
    (rw [Typed.inferN, const_some hc rfl rfl]; rfl)

private theorem power_const_none
    (h : (a.const.isSome && b.const.isSome) = false) : (Syn.exp a b).const = none := by
  show (b.const.bind fun q => q.int?.bind fun k => a.const.bind fun p => p.pow k) = none
  cases hb : b.const with
  | none => rfl
  | some q =>
    have ha : a.const = none := by
      cases ha : a.const <;>
        simp_all only [Option.isSome_none, Option.isSome_some, Bool.and_self, Bool.true_eq_false]
    dsimp only [Option.bind_some]
    rw [ha]
    cases q.int? <;> rfl

/-- Nonconstant power uses Source's integer-base and amount admission checks. -/
theorem inferN_powW {da : Typed Γ a τ} {db : Typed Γ b σ}
    (ha : Typed.inferN n Γ a = some ⟨τ, da⟩)
    (hb : Typed.inferN n Γ b = some ⟨σ, db⟩)
    (h1 : τ.shiftTy.isInt = true) (h2 : σ.isAmount = true)
    (h3 : (a.const.isSome && b.const.isSome) = false) :
    Typed.inferN (n + 1) Γ (WrapOp.pow.syntax a b) =
      some ⟨τ.shiftTy, .exp rfl da db h1 h2 h3⟩ := by
  change (Source.tryConst Γ (.exp a b)).orElse _ = _
  rw [const_none (power_const_none h3)]
  change Source.inferBin Γ _ a b .exp _ (Typed.inferN n Γ a) (Typed.inferN n Γ b) = _
  rw [ha, hb]
  unfold Source.inferBin
  split <;> first | (rename_i h _ _ _; cases h; done) | skip
  dsimp only
  rw [dif_pos h1, dif_pos h2, dif_pos h3]

/-- Power compound expansion composes both operand equations at their actual
fuel with the target and assignment guards one level above. -/
theorem inferN_powW_assign {l : LVal Γ a τ} {da : Typed Γ a τ} {db : Typed Γ b σ}
    (hl : LVal.inferN (n + 1) Γ a = some ⟨τ, l⟩)
    (ha : Typed.inferN n Γ a = some ⟨τ, da⟩)
    (hb : Typed.inferN n Γ b = some ⟨σ, db⟩)
    (h1 : τ.shiftTy.isInt = true) (h2 : σ.isAmount = true)
    (h3 : (a.const.isSome && b.const.isSome) = false)
    (hi : τ.shiftTy.implicit Γ.isBase Γ.mapFree τ = true)
    (hm : Γ.assignRefused τ a = false) :
    Typed.inferN (n + 2) Γ (WrapOp.pow.assignSyntax a b) =
      some ⟨τ, .assign l (.exp rfl da db h1 h2 h3) hi hm⟩ :=
  inferN_wrappingAssign .pow hl (inferN_powW ha hb h1 h2 h3) hi hm

/-- Constant power is handled by the actual constant-first inference branch,
not excluded from the wrapping spelling domain. -/
theorem inferN_powW_const {q : Source.Q}
    (hc : (WrapOp.pow.syntax a b).const = some q) :
    Typed.inferN (n + 1) Γ (WrapOp.pow.syntax a b) =
      some ⟨.rational q, .const hc rfl rfl⟩ := by
  rw [Typed.inferN, const_some hc rfl rfl]; rfl

/-- Two constants whose power does not fold are refused by the actual amount
branch; successful child inference does not override this refusal. -/
theorem inferN_powW_unfolded {qa qb : Source.Q}
    {da : Typed Γ a τ} {db : Typed Γ b σ}
    (ha : Typed.inferN n Γ a = some ⟨τ, da⟩)
    (hb : Typed.inferN n Γ b = some ⟨σ, db⟩)
    (hca : a.const = some qa) (hcb : b.const = some qb)
    (hc : (WrapOp.pow.syntax a b).const = none) :
    Typed.inferN (n + 1) Γ (WrapOp.pow.syntax a b) = none := by
  rw [Typed.inferN, const_none hc]
  change Source.inferBin Γ _ a b .exp _ (Typed.inferN n Γ a) (Typed.inferN n Γ b) = _
  rw [ha, hb]
  unfold Source.inferBin
  split <;> first | (rename_i h _ _ _; cases h; done) | skip
  dsimp only
  simp only [hca, hcb, Option.isSome_some, Bool.and_self, Bool.true_eq_false]
  simp only [dite_false]
  split
  · split <;> rfl
  · rfl

/-- Expanded wrapping assignments evaluate their value before resolving the
write location. Reads in that value therefore precede the write. -/
theorem eval_assign_order {E : Source.Env} {Δ : Source.RCtx} {τ : STy}
    (G : Source.Glob E) (F : Source.Fr) (n : Nat)
    (l : Source.RLVal E Δ τ) (rhs : Source.RExpr E Δ τ)
    (plan : Source.FailureExecution.RuntimePlan := none) (known : Bool := true) :
    Source.evalE G F (n + 1) (.assign l rhs) plan known =
      Source.withLibraryCalldata known τ (do
        let v ← Source.evalE G F n rhs plan known
        let loc ← Source.evalLoc G F n l plan known
        let x ← Source.getV v
        Source.writeLoc F n loc x
        pure (.val x)) := rfl

/-- Power keeps the actual pair scheduler, including the pipeline's operand
order, then checks the amount before applying the frame's arithmetic mode. -/
theorem eval_power_order {E : Source.Env} {Δ : Source.RCtx} {τ σ : STy}
    (G : Source.Glob E) (F : Source.Fr) (n : Nat)
    (a : Source.RExpr E Δ τ) (b : Source.RExpr E Δ σ) (h : σ.isAmount = true)
    (plan : Source.FailureExecution.RuntimePlan := none) (known : Bool := true) :
    Source.evalE G F (n + 1) (.shiftLike .exp a b h) plan known =
      Source.withLibraryCalldata known τ (do
        let (x, k) ← Source.evalPair G F n a b plan known
        pure (.val (← Source.EM.lift (Source.shiftVal F.checked .exp
          (← Source.EM.lift k.amount) (← Source.getV x))))) := rfl

/-- The actual runtime compound step reads after resolving the target, and
writes only after conversion and the operation. The calldata guard is retained. -/
theorem eval_compound_order {E : Source.Env} {Δ : Source.RCtx} {τ σ : STy}
    (G : Source.Glob E) (F : Source.Fr) (n : Nat) (op : Source.AssignOp)
    (l : Source.RLVal E Δ τ) (rhs : Source.RExpr E Δ σ)
    (hf : op.fits E.isBase E.mapFree σ τ = true)
    (plan : Source.FailureExecution.RuntimePlan := none) (known : Bool := true) :
    Source.evalE G F (n + 1) (.compound op l rhs hf) plan known =
      Source.withLibraryCalldata known τ (do
        let v ← Source.evalE G F n rhs plan known
        let loc ← Source.evalLoc G F n l plan known
        let old ← Source.readLoc F loc
        let new ← match op.kind? with
          | some .shift =>
            Source.EM.lift (Source.shiftVal F.checked
              (if op = .shl then .shl else if op = .sar then .sar else .shr)
              (← Source.EM.lift v.amount) old)
          | _ => do
            let y ← Source.getV (← Source.convRV F n τ v)
            Source.EM.lift (Source.binVal F.checked op.binOp old y)
        Source.writeLoc F n loc new
        pure (.val new)) := rfl

variable (C : Contract) [FreshNames]

/-- Every wrapping compound takes the production expansion branch, retaining
narrow wrapping and its cast-sensitive callback choice before assignment. -/
theorem wrapping_compound_expansion (rc : ElabRec C) (op : WrapOp) (l r : RawExpr) :
    elabStmt1With C rc (.opAssign op.raw l r) = (do
      let e ← ElabM.lift (narrowWrapNode C (← read).unchecked (← ctx) (.binop op.raw l r))
      if e matches .call .. then rc.elabStmtP (.assign l e)
      else rc.elabStmt1 (.assign l e)) := by
  have h : (op.raw.isArith && !op.raw.hasCompoundAssign && op.raw != .pow) = true := by
    cases op <;> rfl
  change (if op.raw.isArith && !op.raw.hasCompoundAssign && op.raw != .pow
    then _ else _ : ElabM (SProg C)) = _
  rw [if_pos h]
  simp only [bind_pure, pure_bind]
  congr 1

/-- Successful wrapping production exposes the actual narrow-wrap result and
chosen assignment callback, including its original exception boundary. -/
theorem wrapping_compound_run (rc : ElabRec C) (op : WrapOp) (l r : RawExpr)
    (sc : ElabScope) (Γ : ECtx) (k : Nat) (m m' : CallMemo)
    (out : SProg C) (st' : ECtx × Nat) :
    elabStmt1With C rc (.opAssign op.raw l r) sc (Γ, k) m = .ok ((out, st'), m') ↔
      ∃ e, narrowWrapNode C sc.unchecked Γ (.binop op.raw l r) = .ok e ∧
        (if e matches .call .. then rc.elabStmtP (.assign l e)
          else rc.elabStmt1 (.assign l e)) sc (Γ, k) m = .ok ((out, st'), m') := by
  rw [wrapping_compound_expansion]
  cases h : narrowWrapNode C sc.unchecked Γ (.binop op.raw l r) <;>
    simp [ElabM.lift, ctx, bind, ReaderT.bind, StateT.bind, read, readThe, MonadReaderOf.read, ReaderT.read,
      get, getThe, MonadStateOf.get, StateT.get, pure, ReaderT.pure,
      StateT.pure, StateT.lift, Except.bind, Except.pure, liftM,
      monadLift, MonadLift.monadLift, h]

/-- Canonical spelling and actual Source inference compose for the *actual*
narrow-wrap result, including casts and masks. Its child carrier and equation
remain local obligations, not decoder-success or faithfulness assumptions. -/
theorem wrapping_producer_infers {T R} (rc : ElabRec C) (op : WrapOp)
    {l r e : RawExpr} {l' e' : Syn .expr} (sc : ElabScope) (ctx0 : ECtx)
    (k : Nat) (m m' : CallMemo) (out : SProg C) (st' : ECtx × Nat)
    (hn : narrowWrapNode C sc.unchecked ctx0 (.binop op.raw l r) = .ok e)
    (hp : (if (match (generalizing := false) e with | .call .. => true | _ => false) then rc.elabStmtP (.assign l e)
      else rc.elabStmt1 (.assign l e)) sc (ctx0, k) m = .ok ((out, st'), m'))
    (il : Input T R C l l') (ie : Input T R C e e')
    {lv : LVal Γ l' τ} {d : Typed Γ e' σ}
    (hl : LVal.inferN n Γ l' = some ⟨τ, lv⟩)
    (hr : Typed.inferN n Γ e' = some ⟨σ, d⟩)
    (hi : σ.implicit Γ.isBase Γ.mapFree τ = true)
    (hm : Γ.assignRefused τ l' = false) :
    elabStmt1With C rc (.opAssign op.raw l r) sc (ctx0, k) m = .ok ((out, st'), m') ∧
      Nonempty (Input T R C (.assign l e) (.assign .assign l' e')) ∧
      Typed.inferN (n + 1) Γ (.assign .assign l' e') = some ⟨τ, .assign lv d hi hm⟩ :=
  ⟨(wrapping_compound_run C rc op l r sc ctx0 k m m' out st').mpr ⟨e, hn, hp⟩,
    ⟨.assign il ie⟩, inferN_assign hl hr hi hm⟩

/-- Successful compound-expression production refuses an effectful target,
then executes exactly the statement callback before returning that target. -/
theorem compound_run (rc : ElabRec C) (e l r : RawExpr) (op : BinOp)
    (hf : e.foldConst = .ok (.opAssign op l r))
    (sc : ElabScope) (st st' : ECtx × Nat) (m m' : CallMemo)
    (out : SProg C × RawExpr) :
    hoistWith C rc e sc st m = .ok ((out, st'), m') ↔
      l.hasIncDec = false ∧ out.2 = l ∧
      rc.elabStmtsP [.opAssign op l r] sc st m = .ok ((out.1, st'), m') := by
  have hfold : (liftM e.foldConst : ElabM RawExpr) = pure (.opAssign op l r) := by
    rw [hf]; rfl
  unfold hoistWith
  rw [hfold]
  simp -zeta only [pure_bind]
  dsimp +zetaDelta only
  cases he : l.hasIncDec <;> simp
  · rcases out with ⟨P, e'⟩
    cases h : rc.elabStmtsP [.opAssign op l r] sc st m with
    | error err => simp [Functor.map, StateT.map, Except.map, h]
    | ok v =>
      rcases v with ⟨⟨Q, s⟩, memo⟩
      simp [Functor.map, StateT.map, Except.map, h,
        and_assoc, and_left_comm, eq_comm]
  · intro h; cases h

/-- The statement producer hoists RHS, captures it if required by the original
target, and only then hoists the target. Program concatenation retains order. -/
theorem compound_stmt (rc : ElabRec C) (op : BinOp) (l r : RawExpr) :
    hoistStmtWith C rc (.opAssign op l r) = (do
      let (P, r') ← rc.hoist r
      let (Pc, r'') ← if l.hasIncDec then captureExpr C r' else pure ([], r')
      let (Q, l') ← rc.hoist l
      pure (P ++ Pc ++ Q, .opAssign op l' r'')) := rfl

/-- Successful statement children compose at their actual intermediate states
and memos, without changing RHS/capture/target order. -/
theorem compound_stmt_of_runs (rc : ElabRec C) (op : BinOp) (l r r' r'' l' : RawExpr)
    (P Pc Q : SProg C) (sc : ElabScope)
    (s0 s1 s2 s3 : ECtx × Nat) (m0 m1 m2 m3 : CallMemo)
    (hr : rc.hoist r sc s0 m0 = .ok (((P, r'), s1), m1))
    (hc : (if l.hasIncDec then captureExpr C r' else pure ([], r')) sc s1 m1 =
      .ok (((Pc, r''), s2), m2))
    (hl : rc.hoist l sc s2 m2 = .ok (((Q, l'), s3), m3)) :
    hoistStmtWith C rc (.opAssign op l r) sc s0 m0 =
      .ok (((P ++ Pc ++ Q, .opAssign op l' r''), s3), m3) := by
  rw [compound_stmt]
  cases he : l.hasIncDec
  · simp only [he, Bool.false_eq_true, ite_false] at hc ⊢
    change Except.ok ((([], r'), s1), m1) = .ok (((Pc, r''), s2), m2) at hc
    cases hc
    simp only [bind, ReaderT.bind, StateT.bind, hr, Except.bind, hl,
      pure, ReaderT.pure, StateT.pure, Except.pure]
  · simp only [he, ite_true] at hc ⊢
    simp only [bind, ReaderT.bind, StateT.bind, hr, Except.bind, hc, hl,
      pure, ReaderT.pure, StateT.pure, Except.pure]

end Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr

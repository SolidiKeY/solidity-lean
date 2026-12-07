import Solidity.Syntax.Elab.UncheckedQuotRemProducerV2
import Solidity.Semantics.RunFuel
import Solidity.Source.Observe

/-! Candidate public-route controls for unsigned quotient/remainder and signed
remainder, including every supported width and a divisor/destination alias.
These do not approve the interface or replace signed division and general
runtime preservation laws. -/
namespace Solidity.Examples.ElabTotal.UncheckedQuotRemProducerV2
open Solidity.UncheckedQuotRemProducerV2

private instance : FreshNames := .ofPrefixes "se" "sp" "ie" "mv"
private def C0 : Contract := { vars := [] }
private def locals : ECtx :=
  [("z", .val .uint), ("a", .val .uint), ("b", .val .uint)]
private def Γ : NCtx := locals.toNCtx
private def raw : RawStmt := .assign (.name "z") (.binop .div (.name "a") (.name "b"))
private theorem ordered (fs : List (Name × FunDecl)) :
    raw.mapExprsM (RawExpr.orderNamed fs) = .ok raw := rfl

private theorem functions_prepared : raw.mapExprsM (fnPure C0 locals) = .ok raw := by
  simp [raw, RawStmt.mapExprsM, fnPure_binop, fnPure_other]
  rfl

private theorem bytes_prepared : bytesStmt C0 locals raw = .ok raw := by
  simp [bytesStmt, raw, RawStmt.mapExprsM, bytesPure_binop, bytesPure_other,
    bytesOf?_name, localBytes?, locals, toBytesAt?]
  rfl

private theorem narrow_prepared :
    raw.mapExprsM (narrowPure C0 true locals) = .ok raw := by
  simp only [raw, RawStmt.mapExprsM, narrowPure_binop, narrowPure_other, pure_bind]
  rfl

private theorem read_run {α : Type} (f : ElabScope → ElabM α)
    (sc : ElabScope) (st : ECtx × Nat) (m : CallMemo) :
    ((read : ElabM ElabScope) >>= f) sc st m = f sc sc st m := rfl
private theorem ctx_run {α : Type} (f : ECtx → ElabM α)
    (sc : ElabScope) (st : ECtx × Nat) (m : CallMemo) :
    (ctx >>= f) sc st m = f st.1 sc st m := rfl
private theorem ctx_value (sc : ElabScope) (st : ECtx × Nat) (m : CallMemo) :
    ctx sc st m = .ok ((st.1, st), m) := rfl
private theorem lift_ok {α : Type} (a : α) :
    ElabM.lift (.ok a) = (pure a : ElabM α) := rfl

private theorem bind_ok {α β : Type} (x : α) (f : α → Except String β) :
    (Except.ok x >>= f) = f x := rfl

private theorem run_bind {α β : Type} (x : ElabM α) (f : α → ElabM β) sc st m :
    (x >>= f) sc st m = (do
      let ((a, st'), m') ← x sc st m
      f a sc st' m') := rfl

private theorem preprocessed (rc : ElabRec C0) (k : Nat) (memo : CallMemo)
    (hh : rc.hoistStmt raw {funs := [], unchecked := true} (locals, k) memo =
      .ok ((([], raw), (locals, k)), memo)) :
    elabStmtPWith C0 rc raw {funs := [], unchecked := true} (locals, k) memo =
      rc.elabStmt1 raw {funs := [], unchecked := true} (locals, k) memo := by
  unfold elabStmtPWith
  simp only [raw, pure_bind, Bool.false_eq_true, ↓reduceIte]
  have ho := ordered []
  dsimp only [raw] at ho
  simp only [read_run, ho]
  simp only [lift_ok, pure_bind, raw, Bool.false_eq_true, ↓reduceIte]
  have hf := functions_prepared
  have hb := bytes_prepared
  have hn := narrow_prepared
  dsimp only [raw] at hf hb hn hh
  simp only [read_run, ctx_run, bind_assoc, pure_bind, hf, hb, hn, lift_ok]
  have hw : widthPath? C0 locals (.name "z") = none := rfl
  simp only [Bool.false_eq_true, ↓reduceIte, ctx_run, hw, Option.any,
    pure_bind, read_run, hn, lift_ok, bind_assoc, hh]
  have uz : narrowWhole C0 locals (.name "z") = false := rfl
  have ua : narrowWhole C0 locals (.name "a") = false := rfl
  have ub : narrowWhole C0 locals (.name "b") = false := rfl
  simp only [RawStmt.exprs, List.map_cons, List.map_nil, List.forIn_cons,
    List.forIn_nil, Bool.false_eq_true, ↓reduceIte, narrowWholeUse?_name,
    narrowWholeUse?_binop, uz, ua, ub, Option.orElse, pure_bind, bind_assoc,
    read_run, ctx_run, hn, lift_ok, hh, hw, List.nil_append, bind_pure_comp]
  simp only [run_bind, hh, bind_ok]
  simp only [ctx_value, bind_ok, hw, Bool.false_eq_true, ↓reduceIte, pure_bind,
    List.nil_append, bind_pure]

private theorem hoist_name (stmt : RawStmt → ElabM (SProg C0)) (x : String) :
    UncheckedQuotRemProducerV2.hoist C0 stmt (.name x) = pure ([], .name x) := rfl

private theorem hoist_top (stmt : RawStmt → ElabM (SProg C0)) (k : Nat) (memo : CallMemo) :
    hoistTopWith C0 (UncheckedQuotRemProducerV2.hoist C0 stmt)
      (.binop .div (.name "a") (.name "b"))
      {funs := [], unchecked := true} (locals, k) memo =
      .ok ((([], .binop .div (.name "a") (.name "b")), (locals, k)), memo) := by
  have hf : (liftM (RawExpr.binop .div (.name "a") (.name "b")).foldConst :
      ElabM RawExpr) = pure (.binop .div (.name "a") (.name "b")) := rfl
  simp only [hoistTopWith, hf, pure_bind]
  simp only [read_run, ctx_run, BinOp.shortCircuits, Bool.false_eq_true, ↓reduceIte]
  simp only [hoistBinopWith, hoistPairWith, show C0.evalOrder.binaryLeftToRight = false from rfl,
    Bool.false_eq_true, ↓reduceIte, hoist_name, pure_bind, read_run, ctx_run]
  simp [powerDataNeeded, captureBefore, hasNarrow, read_run, ctx_run, hoist_name,
    RawExpr.hasIncDec, RawExpr.any]
  rfl

private theorem synth_z : synth C0 Γ (.name "z") =
    .ok (.val .uint (.simple (.local .here))) := by
  rw [synth]; rfl

private def va : Val C0 Γ.ctx .uint := .simple (.local (.there .here))
private def vb : Val C0 Γ.ctx .uint := .simple (.local (.there (.there .here)))
private def quotient : Val C0 Γ.ctx .uint := .binop .div rfl rfl va vb
private theorem synth_a : synth C0 Γ (.name "a") = .ok (.val .uint va) := by
  rw [synth]; rfl
private theorem synth_b : synth C0 Γ (.name "b") = .ok (.val .uint vb) := by
  rw [synth]; rfl
private theorem check_a : check C0 Γ .uint (.name "a") = .ok va := by
  rw [check, checkVia, synth_a]; rfl
  all_goals intros; contradiction
private theorem check_b : check C0 Γ .uint (.name "b") = .ok vb := by
  rw [check, checkVia, synth_b]; rfl
  all_goals intros; contradiction
private theorem check_quotient :
    check C0 Γ .uint (.binop .div (.name "a") (.name "b")) = .ok quotient := by
  rw [check]
  change checkVia C0 Γ .uint (.binop .div (.name "a") (.name "b")) = _
  rw [checkVia, synth]
  have hc : (RawExpr.binop .div (.name "a") (.name "b")).constRat? = none := rfl
  simp only [hc, RawExpr.isLit, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    pure_bind, bind_ok, synth_a, TExpr.toVal?]
  simp only [check_a, check_b]
  rfl
  all_goals intros; contradiction

private theorem post_empty (sc : ElabScope) (k : Nat) (memo : CallMemo) :
    narrowPost C0 (.name "z") (.binop .div (.name "a") (.name "b")) sc (locals, k) memo =
      .ok (([], (locals, k)), memo) := by
  unfold narrowPost
  simp only [ctx_run]
  rfl

private def assignment : SProg C0 := [SStmt.of Γ (.assignLocal .here quotient)]
private theorem assignment_emitted (rc : ElabRec C0) (sc : ElabScope) (k : Nat) (memo : CallMemo) :
    elabStmt1With C0 rc raw sc (locals, k) memo = .ok ((assignment, (locals, k)), memo) := by
  unfold elabStmt1With
  simp only [raw, run_bind, post_empty, bind_ok]
  have hg (sc : ElabScope) (st : ECtx × Nat) (m : CallMemo) :
      (get : ElabM (ECtx × Nat)) sc st m = .ok ((st, st), m) := rfl
  have hp {α : Type} (a : α) (sc : ElabScope) (st : ECtx × Nat) (m : CallMemo) :
      (pure a : ElabM α) sc st m = .ok ((a, st), m) := rfl
  have hs := synth_z
  have hq := check_quotient
  dsimp only [Γ] at hs hq
  simp only [synthM, nctx, pure_bind, run_bind, hg, bind_ok, hs,
    lift_ok, hp, checkIn, hq]
  rfl

private theorem hoist_statement (stmt : RawStmt → ElabM (SProg C0)) (k : Nat) (memo : CallMemo) :
    (callbackRecord C0 (UncheckedQuotRemProducerV2.hoist C0 stmt) stmt).hoistStmt raw
      {funs := [], unchecked := true} (locals, k) memo =
      .ok ((([], raw), (locals, k)), memo) := by
  change (do let _ ← nctx
             hoistAssignWith C0 (UncheckedQuotRemProducerV2.hoist C0 stmt)
               (.name "z") (.binop .div (.name "a") (.name "b"))) _ _ _ = _
  simp only [nctx, bind_assoc, pure_bind]
  unfold hoistAssignWith
  run_tac do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let type ← Lean.Meta.deltaExpand (← goal.getType)
      (fun n => n.toString.endsWith ".hoistAssignPartsWith")
    Lean.Elab.Tactic.replaceMainGoal [← goal.replaceTargetDefEq type]
  simp only [raw, RawExpr.hasIncDec, RawExpr.any, ↓reduceIte,
    pure_bind, bind_assoc, hoist_name]
  have hg (sc : ElabScope) (st : ECtx × Nat) (m : CallMemo) :
      (get : ElabM (ECtx × Nat)) sc st m = .ok ((st, st), m) := rfl
  have hn (sc : ElabScope) (st : ECtx × Nat) (m : CallMemo) :
      nctx sc st m = .ok ((st.1.toNCtx, st), m) := rfl
  have hs := synth_z
  dsimp only [Γ] at hs
  simp only [run_bind, hg, hoist_top, hn, bind_ok, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte]
  run_tac do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let type ← Lean.Meta.deltaExpand (← goal.getType)
      (fun n => n.toString.endsWith ".hoistAssignPartsWith.shape")
    Lean.Elab.Tactic.replaceMainGoal [← goal.replaceTargetDefEq type]
  simp only [hs]
  rfl

private theorem closed_to_assignment (stmt : RawStmt → ElabM (SProg C0))
    (k : Nat) (memo : CallMemo) :
    closedStmtPWith C0 stmt raw {funs := [], unchecked := true} (locals, k) memo =
      (callbackRecord C0 (UncheckedQuotRemProducerV2.hoist C0 stmt) stmt).elabStmt1 raw
        {funs := [], unchecked := true} (locals, k) memo := by
  rw [closedStmtPWith_eq]
  exact preprocessed _ k memo (hoist_statement stmt k memo)

private def output : SProg C0 := guardProg C0 assignment
private def nonzero : Val C0 Γ.ctx .bool :=
  .binop .neB rfl rfl vb (.simple (.lit 0 (by decide)))
private def program : Blk C0 Γ.ctx :=
  ⟨Γ.ctx, .cons (panicStmt 0x12 nonzero) (.cons (.assignLocal .here quotient) .nil)⟩

private theorem public_quotient (k : Nat) (memo : CallMemo) :
    UncheckedQuotRemProducerV2.elabStmtsP C0 [raw] {funs := [], unchecked := true}
      (locals, k) memo = .ok ((output, (locals, k)), memo) := by
  apply (public_single_selected C0 raw _ _ _ _ _ _ (by rfl)).2
  refine ⟨assignment, ?_, rfl⟩
  rw [closed_to_assignment]
  simp only [callbackRecord, elabRecWithProducers, elabRecWithCallbacks, elabStmt1ClosedWith]
  exact assignment_emitted _ _ k memo

/-- `z = a / b;` under an unchecked caller: the actual candidate public entry
emits and chains the guard and assignment, retaining counter and both memo fields. -/
theorem public_receipt (k : Nat) (memo : CallMemo) :
    Receipt C0 Γ.names Γ.ctx [raw] {funs := [], unchecked := true}
      (locals, k) (locals, k) memo memo output program := by
  exact ⟨public_quotient k memo, by rfl⟩

private def initial (b : PrimTy.uint.Denote) : State C0 Γ.ctx :=
  (((State.init C0).push (t := .val .uint) b).push
    (t := .val .uint) ⟨17, by decide⟩).push (t := .val .uint) ⟨42, by decide⟩

/-- Actual-public quotient receipt plus its complete division-by-zero result. -/
theorem public_zero (k : Nat) (memo : CallMemo) (fuel : Nat) :
    Receipt C0 Γ.names Γ.ctx [raw] {funs := [], unchecked := true}
      (locals, k) (locals, k) memo memo output program ∧
    program.2.runF fuel (initial ⟨0, by decide⟩) =
      .error (THalt.ofData (Source.panicData .divZero)) := ⟨public_receipt k memo, by rfl⟩

/-- Actual-public quotient receipt plus the complete successful state at 17/3. -/
theorem public_success (k : Nat) (memo : CallMemo) (fuel : Nat) :
    Receipt C0 Γ.names Γ.ctx [raw] {funs := [], unchecked := true}
      (locals, k) (locals, k) memo memo output program ∧
    program.2.runF fuel (initial ⟨3, by decide⟩) =
      .ok ⟨(initial ⟨3, by decide⟩).setLocal .here ⟨5, by decide⟩, List.prefix_refl _⟩ :=
  ⟨public_receipt k memo, by rfl⟩

/-- info: 'Solidity.Examples.ElabTotal.UncheckedQuotRemProducerV2.public_receipt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms public_receipt
/-- info: 'Solidity.Examples.ElabTotal.UncheckedQuotRemProducerV2.public_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms public_zero
/-- info: 'Solidity.Examples.ElabTotal.UncheckedQuotRemProducerV2.public_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms public_success

/-- info: '_private.Solidity.Examples.ElabTotal.UncheckedQuotRemProducerV2.0.Solidity.Examples.ElabTotal.UncheckedQuotRemProducerV2.closed_to_assignment' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms closed_to_assignment

/-- info: '_private.Solidity.Examples.ElabTotal.UncheckedQuotRemProducerV2.0.Solidity.Examples.ElabTotal.UncheckedQuotRemProducerV2.preprocessed' depends on axioms: [propext,
  Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms preprocessed
/-- info: '_private.Solidity.Examples.ElabTotal.UncheckedQuotRemProducerV2.0.Solidity.Examples.ElabTotal.UncheckedQuotRemProducerV2.hoist_top' depends on axioms: [propext,
  Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hoist_top

private def aliasLocals (n : Nat) : ECtx :=
  [("a", .val .uint n), ("b", .val .uint n)]
-- Intrinsic contexts erase width; this is also (aliasLocals n).toNCtx for every n.
private def aliasΓ : NCtx := (aliasLocals 8).toNCtx
private def aliasRaw (rem : Bool) : RawStmt :=
  .assign (.name "b") (.binop (if rem then .mod else .div) (.name "a") (.name "b"))
private def aliasValue (rem : Bool) : Val C0 aliasΓ.ctx .uint :=
  .binop (if rem then .mod else .div) (by cases rem <;> rfl) (by cases rem <;> rfl)
    (.simple (.local .here)) (.simple (.local (.there .here)))
private def aliasOutput (rem : Bool) : SProg C0 :=
  guardProg C0 [SStmt.of aliasΓ (.assignLocal (.there .here) (aliasValue rem))]
private def aliasProgram (rem : Bool) : Blk C0 aliasΓ.ctx :=
  ⟨aliasΓ.ctx, .cons
    (panicStmt 0x12 (.binop .neB rfl rfl (.simple (.local (.there .here)))
      (.simple (.lit 0 (by decide)))))
    (.cons (.assignLocal (.there .here) (aliasValue rem)) .nil)⟩

/-- Both unsigned operators at any supported width, assigning to the divisor:
the receipt is obtained from the actual public route, not a quoted emitter. -/
theorem public_alias_receipt (n : Nat) (valid : n % 8 = 0 ∧ 8 ≤ n ∧ n ≤ 256)
    (rem : Bool) (k : Nat) (memo : CallMemo) :
    Receipt C0 aliasΓ.names aliasΓ.ctx [aliasRaw rem] {funs := [], unchecked := true}
      (aliasLocals n, k) (aliasLocals n, k) memo memo (aliasOutput rem) (aliasProgram rem) := by
  exact receipt_uint_quotrem C0 (aliasLocals n) "b" "a" "b" n k rem valid
    rfl rfl rfl (.there .here) .here (.there .here)
    rfl rfl rfl rfl rfl rfl _ rfl memo

private def aliasInitial (b : PrimTy.uint.Denote) : State C0 aliasΓ.ctx :=
  ((State.init C0).push (t := .val .uint) b).push (t := .val .uint) ⟨17, by decide⟩

/-- Exact zero panic payload before the aliased divisor is written, for both operators. -/
theorem public_alias_zero (n : Nat) (valid : n % 8 = 0 ∧ 8 ≤ n ∧ n ≤ 256)
    (rem : Bool) (k : Nat) (memo : CallMemo) (fuel : Nat) :
    Receipt C0 aliasΓ.names aliasΓ.ctx [aliasRaw rem] {funs := [], unchecked := true}
      (aliasLocals n, k) (aliasLocals n, k) memo memo (aliasOutput rem) (aliasProgram rem) ∧
    (aliasProgram rem).2.runF fuel (aliasInitial ⟨0, by decide⟩) =
      .error (THalt.ofData (Source.panicData .divZero)) :=
  ⟨public_alias_receipt n valid rem k memo, by cases rem <;> rfl⟩

/-- Complete successful state at17/3 or17%3, including the overwritten divisor. -/
theorem public_alias_success (n : Nat) (valid : n % 8 = 0 ∧ 8 ≤ n ∧ n ≤ 256)
    (rem : Bool) (k : Nat) (memo : CallMemo) (fuel : Nat) :
    Receipt C0 aliasΓ.names aliasΓ.ctx [aliasRaw rem] {funs := [], unchecked := true}
      (aliasLocals n, k) (aliasLocals n, k) memo memo (aliasOutput rem) (aliasProgram rem) ∧
    (aliasProgram rem).2.runF fuel (aliasInitial ⟨3, by decide⟩) =
      .ok ⟨(aliasInitial ⟨3, by decide⟩).setLocal (.there .here)
        ⟨if rem then 2 else 5, by cases rem <;> decide⟩, List.prefix_refl _⟩ :=
  ⟨public_alias_receipt n valid rem k memo, by cases rem <;> rfl⟩

/-- info: 'Solidity.Examples.ElabTotal.UncheckedQuotRemProducerV2.public_alias_receipt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms public_alias_receipt
/-- info: 'Solidity.Examples.ElabTotal.UncheckedQuotRemProducerV2.public_alias_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms public_alias_zero
/-- info: 'Solidity.Examples.ElabTotal.UncheckedQuotRemProducerV2.public_alias_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms public_alias_success

private def intAliasLocals (n : Nat) : ECtx :=
  [("a", .val .int n), ("b", .val .int n)]
-- Intrinsic contexts erase width; this is also (intAliasLocals n).toNCtx for every n.
private def intAliasΓ : NCtx := (intAliasLocals 8).toNCtx
private def intAliasRaw : RawStmt :=
  .assign (.name "b") (.binop .mod (.name "a") (.name "b"))
private def intAliasValue : Val C0 intAliasΓ.ctx .int :=
  .binop .mod rfl rfl
    (.simple (.local .here)) (.simple (.local (.there .here)))
private def intAliasOutput : SProg C0 :=
  guardProg C0 [SStmt.of intAliasΓ (.assignLocal (.there .here) (intAliasValue))]
private def intAliasProgram : Blk C0 intAliasΓ.ctx :=
  ⟨intAliasΓ.ctx, .cons
    (panicStmt 0x12 (.binop .neB rfl rfl (.simple (.local (.there .here)))
      (.simple (.lit 0 (by decide)))))
    (.cons (.assignLocal (.there .here) (intAliasValue)) .nil)⟩

/-- Signed remainder at any supported width, assigning to the divisor:
the receipt is obtained from the actual public route, not a quoted emitter. -/
theorem public_signed_rem_receipt (n : Nat) (valid : n % 8 = 0 ∧ 8 ≤ n ∧ n ≤ 256)
    (k : Nat) (memo : CallMemo) :
    Receipt C0 intAliasΓ.names intAliasΓ.ctx [intAliasRaw] {funs := [], unchecked := true}
      (intAliasLocals n, k) (intAliasLocals n, k) memo memo (intAliasOutput) (intAliasProgram) := by
  exact receipt_int_rem C0 (intAliasLocals n) "b" "a" "b" n k valid
    rfl rfl rfl (.there .here) .here (.there .here)
    rfl rfl rfl rfl rfl rfl _ rfl memo

private def intAliasInitial (a b : PrimTy.int.Denote) : State C0 intAliasΓ.ctx :=
  ((State.init C0).push (t := .val .int) b).push (t := .val .int) a

/-- Exact zero panic payload before the aliased divisor is written, for signed remainder. -/
theorem public_signed_rem_zero (n : Nat) (valid : n % 8 = 0 ∧ 8 ≤ n ∧ n ≤ 256)
    (k : Nat) (memo : CallMemo) (fuel : Nat) :
    Receipt C0 intAliasΓ.names intAliasΓ.ctx [intAliasRaw] {funs := [], unchecked := true}
      (intAliasLocals n, k) (intAliasLocals n, k) memo memo (intAliasOutput) (intAliasProgram) ∧
    (intAliasProgram).2.runF fuel (intAliasInitial ⟨17, by decide⟩ ⟨0, by decide⟩) =
      .error (THalt.ofData (Source.panicData .divZero)) :=
  ⟨public_signed_rem_receipt n valid k memo, by rfl⟩

/-- Complete successful state at17%3, including the overwritten divisor. -/
theorem public_signed_rem_success (n : Nat) (valid : n % 8 = 0 ∧ 8 ≤ n ∧ n ≤ 256)
    (k : Nat) (memo : CallMemo) (fuel : Nat) :
    Receipt C0 intAliasΓ.names intAliasΓ.ctx [intAliasRaw] {funs := [], unchecked := true}
      (intAliasLocals n, k) (intAliasLocals n, k) memo memo (intAliasOutput) (intAliasProgram) ∧
    (intAliasProgram).2.runF fuel (intAliasInitial ⟨17, by decide⟩ ⟨3, by decide⟩) =
      .ok ⟨(intAliasInitial ⟨17, by decide⟩ ⟨3, by decide⟩).setLocal (.there .here)
        ⟨2, by decide⟩, List.prefix_refl _⟩ :=
  ⟨public_signed_rem_receipt n valid k memo, by rfl⟩

/-- info: 'Solidity.Examples.ElabTotal.UncheckedQuotRemProducerV2.public_signed_rem_receipt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms public_signed_rem_receipt
/-- info: 'Solidity.Examples.ElabTotal.UncheckedQuotRemProducerV2.public_signed_rem_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms public_signed_rem_zero
/-- info: 'Solidity.Examples.ElabTotal.UncheckedQuotRemProducerV2.public_signed_rem_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms public_signed_rem_success


/-- Complete actual-route remainder result at the signed width-8 minimum and -1. -/
theorem public_signed_rem_min8 (k : Nat) (memo : CallMemo) (fuel : Nat) :
    Receipt C0 intAliasΓ.names intAliasΓ.ctx [intAliasRaw] {funs := [], unchecked := true}
      (intAliasLocals 8, k) (intAliasLocals 8, k) memo memo intAliasOutput intAliasProgram ∧
    intAliasProgram.2.runF fuel (intAliasInitial ⟨-128, by decide⟩ ⟨-1, by decide⟩) =
      .ok ⟨(intAliasInitial ⟨-128, by decide⟩ ⟨-1, by decide⟩).setLocal (.there .here)
        ⟨0, by decide⟩, List.prefix_refl _⟩ :=
  ⟨public_signed_rem_receipt 8 (by decide) k memo, by rfl⟩

/-- info: 'Solidity.Examples.ElabTotal.UncheckedQuotRemProducerV2.public_signed_rem_min8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms public_signed_rem_min8

/-- Complete actual-route remainder result at the signed width-256 minimum and -1. -/
theorem public_signed_rem_min256 (k : Nat) (memo : CallMemo) (fuel : Nat) :
    Receipt C0 intAliasΓ.names intAliasΓ.ctx [intAliasRaw] {funs := [], unchecked := true}
      (intAliasLocals 256, k) (intAliasLocals 256, k) memo memo intAliasOutput intAliasProgram ∧
    intAliasProgram.2.runF fuel (intAliasInitial ⟨-57896044618658097711785492504343953926634992332820282019728792003956564819968, by decide⟩ ⟨-1, by decide⟩) =
      .ok ⟨(intAliasInitial ⟨-57896044618658097711785492504343953926634992332820282019728792003956564819968, by decide⟩ ⟨-1, by decide⟩).setLocal (.there .here)
        ⟨0, by decide⟩, List.prefix_refl _⟩ :=
  ⟨public_signed_rem_receipt 256 (by decide) k memo, by rfl⟩

/-- info: 'Solidity.Examples.ElabTotal.UncheckedQuotRemProducerV2.public_signed_rem_min256' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms public_signed_rem_min256

-- Signed division/minimum-quotient and nested-mode controls remain unfinished.


end Solidity.Examples.ElabTotal.UncheckedQuotRemProducerV2

/- Checked capture-development laws; library placement is pending H8184-SPLIT. -/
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

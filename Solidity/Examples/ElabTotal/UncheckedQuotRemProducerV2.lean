import Solidity.Syntax.Elab.UncheckedEntryV2
import Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.Nat
import Solidity.Correctness.Elab.KnotStable.HoistArgumentTrace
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

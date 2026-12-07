import Solidity.Syntax.Elab.UncheckedQuotRemProducerV2

/-! Candidate preprocessing controls. These do not approve the interface or
replace all-width production and semantic preservation laws. -/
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

/-- info: '_private.Solidity.Examples.ElabTotal.UncheckedQuotRemProducerV2.0.Solidity.Examples.ElabTotal.UncheckedQuotRemProducerV2.preprocessed' depends on axioms: [propext,
  Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms preprocessed
/-- info: '_private.Solidity.Examples.ElabTotal.UncheckedQuotRemProducerV2.0.Solidity.Examples.ElabTotal.UncheckedQuotRemProducerV2.hoist_top' depends on axioms: [propext,
  Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hoist_top

-- Full actual-public emission, chain and execution controls remain unfinished.
-- These kernel-checked facts cover preprocessing only, not receipt admission.

end Solidity.Examples.ElabTotal.UncheckedQuotRemProducerV2

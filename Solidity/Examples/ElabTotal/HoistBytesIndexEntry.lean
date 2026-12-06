import Solidity.Syntax.Elab.KnotV2

/-! Kernel-checked executions of the actual byte-index entry through the
production extraction and bounds guard. The success control observes emitted
raw syntax, context, fresh counter and memo starts. -/
namespace Solidity.Examples.ElabTotal.HoistBytesIndexEntry
open Solidity Semantics

private def C0 : Contract := { vars := [] }
private abbrev Knot0 := ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C0)
private def sc : ElabScope := { funs := [] }
private def silent : Knot0 := fun _ => throw "unexpected callback"
private def rank (_ : ElabV2.Call) (_ : ElabScope) : Nat := 0
private def entry (k : Knot0) (b i : RawExpr) :=
  knotF C0 k (.hoist (.call "#bytesIndex" [b, i, .num 2])) sc ([], 3) {}

private abbrev child {C : Contract} (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) := hoistWithCallbacks C
  (fun e => k (.hoist e)) (fun s => k (.stmt s))
  (fun f args res w t c rn sf => k (.callRet f args res w t c rn sf))

private theorem hoist_open {C : Contract} (rc : ElabRec C) (b i : RawExpr) :
    hoistWith C rc (.call "#bytesIndex" [b, i, .num 2]) = (do
    let (P, b) ← rc.hoist b
    let (Pb, b) ← captureExpr C b
    let (Q, i) ← rc.hoist i
    let (Pi, i) ← captureExpr C i
    let Γ ← nctx
    let guard ← checkIn C Γ .bool (.binop .lt i (.num 2))
    let scope ← read
    let check := if scope.selfFrame || scope.retainFailureData then panicStmt 0x32 guard else .require guard
    let (R, e) ← rc.hoist (.binop .mod (.binop .shr b
      (.binop .mulW (.num 8) (.binop .subW (.num 1) i))) (.num 256))
    pure (P ++ Pb ++ Q ++ Pi ++ [.of Γ check] ++ R, e) : ElabM (SProg C × RawExpr)) := by
  unfold hoistWith
  rw [show (liftM (RawExpr.call "#bytesIndex" [b, i, .num 2]).foldConst : ElabM RawExpr) =
    pure (.call "#bytesIndex" [b, i, .num 2]) from rfl]
  rw [pure_bind]
  rfl

private theorem entry_hoist (k : Knot0) :
    (elabRecWithProducers C0 (elabRecWithCallbacks C0 (child k)
      (fun s => k (.stmt s))
      (fun f args res w t c rn sf => k (.callRet f args res w t c rn sf)))
      (panicProducerWithCallbacks C0 (fun s => k (.stmt s))
        (fun f args res w t c rn sf => k (.callRet f args res w t c rn sf)))).hoist = child k := rfl

private theorem child_num0 : child silent (.num 0) = pure ([], .num 0) := by rfl
private theorem child_num4 : child silent (.num 4) = pure ([], .num 4) := by rfl
private theorem child_bool : child silent (.bool true) = pure ([], .bool true) := by rfl

private theorem guard_good (Γ : NCtx) :
    checkIn C0 Γ .bool (.binop .lt (.num 0) (.num 2)) =
      pure (.binop .lt rfl rfl (.simple (.lit 0 (by decide)) : Val C0 Γ.ctx .uint)
        (.simple (.lit 2 (by decide)))) := by
  funext scope state memo
  simp only [checkIn, check, checkVia, synth, RawExpr.constRat?, RawExpr.isLit]
  rfl

private def shift : RawExpr := .binop .shr (.num 4)
  (.binop .mulW (.num 8) (.binop .subW (.num 1) (.num 0)))
private def extraction : RawExpr := .binop .mod shift (.num 256)
private theorem extraction_open (rc : ElabRec C0) :
    hoistWith C0 rc extraction = (do
      let (P, e) ← rc.hoistBinop .mod shift (.num 256)
      let (Q, e) ← narrowCapture C0 e
      pure (P ++ Q, e) : ElabM (SProg C0 × RawExpr)) := by
  unfold hoistWith
  rw [show (liftM extraction.foldConst : ElabM RawExpr) = pure extraction from rfl]
  rw [pure_bind]
  rfl

private theorem shift_inc : shift.hasIncDec = false := by
  simp only [shift, RawExpr.hasIncDec, RawExpr.any]
  rfl
private theorem shift_len : shift.hasIdxLen = false := by
  simp only [shift, RawExpr.hasIdxLen, RawExpr.any]
  rfl
private theorem shift_cast : shift.hasCast = false := by
  simp only [shift, RawExpr.hasCast, RawExpr.any]
  rfl
private theorem wrap_narrow (Γ : ECtx) (op : BinOp) (a b : RawExpr)
    (hop : op = .shr ∨ op = .mulW ∨ op = .subW ∨ op = .mod) :
    checkedNarrow? C0 Γ (.binop op a b) = none := by
  unfold checkedNarrow?
  cases ht : intTyOf C0 Γ (.binop op a b) with
  | none => rfl
  | some ty =>
    obtain ⟨p, n⟩ := ty
    rcases hop with rfl | rfl | rfl | rfl <;>
      change (if (n < 256 && false) = true then some (p,n) else none) = none <;>
      simp only [Bool.and_false, Bool.false_eq_true, if_false]
private theorem num_narrow (Γ : ECtx) (n : Nat) : checkedNarrow? C0 Γ (.num n) = none := rfl
private theorem shift_narrow (Γ : ECtx) : hasNarrow C0 Γ shift = false := by
  simp only [shift, hasNarrow, RawExpr.any]
  rw [wrap_narrow Γ .shr _ _ (Or.inl rfl), wrap_narrow Γ .mulW _ _ (Or.inr (Or.inl rfl)),
    wrap_narrow Γ .subW _ _ (Or.inr (Or.inr (Or.inl rfl)))]
  simp only [num_narrow, Option.isSome_none, Bool.false_or]
private theorem shift_power (scope : ElabScope) (Γ : ECtx) :
    powerDataNeeded C0 scope Γ shift = false := by
  simp only [powerDataNeeded, shift, RawExpr.any, Bool.or_false,
    Bool.and_false]
private theorem pair_shift (H : RawExpr → ElabM (SProg C0 × RawExpr)) :
    hoistPairWith C0 H (.num 256) shift = (do
      let (P, e) ← H (.num 256)
      pure (P, e, shift) : ElabM (SProg C0 × RawExpr × RawExpr)) := by
  simp only [hoistPairWith, shift_power, Bool.false_eq_true, if_false, shift_inc,
    shift_len, shift_cast, shift_narrow, Bool.false_or, pure_bind]
  simp only [captureBefore, List.any_cons, List.any_nil, shift_inc, shift_narrow,
    Bool.or_false, Bool.and_false, Bool.false_eq_true, if_false]
  funext scope state memo
  change (do let ((v, next), store) ← H (.num 256) scope state memo
             pure (((v.1 ++ [] ++ [], v.2, shift), next), store)) = _
  simp only [List.append_nil]
  rfl
private theorem binop_shift (H : RawExpr → ElabM (SProg C0 × RawExpr)) :
    hoistBinopWith C0 H .mod shift (.num 256) = (do
      let (P, e) ← H (.num 256)
      pure (P, .binop .mod shift e) : ElabM (SProg C0 × RawExpr)) := by
  simp only [hoistBinopWith, show C0.evalOrder.binaryLeftToRight = false from rfl,
    Bool.false_eq_true, if_false, pair_shift, bind_assoc, pure_bind]
private theorem fuel_extraction
    (record : (RawExpr → ElabM (SProg C0 × RawExpr)) → ElabRec C0)
    (stmts : List RawStmt → ElabM (SProg C0))
    (fallback : RawExpr → ElabM (SProg C0 × RawExpr)) :
    ElabHoist.hoistFuel C0 record stmts fallback 9 extraction = pure ([], extraction) := by
  change hoistWith C0 _ extraction = _
  rw [extraction_open]
  change (do let (P,e) ← hoistBinopWith C0 _ .mod shift (.num 256)
             let (Q,e) ← narrowCapture C0 e
             pure (P ++ Q, e) : ElabM (SProg C0 × RawExpr)) = _
  rw [binop_shift]
  change narrowCapture C0 extraction = pure ([], extraction)
  simp only [narrowCapture, extraction, wrap_narrow _ .mod _ _ (Or.inr (Or.inr (Or.inr rfl)))]
  rfl

private theorem child_extraction : child silent extraction = pure ([], extraction) := by
  unfold child hoistWithCallbacks ElabHoist.namedStructural ElabHoist.hoistStructural
  rw [show extraction.nodes = 9 from rfl]
  exact fuel_extraction _ _ _

/-- `bytes2(0x0004)[0]` executes the generated extraction with no callbacks. -/
theorem literal_extraction : (match entry silent (.num 4) (.num 0) with
    | .ok (((P, e), (Γ, q)), memo) =>
      P.length == 1 && (match e with
        | .binop .mod (.binop .shr (.num 4)
            (.binop .mulW (.num 8) (.binop .subW (.num 1) (.num 0)))) (.num 256) => true
        | _ => false) &&
      Γ.isEmpty && q == 3 && memo.starts.isEmpty
    | _ => false) = true := by
  simp only [entry, knotF]
  rw [hoist_open]
  simp only [entry_hoist, child_num0, child_num4, pure_bind]
  simp only [captureExpr, RawExpr.isLit, Bool.true_or, if_true, pure_bind]
  simp only [guard_good, pure_bind]
  rw [show child silent (.binop .mod (.binop .shr (.num 4)
      (.binop .mulW (.num 8) (.binop .subW (.num 1) (.num 0)))) (.num 256)) =
      pure ([], extraction) from child_extraction]
  decide

/-- A Boolean subscript passes both literal captures, then genuinely fails
`checkIn`; this is an elaboration refusal, not a false runtime bounds guard. -/
theorem guard_refusal : entry silent (.num 4) (.bool true) =
    .error "operator < does not take bool" := by
  simp only [entry, knotF]
  rw [hoist_open]
  simp only [entry_hoist, child_num4, child_bool, pure_bind]
  simp only [captureExpr, RawExpr.isLit, Bool.true_or, Bool.false_or, if_true, pure_bind]
  dsimp only [nctx, get, getThe, read, readThe, bind, StateT.bind, ReaderT.bind, StateT.get,
    pure, StateT.pure, ReaderT.pure, ElabM.lift, StateT.lift]
  simp only [checkIn, check, checkVia, synth, RawExpr.constRat?, RawExpr.isLit]
  rfl

/-- The guard itself produces exactly the entry's refusal after the captures. -/
theorem checkIn_refusal : checkIn C0 (ECtx.toNCtx []) .bool (.binop .lt (.bool true) (.num 2))
    sc ([], 3) {} = .error "operator < does not take bool" := by
  simp only [checkIn, check, checkVia, synth, RawExpr.constRat?, RawExpr.isLit]
  rfl



/-- A refused source base stops the actual entry before the index. -/
theorem base_refusal : entry silent (.call "base" []) (.call "index" []) =
    .error "unexpected callback" := by rfl

/-- Cutting the reached base callback retains the cut's exact refusal. -/
theorem missing_decrease :
    entry (ElabV2.cut rank 0 silent) (.call "base" []) (.call "index" []) = .error "" := by rfl

end Solidity.Examples.ElabTotal.HoistBytesIndexEntry

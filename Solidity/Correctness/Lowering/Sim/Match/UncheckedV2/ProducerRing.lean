import Solidity.Correctness.Lowering.Sim.Match.UncheckedV2.Arithmetic
import Solidity.Correctness.Lowering.Sim.Coverage.LoweringReceipt
import Solidity.Correctness.Lowering.Total.Decode.Casts

/-! Producer boundary lemmas for the primitive local ring fragment.
The public elaborator-to-assignment bridge and simulation composition remain
separate obligations; these lemmas do not assume or assert them. -/
namespace Solidity.Correctness.Lowering.Sim.UncheckedV2.ProducerRing
open Solidity.Goals.Shrink.Lowering
open Solidity.Lowering.G16.Arithmetic

/-- The already-unchecked raw operator selected by the ring fragment. -/
def rawOp : RingOp → BinOp
  | .add => .addW
  | .sub => .subW
  | .mul => .mulW

/-- One primitive local assignment, with aliases permitted among all names. -/
def rawAssignment (op : RingOp) (dest left right : String) : RawStmt :=
  .assign (.name dest) (.binop (rawOp op) (.name left) (.name right))

/-- Actual unchecked respelling selects exactly the three wrapping operators.
This includes arbitrary local names and all destination/operand aliases. -/
theorem uncheck_assignment (op : RingOp) (dest left right : String) :
    uncheckStmts [.assign (.name dest) (.binop
      (match op with | .add => .add | .sub => .sub | .mul => .mul)
      (.name left) (.name right))] = .ok [rawAssignment op dest left right] := by
  have fuel (e : RawExpr) : RawExpr.mapMSlack + e.fuel =
      (4294967294 + e.fuel) + 2 := by
    simp only [RawExpr.mapMSlack]
    omega
  cases op <;> simp only [uncheckStmts, RawStmt.mapExprsM, RawExpr.uncheck,
    RawExpr.mapM, fuel] <;> rfl

/-- Actual standalone lowering leaves this loop-free assignment and both
producer state layers unchanged. No desired lowering result is assumed. -/
theorem lower_assignment [FreshNames] (op : RingOp) (dest left right : String)
    (scope : ElabScope) (before : Checker.Snapshot) :
    (((lowerAt none [rawAssignment op dest left right]).run scope).run
      before.locals).run before.memo =
      .ok (([rawAssignment op dest left right], before.locals), before.memo) := by
  apply Coverage.lowerAt_of_lowersTo
  exact ⟨3, rfl⟩

/-- Placement of a same-context assignment is derived from the actual chain
operation, including the resulting context; it is not a program certificate. -/
theorem chain_assignment [FreshNames] {C : Contract} (names : NCtx) {p : PrimTy}
    (dest : Idx names.ctx (.val p)) (value : Val C names.ctx p) :
    SProg.chain names.names names.ctx [SStmt.of names (.assignLocal dest value)] =
      .ok ⟨names.ctx, .cons (.assignLocal dest value) .nil⟩ := by
  simp only [SProg.chain, SStmt.place, SStmt.of]
  rfl

open Solidity.Lowering.V07

/-- Intrinsic arithmetic written by `signedAt`, before the separate elaborator
receipt bridge. This definition makes no producer-selection assertion. -/
def signedAtValue {C : Contract} {Γ : Ctx} (bits : Nat)
    (word : Val C Γ .uint) : Val C Γ .int :=
  if h : bits < 256 then
    let half : Val C Γ .uint := .simple (.lit ((2^(bits-1) : Nat) : Int)
      (UnsignedNarrowing.modulus_range (bits-1) (by omega)))
    .unop .toInt rfl rfl (.binop .subW rfl rfl
      (UnsignedCasts.castValue bits (.binop .addW rfl rfl word half)) half)
  else .unop .toInt rfl rfl word

/-- The shifted-modulus formula used in production reads back the wrapped
signed value at every supported width, including 256 bits. -/
theorem signedAtValue_run {C : Contract} {Γ : Ctx} (target : State C Γ)
    (bits : Nat) (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256)
    (word : Val C Γ .uint) (x : Int)
    (hx : Source.IntTy.u256.lo ≤ x ∧ x ≤ Source.IntTy.u256.hi)
    (read : word.evalT target = .ok (integerValue Source.IntTy.u256 x hx)) :
    (signedAtValue bits word).evalT target =
      .ok (integerValue (SignedWidthCasts.ty bits valid)
        ((SignedWidthCasts.ty bits valid).wrap x)
        ((SignedWidthCasts.ty bits valid).wrap_mem x)) := by
  unfold signedAtValue
  split
  · rename_i narrow
    let half : Val C Γ .uint := .simple (.lit ((2^(bits-1) : Nat) : Int)
      (UnsignedNarrowing.modulus_range (bits-1) (by omega)))
    let h : Int := ((2^(bits-1) : Nat) : Int)
    let q := (UnsignedNarrowing.ty bits valid).wrap (x+h)
    have raw : (Val.binop .addW rfl rfl word half).evalT target =
        .ok (integerValue Source.IntTy.u256 (Source.IntTy.u256.wrap (x+h))
          (Source.IntTy.u256.wrap_mem (x+h))) := by
      rw [Val.evalT,read]
      change TRes.ofOpt (BinOp.evalT .addW rfl (integerValue Source.IntTy.u256 x hx)
        (⟨h,UnsignedNarrowing.modulus_range (bits-1) (by omega)⟩ : PrimTy.uint.Denote)) = _
      rw [UnsignedAddition.word_add_eval]
      rfl
    have low := UnsignedCasts.value_run target bits valid
      (.binop .addW rfl rfl word half) (Source.IntTy.u256.wrap (x+h))
      (Source.IntTy.u256.wrap_mem (x+h)) raw
    have lowrun : (UnsignedCasts.castValue bits (.binop .addW rfl rfl word half)).evalT target =
        .ok (integerValue (UnsignedNarrowing.ty bits valid) q
          ((UnsignedNarrowing.ty bits valid).wrap_mem (x+h))) := by
      have residue : Source.IntTy.u256.wrap (x+h) % ((2^bits : Nat) : Int) = q :=
        UnsignedNarrowing.word_then_narrow bits valid.2.2 (x+h)
      simpa only [UnsignedNarrowing.wrap_eq,residue] using low
    have subrun : (Val.binop .subW rfl rfl
        (UnsignedCasts.castValue bits (.binop .addW rfl rfl word half)) half).evalT target =
        .ok (integerValue Source.IntTy.u256 (Source.IntTy.u256.wrap (q-h))
          (Source.IntTy.u256.wrap_mem (q-h))) := by
      rw [Val.evalT,lowrun]
      change TRes.ofOpt (BinOp.evalT .subW rfl
        (integerValue (UnsignedNarrowing.ty bits valid) q
          ((UnsignedNarrowing.ty bits valid).wrap_mem (x+h)))
        (⟨h,UnsignedNarrowing.modulus_range (bits-1) (by omega)⟩ : PrimTy.uint.Denote)) = _
      rw [UnsignedNarrowing.word_sub_eval]
      rfl
    have centered : (SignedWidthCasts.ty bits valid).wrap x = q-h :=
      Total.Decode.Casts.signed_value (n := bits) (by omega) x
    have range := SignedWidthCasts.word_range bits valid _
      ((SignedWidthCasts.ty bits valid).wrap_mem x)
    rw [centered] at range
    have result := WordCasts.to_int_run target _ _ (Source.IntTy.u256.wrap_mem (q-h)) subrun
    simpa only [SignedWordSubtraction.wrap_word,
      SignedWordSubtraction.wrap_of_range (q-h) range,centered] using result
  · have width : bits = 256 := by omega
    subst bits
    exact WordCasts.to_int_run target word x hx read

/-- Exact evaluation equality with the existing cast model, including every
error returned by the operand. No successful-run premise is needed. -/
theorem signedAtValue_eq_cast {C : Contract} {Γ : Ctx} (target : State C Γ)
    (bits : Nat) (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256)
    (word : Val C Γ .uint) :
    (signedAtValue bits word).evalT target =
      (SignedWidthCasts.castValue bits (.unop .toInt rfl rfl word)).evalT target := by
  cases read : word.evalT target with
  | error err =>
    by_cases narrow : bits < 256 <;>
      simp only [signedAtValue,SignedWidthCasts.castValue,UnsignedCasts.castValue,
        narrow,↓reduceDIte,Val.evalT,read,Bind.bind,Except.bind]
  | ok value =>
    obtain ⟨x,range⟩ := value
    have bound : 0 ≤ x ∧ x < ((2^256 : Nat) : Int) := of_decide_eq_true range
    have hx : Source.IntTy.u256.lo ≤ x ∧ x ≤ Source.IntTy.u256.hi := by
      change 0 ≤ x ∧ x ≤ ((2^256 : Nat) : Int)-1
      omega
    have left := signedAtValue_run target bits valid word x hx read
    have converted := WordCasts.to_int_run target word x hx read
    have right := SignedWidthCasts.value_run 256 (by decide) target bits valid
      (.unop .toInt rfl rfl word) (WordCasts.signed.wrap x)
      (WordCasts.signed.wrap_mem x) converted
    rw [left]
    simpa only [SignedNarrowing.wrap_word] using right.symm

/-- Replacing the signed formula inside an assignment preserves the complete
program result at every fuel, for any continuation and all operand aliases.
This transports an intrinsic assignment, not an elaboration receipt. -/
theorem signedAt_assignment_eq {C : Contract} {Γ Δ : Ctx}
    (bits : Nat) (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256)
    (dest : Idx Γ (.val .int)) (word : Val C Γ .uint)
    (tail : Prog C Γ Δ) (fuel : Nat) :
    (Prog.cons (.assignLocal dest (signedAtValue bits word)) tail).runF fuel =
      (Prog.cons (.assignLocal dest
        (SignedWidthCasts.castValue bits (.unop .toInt rfl rfl word))) tail).runF fuel := by
  have step : TRun.assignLocal dest (signedAtValue bits word) =
      TRun.assignLocal dest (SignedWidthCasts.castValue bits (.unop .toInt rfl rfl word)) := by
    funext target
    simp only [TRun.assignLocal,signedAtValue_eq_cast target bits valid word]
  change TRun.seq (TRun.assignLocal dest (signedAtValue bits word)) (tail.runF fuel) = _
  rw [step]
  rfl

end Solidity.Correctness.Lowering.Sim.UncheckedV2.ProducerRing

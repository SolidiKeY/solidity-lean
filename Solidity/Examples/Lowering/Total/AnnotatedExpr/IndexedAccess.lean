import Solidity.Correctness.Lowering.Total.Decode.AnnotatedExpr.IndexedAccess

namespace Solidity.Examples.Lowering.Total.AnnotatedExpr.IndexedAccess
open Solidity.Source Solidity.Source.EM
open Solidity.Correctness.Lowering.Total.Decode.AnnotatedExpr
variable {E : Env}
private abbrev bytes2 : STy := .fixedBytes 2 (by decide)
private def base : Expr E [bytes2, .int IntTy.u8] bytes2 :=
  ⟨.local .here, fun _ => true⟩
private def index : Expr E [bytes2, .int IntTy.u8] (.int IntTy.u8) :=
  ⟨.local (.there .here), fun _ => false⟩

/-- `bytes2(0x0709)[i]` with i=1 returns byte 9 and the entire original state. -/
theorem bytes_success (G : Glob E) (F : Fr) (state : St E) :
    ((Expr.indexBytes false base index rfl).eval G F 2).run
      (.cons (.fixedBytes [7, 9] rfl) (.cons (intWrap IntTy.u8 1) .nil), state) =
    (.ok (.val (.fixedBytes [9] rfl)),
      (.cons (.fixedBytes [7, 9] rfl) (.cons (intWrap IntTy.u8 1) .nil), state)) := rfl

/-- The actual lookup at i=2 fails bounds, preserving locals, state and events. -/
theorem bytes_bounds (G : Glob E) (F : Fr) (state : St E) :
    ((Expr.indexBytes true base index rfl).eval G F 2).run
      (.cons (.fixedBytes [7, 9] rfl) (.cons (intWrap IntTy.u8 2) .nil), state) =
    (.error (.revert (panicData .index)),
      (.cons (.fixedBytes [7, 9] rfl) (.cons (intWrap IntTy.u8 2) .nil), state)) := rfl

private def byte {Γ} (high : Bool) : Expr E Γ (.int IntTy.u8) :=
  ⟨if high then .conv (.const (Q.ofInt 255)) (.inl rfl)
    else .conv (.const (Q.ofInt 1)) (.inl rfl), fun _ => true⟩
private def sumIndex {Γ} (checked : Bool) : Expr E Γ (.int IntTy.u8) :=
  Expr.binary .add checked (byte true) (byte false)

/-- A checked parent and base keep the unchecked index addition, which wraps to zero. -/
theorem mixed_success (G : Glob E) (F : Fr) (state : St E) :
    ((Expr.indexBytes true base (sumIndex false) rfl).eval G F 6).run
      (.cons (.fixedBytes [7, 9] rfl) (.cons (intWrap IntTy.u8 2) .nil), state) =
    (.ok (.val (.fixedBytes [7] rfl)),
      (.cons (.fixedBytes [7, 9] rfl) (.cons (intWrap IntTy.u8 2) .nil), state)) := by
  cases G with | mk prog pipeline fixed balance code callee timestamp => cases pipeline <;> rfl

/-- An unchecked parent cannot suppress arithmetic panic from its checked index. -/
theorem mixed_panic (G : Glob E) (F : Fr) (state : St E) :
    ((Expr.indexBytes false base (sumIndex true) rfl).eval G F 6).run
      (.cons (.fixedBytes [7, 9] rfl) (.cons (intWrap IntTy.u8 2) .nil), state) =
    (.error (.revert (panicData .arithmetic)),
      (.cons (.fixedBytes [7, 9] rfl) (.cons (intWrap IntTy.u8 2) .nil), state)) := by
  cases G with | mk prog pipeline fixed balance code callee timestamp => cases pipeline <;> rfl

private abbrev mappingTy : STy := .mapping .bool .bool
private def arrayBase : Expr E [.array .storage mappingTy (some 1), .int IntTy.u8]
    (.array .storage mappingTy (some 1)) := ⟨.local .here, fun _ => false⟩
private def arrayIndex : Expr E [.array .storage mappingTy (some 1), .int IntTy.u8]
    (.int IntTy.u8) := ⟨.local (.there .here), fun _ => true⟩

/-- Access to a reference-valued storage array element retains its precise indexed path. -/
theorem array_success (G : Glob E) (F : Fr) (state : St E) (path : Solidity.Source.SPath) :
    ((Expr.indexArray true arrayBase arrayIndex rfl).eval G F 2).run
      (.cons (.storRef rfl path) (.cons (intWrap IntTy.u8 0) .nil), state) =
    (.ok (.val (.storRef rfl (path.go (.index 0)))),
      (.cons (.storRef rfl path) (.cons (intWrap IntTy.u8 0) .nil), state)) := rfl

/-- Static array length still enforces the actual dynamic index bound. -/
theorem array_bounds (G : Glob E) (F : Fr) (state : St E) (path : Solidity.Source.SPath) :
    ((Expr.indexArray false arrayBase arrayIndex rfl).eval G F 2).run
      (.cons (.storRef rfl path) (.cons (intWrap IntTy.u8 1) .nil), state) =
    (.error (.revert (panicData .index)),
      (.cons (.storRef rfl path) (.cons (intWrap IntTy.u8 1) .nil), state)) := rfl

/-- Nested mapping access uses the real Boolean key encoding and retains the storage path. -/
theorem mapping_success (G : Glob E) (F : Fr) (state : St E) (path : Solidity.Source.SPath) :
    ((Expr.indexMapping false
      (⟨.local .here, fun _ => true⟩ : Expr E [.mapping .bool mappingTy] (.mapping .bool mappingTy))
      ⟨.bool true, fun _ => false⟩).eval G F 2).run (.cons (.storRef rfl path) .nil, state) =
    (.ok (.val (.storRef rfl (path.go (.key (wordBytes 1))))),
      (.cons (.storRef rfl path) .nil, state)) := rfl

/-- The unrestricted byte constructor continues to refuse a nonbyte base at runtime. -/
theorem bytes_refusal {Γ} (G : Glob E) (F : Fr) :
    (Expr.indexBytes true (⟨.bool true, fun _ => false⟩ : Expr E Γ .bool)
      (byte false) rfl).eval G F 4 = halt (.stuck "byte index") := rfl
end Solidity.Examples.Lowering.Total.AnnotatedExpr.IndexedAccess

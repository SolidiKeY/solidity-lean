import Solidity.Correctness.Lowering.Total.Decode.AnnotatedExpr.IndexedAccess

namespace Solidity.Examples.Lowering.Total.AnnotatedExpr.IndexedAccess
open Solidity.Source Solidity.Source.EM
open Solidity.Correctness.Lowering.Total.Decode.AnnotatedExpr
variable {E : Env}
/-- A consumer can query arbitrary descendants of either independently annotated child. -/
theorem indexArray_descendants {Γ l τ σ len} (checked : Bool) (a : Expr E Γ (.array l τ len)) (i : Expr E Γ σ)
    (h : σ.isIndex = true) (path : List Nat) :
    (Expr.indexArray checked a i h).at (0 :: path) = a.at path ∧
    (Expr.indexArray checked a i h).at (1 :: path) = i.at path ∧
    (Expr.indexArray checked a i h).mode [] = checked ∧
    (Expr.indexArray checked a i h).mode.child 0 = a.mode ∧
    (Expr.indexArray checked a i h).mode.child 1 = i.mode :=
  ⟨Expr.at_after (Expr.indexArray_base checked a i h) path,
    Expr.at_after (Expr.indexArray_index checked a i h) path,
    Expr.indexArray_modes checked a i h⟩

/-- A consumer can query arbitrary descendants of either independently annotated child. -/
theorem indexMapping_descendants {Γ τk τv} (checked : Bool) (a : Expr E Γ (.mapping τk τv)) (i : Expr E Γ τk)
     (path : List Nat) :
    (Expr.indexMapping checked a i).at (0 :: path) = a.at path ∧
    (Expr.indexMapping checked a i).at (1 :: path) = i.at path ∧
    (Expr.indexMapping checked a i).mode [] = checked ∧
    (Expr.indexMapping checked a i).mode.child 0 = a.mode ∧
    (Expr.indexMapping checked a i).mode.child 1 = i.mode :=
  ⟨Expr.at_after (Expr.indexMapping_base checked a i) path,
    Expr.at_after (Expr.indexMapping_index checked a i) path,
    Expr.indexMapping_modes checked a i⟩

/-- A consumer can query arbitrary descendants of either independently annotated child. -/
theorem indexBytes_descendants {Γ τ σ} (checked : Bool) (a : Expr E Γ τ) (i : Expr E Γ σ)
    (h : σ.isIndex = true) (path : List Nat) :
    (Expr.indexBytes checked a i h).at (0 :: path) = a.at path ∧
    (Expr.indexBytes checked a i h).at (1 :: path) = i.at path ∧
    (Expr.indexBytes checked a i h).mode [] = checked ∧
    (Expr.indexBytes checked a i h).mode.child 0 = a.mode ∧
    (Expr.indexBytes checked a i h).mode.child 1 = i.mode :=
  ⟨Expr.at_after (Expr.indexBytes_base checked a i h) path,
    Expr.at_after (Expr.indexBytes_index checked a i h) path,
    Expr.indexBytes_modes checked a i h⟩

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
      (.cons (.fixedBytes [7, 9] rfl) (.cons (intWrap IntTy.u8 1) .nil), state)) := by
  rw [Expr.eval_indexBytes]; rfl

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
      (.cons (.storRef rfl path) (.cons (intWrap IntTy.u8 0) .nil), state)) := by
  rw [Expr.eval_indexArray]; rfl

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
      (.cons (.storRef rfl path) .nil, state)) := by
  rw [Expr.eval_indexMapping]; rfl

/-- The unrestricted byte constructor continues to refuse a nonbyte base at runtime. -/
theorem bytes_refusal {Γ} (G : Glob E) (F : Fr) :
    (Expr.indexBytes true (⟨.bool true, fun _ => false⟩ : Expr E Γ .bool)
      (byte false) rfl).eval G F 4 = halt (.stuck "byte index") := rfl
end Solidity.Examples.Lowering.Total.AnnotatedExpr.IndexedAccess

import Solidity.Correctness.Lowering.Total.Decode.AnnotatedExpr.Projections

namespace Solidity.Examples.Lowering.Total.AnnotatedExpr.Projections
open Solidity.Source Solidity.Source.EM
open Solidity.Correctness.Lowering.Total.Decode.AnnotatedExpr
open Solidity.Roadmap (Address)
variable {E : Env}

/-- Actual address conversion preserves every state component in either pipeline. -/
theorem payable_address (G : Glob E) (F : Fr) (s : St E) (x : Address) (p checked : Bool) :
    ((Expr.payable checked (⟨.local .here, fun _ => !checked⟩ : Expr E [.address p] (.address p))).eval
      G F 2).run (.cons (.address x) .nil, s) =
      (.ok (.val (.address x)), (.cons (.address x) .nil, s)) := by
  rw [Expr.eval_payable]
  rcases G with ⟨prog, pipeline, fixed, balance, code, callee, timestamp⟩
  cases pipeline <;> rfl

/-- Contract conversion uses the actual Source `this` address. -/
theorem payable_contract {Γ} (G : Glob E) (F : Fr) (checked : Bool) :
    (Expr.payable checked (⟨.this "C", fun _ => !checked⟩ : Expr E Γ (.contract ⟨none, "C"⟩))).eval
      G F 2 = pure (.val (.address F.this)) := by
  rcases G with ⟨prog, pipeline, fixed, balance, code, callee, timestamp⟩
  cases pipeline <;> rfl

/-- The existing resolved payable constructor also admits actual failing inputs. -/
theorem payable_bool {Γ} (G : Glob E) (F : Fr) (checked : Bool) :
    (Expr.payable checked (⟨.bool true, fun _ => !checked⟩ : Expr E Γ .bool)).eval G F 2 =
      halt (.stuck "payable") := by
  rcases G with ⟨prog, pipeline, fixed, balance, code, callee, timestamp⟩
  cases pipeline <;> rfl

/-- One parent tick leaves zero actual receiver fuel; no artificial wrapper tick is added. -/
theorem payable_predecessor {Γ} (G : Glob E) (F : Fr) (checked : Bool) :
    (Expr.payable checked (⟨.bool true, fun _ => !checked⟩ : Expr E Γ .bool)).eval G F 1 =
      halt .timeout := rfl

/-- Both account-code branches read the actual input state, including its event ledger.
No premise supplies a desired evaluation result or restricts the initial state. -/
theorem balance_state (G : Glob E) (F : Fr) (s : St E) (x : Address) (p checked : Bool) :
    ((Expr.balance checked (⟨.local .here, fun _ => !checked⟩ : Expr E [.address p] (.address p))).eval
      G F 2).run (.cons (.address x) .nil, s) =
      (.ok (.val (intWrap IntTy.u256
        (match (s.ex.world.accounts x).code with
          | some _ => Monetary.wordView (s.ex.world.accounts x).balance
          | none => G.fixed.ledger G.balance0 s.events x).val)),
        (.cons (.address x) .nil, s)) := by
  rw [Expr.eval_balance]
  rcases G with ⟨prog, pipeline, fixed, balance, code, callee, timestamp⟩
  cases pipeline <;> rfl

private def structEnv : Env := ⟨[⟨.struct, "S", none, true,
  .struct "S" (.structMember (.elem .bool) "flag") .nil⟩,
  ⟨.stateVar, "box", none, false,
    .stateVar (.userType ⟨"S", []⟩) none none none false "box" .none⟩]⟩
private def structName : DeclName := ⟨none, "S"⟩
private def receiver (l : DataLoc) : Expr structEnv [.struct l structName] (.struct l structName) :=
  ⟨.local .here, fun _ => true⟩
private def flag (l : DataLoc) : Expr structEnv [.struct l structName] .bool :=
  Expr.member false (receiver l) 0 rfl
private def flagHeap : Source.Heap structEnv.layout :=
  (Source.Heap.empty.alloc ⟨.struct .memory structName, .struct (.cons (.val (.bool true)) .nil)⟩).1

/-- Real memory struct field access returns the allocated field and retains the complete state. -/
theorem member_memory (G : Glob structEnv) (F : Fr) (s : St structEnv) :
    ((flag .memory).eval G F 2).run
      (.cons (.memRef rfl 0) .nil, {s with heap := flagHeap}) =
      (.ok (.val (.bool true)), (.cons (.memRef rfl 0) .nil, {s with heap := flagHeap})) := by
  unfold flag
  rw [Expr.eval_member]
  rcases G with ⟨prog, pipeline, fixed, balance, code, callee, timestamp⟩
  cases pipeline <;> rfl

/-- Real calldata receiver access preserves the published member refusal and complete state. -/
theorem member_calldata (G : Glob structEnv) (F : Fr) (s : St structEnv) (off len : Nat) :
    ((flag .calldata).eval G F 2).run (.cons (.cdRef rfl off len) .nil, s) =
      (.error (.stuck "member of calldata"), (.cons (.cdRef rfl off len) .nil, s)) := by
  rcases G with ⟨prog, pipeline, fixed, balance, code, callee, timestamp⟩
  cases pipeline <;> rfl
private def byte {Γ} (v : Int) (fits : (Q.ofInt v).FitsInt IntTy.u8) :
    RExpr E Γ (.int IntTy.u8) := .conv (.const (Q.ofInt v)) (.inl (decide_eq_true fits))
private def underflow {Γ} (checked : Bool) : Expr E Γ (.int IntTy.u8) :=
  ⟨.binary .sub (byte 0 (by decide)) (byte 1 (by decide)), fun _ => checked⟩

/-- An unchecked payable parent must preserve the checked child's arithmetic panic. -/
theorem payable_checked_child {Γ} (G : Glob E) (F : Fr) :
    (Expr.payable false (underflow (Γ := Γ) true)).eval G F 5 =
      lift (panic .arithmetic) := by
  rcases G with ⟨prog, pipeline, fixed, balance, code, callee, timestamp⟩
  cases pipeline <;> rfl

/-- A checked parent must let the unchecked child wrap before the actual conversion refusal. -/
theorem payable_wrapping_child {Γ} (G : Glob E) (F : Fr) :
    (Expr.payable true (underflow (Γ := Γ) false)).eval G F 5 =
      halt (.stuck "payable") := by
  rcases G with ⟨prog, pipeline, fixed, balance, code, callee, timestamp⟩
  cases pipeline <;> rfl

/-- Failure from the real heap lookup retains the complete input state. -/
theorem member_dangling (G : Glob structEnv) (F : Fr) (s : St structEnv) :
    ((flag .memory).eval G F 2).run
      (.cons (.memRef rfl 0) .nil, {s with heap := Source.Heap.empty}) =
      (.error (.stuck "dangling memory reference"),
        (.cons (.memRef rfl 0) .nil, {s with heap := Source.Heap.empty})) := by
  rcases G with ⟨prog, pipeline, fixed, balance, code, callee, timestamp⟩
  cases pipeline <;> rfl

/-- Unknown calldata fails at the receiver observation before member access. -/
theorem member_unknown_calldata (G : Glob structEnv) (F : Fr) (s : St structEnv) (off len : Nat) :
    ((flag .calldata).eval G F 2 none false).run (.cons (.cdRef rfl off len) .nil, s) =
      (.error (.stuck "unsupported calldata observation"), (.cons (.cdRef rfl off len) .nil, s)) := by
  rcases G with ⟨prog, pipeline, fixed, balance, code, callee, timestamp⟩
  cases pipeline <;> rfl
private def boxPath : Source.SPath := ⟨⟨none, "box"⟩, []⟩
private def storageState (s : St structEnv) : St structEnv :=
  {s with ex := {s.ex with world := ⟨fun a =>
    {(s.ex.world.accounts a) with storage := (Source.Storage.empty.set (boxPath.go (.field 0)) (some (.bool true)))}⟩}}

/-- Actual storage field access reads the stored value at the receiver's field path. -/
theorem member_storage (G : Glob structEnv) (F : Fr) (s : St structEnv) :
    ((flag .storage).eval G F 2).run
      (.cons (.storRef rfl boxPath) .nil, storageState s) =
      (.ok (.val (.bool true)), (.cons (.storRef rfl boxPath) .nil, storageState s)) := by
  rcases G with ⟨prog, pipeline, fixed, balance, code, callee, timestamp⟩
  cases pipeline <;> rfl
/-- The concrete memory receiver is the sole field-access child, with no phantom descendants. -/
example : (flag .memory).at [0] = some ⟨.struct .memory structName, receiver .memory⟩ :=
  Expr.member_child false (receiver .memory) 0 rfl
example : (Term.expr (flag .memory).term).parts.length = 1 :=
  congrArg List.length (Expr.member_parts false (receiver .memory) 0 rfl)
example : (flag .memory).at [0, 0] = none := by
  unfold flag
  rw [Expr.member_at]; rfl
example : (flag .memory).mode [] = false ∧ (flag .memory).mode [0] = true :=
  ⟨(Expr.member_modes false (receiver .memory) 0 rfl).1,
    congrFun (Expr.member_modes false (receiver .memory) 0 rfl).2 []⟩

/-- The wrapping arithmetic tree remains an actual payable child with its conversion descendants. -/
example {Γ} : (Expr.payable true (underflow (E := E) (Γ := Γ) false)).at [0] =
    some ⟨.int IntTy.u8, underflow false⟩ := Expr.payable_child true (underflow false)
example {Γ} : (Term.expr (Expr.payable true (underflow (E := E) (Γ := Γ) false)).term).parts.length = 1 :=
  congrArg List.length (Expr.payable_parts true (underflow false))
example {Γ} : (Expr.payable true (underflow (E := E) (Γ := Γ) false)).at [0, 0] =
    some ⟨.int IntTy.u8, ⟨byte 0 (by decide), fun _ => false⟩⟩ := by
  rw [Expr.payable_at]; rfl
example {Γ} : (Expr.payable true (underflow (E := E) (Γ := Γ) false)).mode [] = true ∧
    (Expr.payable true (underflow (E := E) (Γ := Γ) false)).mode [0] = false :=
  ⟨(Expr.payable_modes true (underflow false)).1,
    congrFun (Expr.payable_modes true (underflow false)).2 []⟩

private def balanceReceiver (p : Bool) : Expr E [.address p] (.address p) :=
  ⟨.local .here, fun _ => false⟩
/-- Both address types keep the real local occurrence and an independent unchecked child mode. -/
example (p : Bool) : (Expr.balance true (balanceReceiver (E := E) p)).at [0] =
    some ⟨.address p, balanceReceiver p⟩ := Expr.balance_child true (balanceReceiver p)
example (p : Bool) : (Term.expr (Expr.balance true (balanceReceiver (E := E) p)).term).parts.length = 1 :=
  congrArg List.length (Expr.balance_parts true (balanceReceiver p))
example (p : Bool) : (Expr.balance true (balanceReceiver (E := E) p)).at [0, 0] = none := by
  rw [Expr.balance_at]; rfl
example (p : Bool) : (Expr.balance true (balanceReceiver (E := E) p)).mode [] = true ∧
    (Expr.balance true (balanceReceiver (E := E) p)).mode [0] = false :=
  ⟨(Expr.balance_modes true (balanceReceiver p)).1,
    congrFun (Expr.balance_modes true (balanceReceiver p)).2 []⟩
end Solidity.Examples.Lowering.Total.AnnotatedExpr.Projections
